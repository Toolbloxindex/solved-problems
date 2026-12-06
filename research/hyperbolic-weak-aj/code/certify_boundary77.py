#!/usr/bin/env python3
"""Certify that the first 33 windows vanish on the H-generated Jones sequence."""

from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from check_habiro_bridge77 import exact_habiro_specializations, read_operator
from exact77 import evaluate_jones


def clean(polynomial):
    return {i: x for i, x in polynomial.items() if x}


def product(left, right):
    result = defaultdict(int)
    for i, a in left.items():
        for j, b in right.items():
            result[i+j] += a*b
    return clean(result)


def decode_laurent(value, bits):
    """Decode the unique Laurent polynomial with coefficient norm < 2^(bits-1)."""
    numerator, denominator = value.as_integer_ratio()
    assert denominator.bit_count() == 1 and numerator
    numerator_order = (numerator & -numerator).bit_length()-1
    start = (numerator_order-(denominator.bit_length()-1))//bits
    scaled = value*Fraction(2)**(-bits*start)
    current = int(scaled)
    assert scaled == current
    base = 1 << bits
    result = {}
    while current:
        coefficient = (current+base//2) % base-base//2
        if coefficient:
            result[start] = coefficient
        current = (current-coefficient)//base
        start += 1
    return result


def exact_divide(numerator, divisor):
    """Perform exact division of Laurent polynomials by descending exponent."""
    if not numerator:
        return {}
    remainder = dict(numerator)
    highest = max(divisor)
    minimum_quotient = min(remainder)-min(divisor)
    quotient = {}
    for top in range(max(remainder), minimum_quotient+highest-1, -1):
        if not remainder.get(top):
            continue
        coefficient, rest = divmod(remainder[top], divisor[highest])
        if rest:
            raise ValueError(f'nonintegral quotient coefficient at exponent {top-highest}')
        quotient[top-highest] = coefficient
        for k, c in divisor.items():
            entry = top-highest+k
            remainder[entry] = remainder.get(entry, 0)-coefficient*c
    if any(remainder.values()):
        raise ValueError('nonzero remainder in Laurent division')
    return quotient


def add_product(target, left, right, sign=1):
    for exponent, coefficient in product(left, right).items():
        target[exponent] = target.get(exponent, 0)+sign*coefficient


def seed_cyclotomic(count):
    # Garoufalidis–Lê Theorem 6.2 for the seven-crossing diagram.
    height = count**5*4**(5*count)
    bits = 4*((height.bit_length()+5)//4)
    assert height < 1 << (bits-1)
    bracket = Fraction(1, 1 << (bits//4))
    result = []
    for n in range(1, count+1):
        residual = decode_laurent(evaluate_jones(n, bracket), bits)
        basis = {0: 1}
        for k, previous in enumerate(result, 1):
            add_product(residual, basis, previous, -1)
            basis = product(basis, {n: 1, -n: 1, k: -1, -k: -1})
        result.append(exact_divide(clean(residual), basis))
    return result


def specialize(row, n):
    result = defaultdict(int)
    for a, b, c in row:
        result[a+n*b] += c
    return clean(result)


def extend_cyclotomic(seeds, h, count):
    values = list(seeds)
    for n in range(1, count-len(seeds)+1):
        rhs = {}
        for j in range(len(h)-1):
            add_product(rhs, specialize(h[j], n), values[n+j-1], -1)
        lead = specialize(h[-1], n)
        values.append(exact_divide(clean(rhs), lead))
    return values


def scaled(polynomial, bits):
    """Return (a,e) for the value a*q^e at q=2^bits."""
    if not polynomial:
        return 0, 0
    exponents = sorted(polynomial, reverse=True)
    last = exponents[0]
    result = polynomial[last]
    for e in exponents[1:]:
        result = (result << (bits*(last-e)))+polynomial[e]
        last = e
    return result, last


def add_at_base(a, b, bits):
    low = min(a[1], b[1])
    return (a[0] << (bits*(a[1]-low))) + (b[0] << (bits*(b[1]-low))), low


def multiply_at_base(a, b):
    return a[0]*b[0], a[1]+b[1]


def norm(poly):
    return sum(map(abs, poly.values()))


def verify_boundary(jones, cyclotomic, rows):
    # ||S_k(x_n)||_1 <= 4^k. Combine this with the exact cyclotomic norms.
    bound = sum(abs(c) for row in jones for _, _, c in row)*sum(
        norm(c)*4**k for k, c in enumerate(cyclotomic))
    bits = bound.bit_length()+1
    c_values = [scaled(c, bits) for c in cyclotomic]
    j_values = [None]
    for n in range(1, len(c_values)+1):
        basis = 1, 0
        value = 0, 0
        for k in range(n):
            value = add_at_base(value, multiply_at_base(basis, c_values[k]), bits)
            if k+1 < n:
                xdiff = {n: 1, -n: 1, k+1: -1, -k-1: -1}
                basis = multiply_at_base(basis, scaled(xdiff, bits))
        j_values.append(value)
    for n in range(1, rows+1):
        residual = 0, 0
        for j, row in enumerate(jones):
            term = multiply_at_base(scaled(specialize(row, n), bits), j_values[n+j])
            residual = add_at_base(residual, term, bits)
        if residual[0]:
            raise ValueError(f'nonzero Jones residual at n={n}')
    return bits


def main():
    root = Path(__file__).resolve().parents[1]
    jones = read_operator(root/'data/stage2-candidate77.json')
    h = read_operator(root/'data/stage3-habiro77.json')
    exact_habiro_specializations(h)
    for operator, peak in ((jones[0], (218, 49, -2)), (jones[-1], (188, 50, 2))):
        assert operator.count(list(peak)) == 1
        assert all(a <= peak[0] and b <= peak[1] for a, b, _ in operator)
    print('Both endpoints of P and H are nonzero at every positive index.', flush=True)
    actual = seed_cyclotomic(14)
    seeds = actual[:len(h)-1]
    print('Seed cyclotomic supports and exact norms:',
          [(min(c), max(c), norm(c)) for c in seeds], flush=True)
    rows = 33
    values = extend_cyclotomic(seeds, h, rows+len(jones)-1)
    print(f'Exact Laurent divisions generated {len(values)} cyclotomic values.', flush=True)
    assert values[:len(actual)] == actual
    print(f'The generated sequence agrees with the actual cyclotomic sequence through color {len(actual)}.',
          flush=True)
    bits = verify_boundary(jones, values, rows)
    print(f'All {rows} initial Jones windows are exact identities on the H-generated sequence, radix 2^{bits}.')


if __name__ == '__main__':
    main()
