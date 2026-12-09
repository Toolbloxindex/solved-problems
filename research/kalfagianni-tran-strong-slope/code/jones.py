#!/usr/bin/env python3
"""Exact zero-framed, unreduced colored Jones polynomial in x=q**(1/4).

Habiro coefficients: Beliakova–Blanchet–Lê, §1.3, p. 225.
Braid operators: Garoufalidis–Lê, The Colored Jones Function Is q-Holonomic,
§3.1 and Remark 3.5. See REPORT.md for the framing and packing conventions.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import resource
from time import process_time


def multiply(left, right):
    result = defaultdict(int)
    for i, a in left.items():
        for j, b in right.items():
            result[i + j] += a * b
    return {i: a for i, a in result.items() if a}


def quantum_integer(n):
    return {2 * (n - 1 - 2 * a): 1 for a in range(n)}


def habiro(knot, n):
    """Reduced Habiro products, followed by multiplication by [n]."""
    term = {0: 1}
    reduced = defaultdict(int, term)
    for k in range(1, n):
        term = multiply(term, {0: 1, 4 * (k + n): -1})
        term = multiply(term, {0: 1, 4 * (k - n): -1})
        if knot == '4_1':
            shift = -2 * k * (k + 1)
            sign = (-1) ** k
        elif knot == '3_1':
            shift = 4 * k
            sign = 1
        else:
            raise ValueError(f'No Habiro input for {knot}')
        for exponent, coefficient in term.items():
            reduced[exponent + shift] += sign * coefficient
    return multiply(reduced, quantum_integer(n))


def add(left, right, bits):
    """Add packed Laurent polynomials by aligning their exponent origins."""
    a, value = left
    b, other = right
    if a <= b:
        return a, value + (other << ((b - a) * bits))
    return b, (value << ((a - b) * bits)) + other


def unpack(origin, value, bits, stride=1):
    base = 1 << bits
    mask = base - 1
    half = base >> 1
    result = {}
    while value:
        digit = ((value + half) & mask) - half
        if digit:
            result[origin] = digit
        value = (value - digit) >> bits
        origin += stride
    return result


def operators(n, bits, stride=1):
    """Build both local crossing tables, using symmetric Gaussian binomials."""
    m = n - 1

    @cache
    def gaussian(top, k):
        if k == 0 or k == top:
            return 1
        return gaussian(top - 1, k) + (gaussian(top - 1, k - 1) << ((4 // stride) * (top - k) * bits))

    @cache
    def falling_product(top, k):
        if not k:
            return 0, 1
        origin, value = falling_product(top - 1, k - 1)
        return origin - 2 * top, (value << ((4 // stride) * top * bits)) - value

    tables = {}
    for a, b in product(range(n), repeat=2):
        forward, backward = [], []
        for k in range(min(a, m - b) + 1):
            origin, value = falling_product(m + k - a, k)
            origin -= (m - 2*a) * (m - 2*b) + k*(k - 1) + 2*k*b
            forward.append((b + k, a - k, origin, (-1)**k * value * gaussian(b + k, k)))
        for k in range(min(b, m - a) + 1):
            origin, value = falling_product(m + k - b, k)
            origin += (m - 2*a - 2*k) * (m - 2*b + 2*k) + k*(k - 1) - 2*k*a
            backward.append((b - k, a + k, origin, value * gaussian(a + k, k)))
        tables[1, a, b] = forward
        tables[-1, a, b] = backward
    return tables


def braid(n, word, strands, *, full_trace=False, extra_bits=0):
    """Contract a homogeneous-color knot braid in the weight basis."""
    permutation = list(range(strands))
    for crossing in word:
        i = abs(crossing) - 1
        if not 0 <= i < strands - 1:
            raise ValueError('Braid letter out of range')
        permutation[i], permutation[i + 1] = permutation[i + 1], permutation[i]
    cycle = {0}
    index = permutation[0]
    while index != 0:
        cycle.add(index)
        index = permutation[index]
    if len(cycle) != strands:
        raise ValueError('The closure must be a knot')

    # Each crossing has at most n transitions, each with L1 norm at most 2**(2*(n-1)).
    # Full trace has n**strands starts. For partial trace, restoring [n] gives the same bound.
    log_n = (n - 1).bit_length()
    bits = 3 + (strands + len(word)) * log_n + 2 * len(word) * (n - 1) + extra_bits
    tables = operators(n, bits)
    total = (0, 0)
    starts = product(range(n), repeat=strands if full_trace else strands - 1)
    for start in starts:
        source = start if full_trace else (0,) + start
        state = {source: (0, 1)}
        for crossing in word:
            i = abs(crossing) - 1
            sign = 1 if crossing > 0 else -1
            next_state = {}
            for labels, (origin, value) in state.items():
                for a, b, delta, factor in tables[sign, labels[i], labels[i + 1]]:
                    target = labels[:i] + (a, b) + labels[i + 2:]
                    contribution = origin + delta, value * factor
                    if target in next_state:
                        contribution = add(next_state[target], contribution, bits)
                    next_state[target] = contribution
            state = next_state
        if source in state:
            origin, value = state[source]
            trace_weight = 2 * (2 * sum(start) - len(start) * (n - 1))
            total = add(total, (origin + trace_weight, value), bits)

    writhe = sum(1 if crossing > 0 else -1 for crossing in word)
    origin, value = total
    polynomial = unpack(origin + writhe * (n*n - 1), value, bits)
    return polynomial if full_trace else multiply(polynomial, quantum_integer(n))


def summary(knot, n, polynomial, cpu):
    encoded = json.dumps(sorted(polynomial.items()), separators=(',', ':')).encode()
    return {
        'knot': knot,
        'n': n,
        'd_minus': str(Fraction(min(polynomial), 4)),
        'd_plus': str(Fraction(max(polynomial), 4)),
        'terms': len(polynomial),
        'polynomial_sha256': sha256(encoded).hexdigest(),
        'cpu_seconds': round(cpu, 6),
        'peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('knots', nargs='+')
    parser.add_argument('--colors', type=int, nargs='+', required=True)
    parser.add_argument('--method', choices=('habiro', 'braid', 'full-trace'), default='braid')
    parser.add_argument('--extra-bits', type=int, default=0)
    args = parser.parse_args()
    if min(args.colors) < 1 or args.extra_bits < 0:
        parser.error('colors must be positive and extra bits nonnegative')
    inputs = json.loads((Path(__file__).resolve().parents[1] / 'data/braids.json').read_text())
    for knot in args.knots:
        for n in args.colors:
            start = process_time()
            if args.method == 'habiro':
                polynomial = habiro(knot, n)
            else:
                case = inputs[knot]
                polynomial = braid(n, case['word'], case['strands'], full_trace=args.method == 'full-trace',
                                   extra_bits=args.extra_bits)
            cpu = process_time() - start
            if polynomial.get(0, 0) != 1 and n == 1:
                raise ArithmeticError('Color 1 must give the constant polynomial 1')
            if any(exponent % 4 != 2 * ((n - 1) % 2) for exponent in polynomial):
                raise ArithmeticError('Nonintegral exponents after removing [n]')
            if sum(polynomial.values()) != n:
                raise ArithmeticError('The polynomial at q=1 must equal the color')
            print(json.dumps(summary(knot, n, polynomial, cpu)), flush=True)


if __name__ == '__main__':
    main()
