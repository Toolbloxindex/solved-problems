"""Exact certificates for the complete kernel sum and fixed-offset bands."""

from collections import deque
from fractions import Fraction
from itertools import product
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


def add(*polynomials):
    result = [0] * max(map(len, polynomials), default=1)
    for polynomial in polynomials:
        for i, coefficient in enumerate(polynomial):
            result[i] += coefficient
    while len(result) > 1 and not result[-1]:
        result.pop()
    return result


def scale(polynomial, scalar):
    return [scalar * coefficient for coefficient in polynomial]


def multiply(*polynomials):
    result = [1]
    for polynomial in polynomials:
        next_result = [0] * (len(result) + len(polynomial) - 1)
        for i, x in enumerate(result):
            for j, y in enumerate(polynomial):
                next_result[i + j] += x * y
        result = next_result
    return result


def value(polynomial, n):
    result = 0
    for coefficient in reversed(polynomial):
        result = result * n + coefficient
    return result


def divide_linear(polynomial, constant, slope):
    if len(polynomial) < 2:
        return None
    remainder = polynomial.copy()
    quotient = [0] * (len(remainder) - 1)
    for i in reversed(range(1, len(remainder))):
        coefficient, residue = divmod(remainder[i], slope)
        if residue:
            return None
        quotient[i - 1] = coefficient
        remainder[i - 1] -= coefficient * constant
    return None if remainder[0] else quotient


def x_coefficients(a):
    return (-12*a**3 + 18*a*a + 2*a - 4, -24*a*a + 20*a + 6, 10 - 24*a, -12)


def certificate_identity():
    # The numerator of (v d/dv)^i [(2-v) sqrt(1+v)/v], with a common denominator.
    raw = [[2, -1]]
    for exponent in (1, -1, -3):
        current = raw[-1]
        raw.append(add(multiply([1, 1], [(i-1)*c for i, c in enumerate(current)]),
                       [0] + scale(current, Fraction(exponent, 2))))
    pieces = [multiply(poly, [comb(3-i, k) for k in range(4-i)])
              for i, poly in enumerate(raw)]
    # T_m((z-z^-1)^2) = (z^m - z^-m)/(z-z^-1), for odd m.
    chebyshev = {-1: [-1], 1: [1]}
    for m in (3, 5, 7, 9):
        chebyshev[m] = add(multiply([2, 1], chebyshev[m-2]), scale(chebyshev[m-4], -1))
    for m in (1, 3, 5, 7, 9):
        chebyshev[-m] = scale(chebyshev[m], -1)
    odd_parts = [add(*(scale(chebyshev[2*(k+h)-9], (-1)**(k-h)*comb(k, h)*c)
                       for k, c in enumerate(poly) for h in range(k+1))) for poly in pieces]
    # Both sides have degree at most three in a.
    for a in range(4):
        left = add(*(scale(poly, c) for poly, c in zip(odd_parts, x_coefficients(a))))
        certificate = [-6*(a-2)*(2*a-1), -24*a*a+48*a-21, -6*(a-1)*(2*a-1)]
        right = add(*(scale([0]*i + add(scale([4, 5, 1], 2-2*a+2*i), [0, -11, -2]), c)
                      for i, c in enumerate(certificate)))
        assert left == right, (a, left, right)
    print('Formal-residue certificate: all five coefficient polynomials agree')


def x_polynomial(a, j):
    return add(scale(multiply(a, a, a), -12),
               scale(multiply(a, a, add(scale(j, 4), [-3])), -6),
               scale(multiply(a, add(scale(multiply(j, j), 12), scale(j, -10), [-1])), -2),
               scale(multiply(add(scale(j, 3), [2]), add(scale(j, 2), [-1]), add(j, [-1])), -2))


def band(e, t):
    a = [e, 2]
    b = [t, 1]
    summands = []
    for h in range(t):
        j = [h, 1]
        binomial_degree = 2*h-e
        binomial = scale(multiply(*([e+h-2-i, 3] for i in range(binomial_degree))),
                         factorial(2*t-e-2)//factorial(binomial_degree))
        x_poly = x_polynomial(a, j)
        if h == 0:
            x_poly = divide_linear(x_poly, -1, 2)
            assert x_poly is not None
        if 2*t-h-3 < 0:
            assert all(c % 2 == 0 for c in x_poly)
            x_poly = [c//2 for c in x_poly]
        else:
            x_poly = scale(x_poly, 2**(2*t-h-3))
        summands.append(scale(multiply(j, x_poly, binomial,
                                       *([2*i-1, 2] for i in range(1, h)),
                                       *([i, 1] for i in range(h+2, t+1))), (-1)**h))
    numerator = multiply([3*e-1, 6], [3*t-1, 3], [e-t, 1], add(*summands))
    factors = [(i, 1) for i in range(2, t+1)]
    constant = 1
    for shift in range(2*e-t-1, e+t+1):
        if shift % 3:
            factors.append((shift, 3))
        else:
            constant *= 3
            factors.append((shift//3, 1))
    reduced = []
    for shift, slope in factors:
        quotient = divide_linear(numerator, shift, slope)
        if quotient is None:
            reduced.append((shift, slope))
        else:
            numerator = quotient
    common = gcd(constant, *numerator)
    return [coefficient//common for coefficient in numerator], constant//common, reduced


def catalan(n):
    return comb(2*n, n)//(n+1)


def valuation(n, p, bound):
    count = 0
    while count < bound and n % p == 0:
        count += 1
        n //= p
    return count


def step(forms, carries, zero, p, digit):
    numerators = tuple(carry + digit*slope for carry, (_, slope) in zip(carries, forms))
    next_carries = tuple(y//p for y in numerators)
    remains_zero = tuple(flag and y % p == 0 for flag, y in zip(zero, numerators[6:]))
    surplus = (next_carries[0]-next_carries[1]-next_carries[2]
               + next_carries[3]-next_carries[4]-next_carries[5] - sum(remains_zero))
    return next_carries, remains_zero, surplus


def certify_band(e, t):
    numerator, constant, factors = band(e, t)
    print(f'Offset {2*t-e}: P={numerator}, D={constant} * {factors}')
    assert all(shift >= 0 for shift, slope in factors if slope == 1)
    threshold = 4*t+24
    lower_bound = t-e+1
    forms = [(2*e-2, 4), (e-1, 2), (e, 2), (0, 2), (0, 1), (1, 1), *factors]
    total_prefixes = 0
    for p in range(2, threshold+1):
        if any(p % k == 0 for k in range(2, isqrt(p)+1)):
            continue
        # All prime powers above threshold have nonnegative carry surplus.
        exponent = 0
        q = p
        constant_loss = valuation(constant, p, constant.bit_length())
        loss_bound = constant_loss
        while q <= threshold:
            deficits = []
            for r in range(q):
                floors = [(slope*r+shift)//q for shift, slope in forms[:6]]
                carries = floors[0]-floors[1]-floors[2]+floors[3]-floors[4]-floors[5]
                deficits.append(sum((slope*r+shift) % q == 0 for shift, slope in factors)-carries)
            loss_bound += max(0, *deficits)
            exponent += 1
            q *= p
        prefix = max(exponent, loss_bound)
        queue = deque()
        visited = set()
        total_prefixes += p**prefix
        for n in range(p**prefix):
            balance = valuation(value(numerator, n), p, loss_bound) - constant_loss
            carries = tuple(shift for shift, _ in forms)
            zero = (True,) * len(factors)
            m = n
            for _ in range(prefix):
                m, digit = divmod(m, p)
                carries, zero, surplus = step(forms, carries, zero, p, digit)
                balance += surplus
            if balance < 0:
                state = (carries, zero, balance, min(n, lower_bound), min(p**prefix, lower_bound))
                if state not in visited:
                    visited.add(state)
                    queue.append(state)
        while queue:
            carries, zero, balance, magnitude, place = queue.popleft()
            if magnitude == lower_bound and not any(carries) and not any(zero):
                raise AssertionError((e, t, p, balance, 'negative valuation after final digit'))
            for digit in range(p):
                next_carries, next_zero, surplus = step(forms, carries, zero, p, digit)
                if balance+surplus >= 0:
                    continue
                state = (next_carries, next_zero, balance+surplus,
                         min(lower_bound, magnitude+place*digit), min(lower_bound, place*p))
                if state not in visited:
                    visited.add(state)
                    queue.append(state)
        if visited:
            print(f'  p={p}: {p**prefix} prefixes, {len(visited)} reachable deficit states')
    print(f'  {total_prefixes} prefixes checked, certified for all n >= {lower_bound}')


def controls():
    code = Path(__file__).resolve().parent
    published_formula = run_path(str(code / 'probe.py'))
    kernel, x1 = published_formula['kernel'], published_formula['x1']
    interpolated_limit = run_path(str(code / 'verify.py'))['interpolated_limit']

    for a in range(2, 81):
        assert sum(Fraction((-1)**j*j*catalan(j)*x1(a, j)*comb(a+j-2, 2*j-a),
                            4**j*(2*j-1)) for j in range((a+1)//2, 2*a-1)) == 0
    interpolated = 0
    for (e, t), h in product(product((0, -1), range(1, 9)), range(1, 9)):
        n = t-e+h
        a, b = 2*n+e, n+t
        numerator, constant, factors = band(e, t)
        denominator = constant * prod(shift+slope*n for shift, slope in factors)
        expected = Fraction((-1)**(a+n) * catalan(a-1)*catalan(n)*value(numerator, n), denominator)
        assert expected == 2**(2*a+2*b-2)*kernel(a,b), (e, t, n)
        if t == 3:
            assert expected.denominator == 1, (a, b, expected)
            assert expected == 2**(2*a+2*b-2)*interpolated_limit(a, b), (a, b)
            interpolated += 1
    print('Exact controls: 79 complete sums and 128 scaled published-formula values')
    print(f'Original finite-kernel checks: {interpolated} exact interpolated limits')


if __name__ == '__main__':
    certificate_identity()
    controls()
    for e in (0, -1):
        certify_band(e, 3)
