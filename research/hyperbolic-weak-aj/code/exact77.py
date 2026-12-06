#!/usr/bin/env python3
"""Certify initial Laurent identities for the lifted candidate by integer evaluation."""

import argparse
from fractions import Fraction
from functools import cache
import json
from pathlib import Path


def evaluate_jones(color, base):
    """Use the factorial Racah sum and the palindromic 4-plat contraction."""
    r = color-1
    a = Fraction(base)
    s = a*a
    twist_exponent = r*(r+2)
    integer = [None] + [(s**k-s**(-k))/(s-1/s) for k in range(1, 2*r+2)]
    factorial = [Fraction(1)]
    for k in range(1, 2*r+2):
        factorial.append(factorial[-1]*integer[k])
    reciprocal = [1/value for value in factorial]
    triangle = [factorial[r-i]*factorial[i]**2*reciprocal[r+i+1] for i in range(r+1)]

    @cache
    def six_j(i, j):
        if i > j:
            return six_j(j, i)
        terms = []
        for z in range(r+j, min(2*r, r+i+j)+1):
            value = factorial[z+1]*reciprocal[2*r-z]
            value *= (reciprocal[z-r-i]*reciprocal[z-r-j]*reciprocal[r+i+j-z])**2
            terms.append(-value if (z+r+i+j) % 2 else value)
        return triangle[i]*triangle[j]*sum(terms)

    crossing_cubes = [(-1)**(r-i)*a**(6*i*(i+1)-3*twist_exponent) for i in range(r+1)]
    weights = [integer[2*i+1]*crossing_cubes[i] for i in range(r+1)]
    contraction = sum(weights[i]*sum(six_j(i, j)*weights[j] for j in range(r+1))**2
                      for i in range(r+1))
    return a**(3*twist_exponent)*contraction/integer[r+1]


def evaluate_window(terms, jones, n, bits):
    top = max(k+n*e for row in terms for k, e, _ in row)
    return sum(jones[n+j]*sum(c << (4*bits*(top-k-n*e)) for k, e, c in row)
               for j, row in enumerate(terms))


def height_bound(terms, max_color):
    # Garoufalidis–Lê, Asymptotics of the colored Jones function of a knot,
    # Theorem 6.2. The diagram has c+2=7 crossings, so ||J_n||_1 <= n^5*4^(5n).
    return sum(abs(c) for row in terms for _, _, c in row)*max_color**5*4**(5*max_color)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operator', type=Path)
    parser.add_argument('--windows', type=int, default=1)
    parser.add_argument('--quick', action='store_true', help='evaluate at A=2 without a height bound')
    args = parser.parse_args()
    terms = json.loads(args.operator.read_text())['coefficients_by_shift']
    height = height_bound(terms, args.windows+8)
    bits = 1 if args.quick else (height+1).bit_length()
    base = 1 << bits
    jones = [None]
    for n in range(1, args.windows+9):
        jones.append(evaluate_jones(n, base))
    assert all(evaluate_window(terms, jones, n, bits) == 0 for n in range(1, args.windows+1))
    print(json.dumps({'windows': args.windows, 'bracket_power_of_two': bits,
                      'laurent_identity_by_height_bound': not args.quick}))


if __name__ == '__main__':
    main()
