#!/usr/bin/env python3
"""Invert the Habiro triangular expansion at a nonsingular finite-field point."""

import argparse
import sys


def basis(point, powers, prime):
    value = 1
    yield value
    for root in powers:
        value = value * (point - root) % prime
        yield value


def invert(jones, q, prime):
    points = []
    point, opposite = q, pow(q, -1, prime)
    q_inverse = opposite
    coefficients = []
    for value in jones:
        x = (point + opposite) % prime
        row = list(basis(x, points, prime))
        if not row[-1]:
            raise ValueError('Habiro diagonal vanishes at this color')
        residual = value - sum(a * b for a, b in zip(row, coefficients))
        coefficients.append(residual * pow(row[-1], -1, prime) % prime)
        points.append(x)
        point = point * q % prime
        opposite = opposite * q_inverse % prime
    return coefficients, points


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bracket', type=int)
    parser.add_argument('--prime', type=int, default=65537)
    args = parser.parse_args()
    jones = [int(value) for value in sys.stdin]
    q = pow(args.bracket, -4, args.prime)
    coefficients, points = invert(jones, q, args.prime)
    for color, x in enumerate(points, 1):
        value = sum(a * b for a, b in zip(basis(x, points[:color - 1], args.prime), coefficients))
        if value % args.prime != jones[color - 1]:
            raise ValueError(f'round trip failed at color {color}')
    # The existing interpolator takes n>=1, so it fits the sequence C(n-1).
    print(*coefficients, sep='\n')


if __name__ == '__main__':
    main()
