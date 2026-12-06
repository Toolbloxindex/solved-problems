#!/usr/bin/env python3
"""Certify initial cyclotomic residuals using a characteristic-zero height bound."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from exact77 import evaluate_jones


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operator', type=Path)
    parser.add_argument('--windows', type=int, default=8)
    args = parser.parse_args()
    terms = json.loads(args.operator.read_text())['coefficients_by_shift']
    order = len(terms)-1
    count = args.windows+order
    operator_height = sum(abs(c) for row in terms for _, _, c in row)
    # The denominator of the divided difference for C(k), at node m, is
    # a signed monomial times (q;q)_(k+1-m)*(q;q)_(k+1+m)/((1-q^m)*(1-q^(2m))).
    # Multiply all windows by (q;q)_(count-1)*(q;q)_(2*count).
    # The cleared cofactor has at most 3*count+1 factors of height 2.
    height = operator_height * count * count**5 * 4**(5*count) * 2**(3*count+1)
    bits = (height+1).bit_length()//4+1
    bracket = 1 << bits
    q = Fraction(1, bracket**4)
    roots = [None] + [q**n+q**(-n) for n in range(1, count+1)]
    values = []
    for n in range(1, count+1):
        value = evaluate_jones(n, bracket)
        basis = Fraction(1)
        for k, previous in enumerate(values, 1):
            value -= basis*previous
            basis *= roots[n]-roots[k]
        values.append(value/basis)
    for n in range(1, args.windows+1):
        numerator = sum(values[n+j-1]*sum(c*q**(k+n*e) for k, e, c in row)
                        for j, row in enumerate(terms))
        if numerator:
            raise ValueError(f'nonzero exact cyclotomic residual at n={n}')
    print(json.dumps({'windows': args.windows, 'max_color': count, 'cleared_height_bits': height.bit_length(),
                      'bracket_power_of_two': bits, 'characteristic_zero': True}))


if __name__ == '__main__':
    main()
