#!/usr/bin/env python3
"""Compare the theorem's slope and Euler ratio to a pinned Dunfield checkout."""

import argparse
from fractions import Fraction
from itertools import product
import re
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dunfield_cli', help='Path to montesinos_bdry.py in the pinned checkout')
    args = parser.parse_args()
    count = 0
    print('r\tb\tc\tslope\tsheets\tchi\tchi_per_sheet')
    for r, b, c in product(range(3, 12, 2), range(2, 11, 2), range(3, 14, 2)):
        B, C = b - 1, c - 1
        H = Fraction(B * C, B + C)
        slope = Fraction(2 * C * C, B + C)
        if r - 1 <= H or r <= min(B, C) or slope.denominator == 1:
            continue
        stdout = subprocess.check_output(
            [sys.executable, '-BW', 'ignore::SyntaxWarning', args.dunfield_cli,
             f'-1/{r}', f'1/{b}', f'1/{c}', '-f'], text=True, timeout=15,
        )
        rows = [tuple(map(Fraction, match)) for match in re.findall(
            r'^type \S+ incompressible,.*?slope: ([-/\d]+),.*?sheets: (\d+), euler: (-?\d+)\s*$',
            stdout, re.MULTILINE,
        )]
        fractional = {(s, sheets, chi) for s, sheets, chi in rows if s.denominator > 1}
        if {s for s, _, _ in fractional} != {slope}:
            raise ArithmeticError(f'{r,b,c}: expected one nonintegral slope {slope}, got {fractional}')
        for s, sheets, chi in sorted(fractional):
            if chi / sheets != 2 - r:
                raise ArithmeticError(f'{r,b,c}: got {chi}/{sheets} at {s}')
            print(r, b, c, s, sheets, chi, chi / sheets, sep='\t')
        count += 1
    print(f'# {count} knots checked')


if __name__ == '__main__':
    main()
