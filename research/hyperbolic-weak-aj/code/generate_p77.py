#!/usr/bin/env python3
"""Specialize the P-generated sequence at a regular finite-field point."""

import argparse
import json
from pathlib import Path
import sys

from factor_span77 import DATA


PRIME = 65537


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bracket', type=int)
    parser.add_argument('count', type=int)
    parser.add_argument('seeds', type=Path)
    args = parser.parse_args()
    terms = json.loads((DATA / 'stage2-candidate77.json').read_text())['coefficients_by_shift']
    q = pow(args.bracket, -4, PRIME)
    rows = []
    for row in terms:
        coefficients = [0] * (1 + max(b for _, b, _ in row))
        for a, b, c in row:
            coefficients[b] = (coefficients[b] + c * pow(q, a, PRIME)) % PRIME
        rows.append(coefficients)

    count = len(rows)-1
    seeds = [int(value) for value in args.seeds.read_text().split()[:count]]
    assert len(seeds) == count and all(0 <= seed < PRIME for seed in seeds)
    values = seeds.copy()
    point = q
    for n in range(1, args.count-count+1):
        specialized = []
        for row in rows:
            value = 0
            for coefficient in reversed(row):
                value = (value*point + coefficient) % PRIME
            specialized.append(value)
        leading = specialized.pop()
        if not leading:
            raise ValueError(f'leading coefficient vanishes at color {n}')
        residual = sum(coefficient * previous for coefficient, previous in
                       zip(specialized, values[-count:]))
        values.append(-residual * pow(leading, -1, PRIME) % PRIME)
        point = point*q % PRIME
    sys.stdout.write(''.join(f'{value}\n' for value in values))


if __name__ == '__main__':
    main()
