#!/usr/bin/env python3
"""Check the lifted cyclotomic candidate against Jones data at an unused prime."""

import argparse
import subprocess
from pathlib import Path

from check_habiro_bridge77 import evaluate, read_operator, specialize
from habiro77 import invert


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operator', type=Path)
    parser.add_argument('evaluator')
    args = parser.parse_args()
    prime = 1179649
    operator = read_operator(args.operator)
    for power in (1, 7, 13):
        bracket = pow(19, power, prime)
        q = pow(bracket, -4, prime)
        jones = [int(value) for value in subprocess.check_output(
            [args.evaluator, '77', str(bracket), '340', 'fast']).splitlines()]
        sequence, _ = invert(jones, q, prime)
        polynomials = specialize(operator, q, prime)
        point = q
        for i in range(len(sequence)-6):
            value = sum(evaluate(polynomial, point, prime)*sequence[i+j]
                        for j, polynomial in enumerate(polynomials))
            if value % prime:
                raise ValueError(f'nonzero residual at bracket {bracket}, index {i+1}')
            point = point*q % prime
        print(f'p={prime}, bracket={bracket}: {len(sequence)-6} cyclotomic windows passed.')


if __name__ == '__main__':
    main()
