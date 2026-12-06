#!/usr/bin/env python3
"""Reconstruct the small cyclotomic recurrence candidate from independent fibers."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

from habiro77 import invert
import reconstruct77 as poly

ORDER = 6
DEGREE = 17


def fibre(evaluator, interpolator, prime, bracket):
    q = pow(bracket, -4, prime)
    jones = [int(value) for value in subprocess.check_output(
        [evaluator, '77', str(bracket), '232', 'fast']).splitlines()]
    coefficients, _ = invert(jones, q, prime)
    samples = '\n'.join(map(str, coefficients)).encode() + b'\n'
    fit = json.loads(subprocess.check_output(
        [interpolator, str(bracket), '4', str(ORDER), '178', '44', 'coefficients'], input=samples))
    rows = [row['entries'] for index, row in enumerate(fit['basis'])
            if index == 3 and row['degree'] == DEGREE and not row['holdout_errors']]
    if len(rows) != 1:
        raise ValueError(f'no unique fit at bracket {bracket}')
    return q, sum(rows[0], [])


def reconstruct(samples, training_count):
    training, holdout = samples[:training_count], samples[training_count:]
    points = [q for q, _ in training]
    newton = poly.Newton(points)
    denominator = [1]
    for index in range((ORDER+1)*(DEGREE+1)):
        current = newton.rational_denominator([(q, row[index]) for q, row in training],
                                               [(q, row[index]) for q, row in holdout])
        if current is None:
            raise ValueError(f'no rational fit at slot {index}')
        quotient, remainder = poly.divide(current, poly.gcd(current, denominator))
        assert not remainder
        denominator = poly.product(denominator, quotient)
    factors = [poly.evaluate(denominator, q) for q in points]
    assert all(factors)
    coefficients = [newton.interpolate([a*b % poly.PRIME for a, b in zip(column, factors)])
                    for column in zip(*(row for _, row in training))]
    if not all(poly.evaluate(c, q) == value * poly.evaluate(denominator, q) % poly.PRIME
               for q, row in holdout for c, value in zip(coefficients, row)):
        raise ValueError('reconstructed fiber fails holdout')
    assert coefficients[3*(DEGREE+1)+DEGREE] == denominator
    assert max(map(len, coefficients)) < training_count - 10
    return coefficients, denominator


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('evaluator')
    parser.add_argument('interpolator')
    parser.add_argument('output', type=Path)
    parser.add_argument('--training', type=int, default=95)
    parser.add_argument('--holdout', type=int, default=12)
    parser.add_argument('--prime', type=int, default=65537)
    parser.add_argument('--generator', type=int, default=3)
    parser.add_argument('--stride', type=int, default=2)
    parser.add_argument('--workers', type=int, default=3, choices=range(1, 5))
    args = parser.parse_args()
    poly.PRIME = args.prime
    brackets = [pow(args.generator, args.stride*k+1, args.prime)
                for k in range(args.training + args.holdout)]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        samples = list(pool.map(lambda a: fibre(args.evaluator, args.interpolator, args.prime, a), brackets))
    coefficients, denominator = reconstruct(samples, args.training)
    terms = [[[k, e, c] for e in range(DEGREE+1)
              for k, c in enumerate(coefficients[(DEGREE+1)*j+e]) if c]
             for j in range(ORDER+1)]
    certificate = {'prime': args.prime, 'training_points': args.training, 'holdout_points': args.holdout,
                   'max_q_exponent': max(map(len, coefficients))-1, 'normalization': [3, DEGREE],
                   'denominator': denominator, 'coefficients_by_shift': terms}
    args.output.write_text(json.dumps(certificate, separators=(',', ':')) + '\n')
    print({k: v for k, v in certificate.items() if k != 'coefficients_by_shift'},
          'terms', sum(map(len, terms)))


if __name__ == '__main__':
    main()
