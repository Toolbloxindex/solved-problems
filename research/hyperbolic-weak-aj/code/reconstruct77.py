#!/usr/bin/env python3
"""Reconstruct a bivariate recurrence candidate over F_65537 from modular fits."""

import argparse
import json
from pathlib import Path

PRIME = 65537


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def plus(p, q, scale=1):
    out = list(p) + [0] * max(0, len(q)-len(p))
    for i, value in enumerate(q):
        out[i] = (out[i] + scale*value) % PRIME
    return trim(out)


def product(p, q):
    out = [0] * (len(p)+len(q)-1)
    for i, left in enumerate(p):
        for j, right in enumerate(q):
            out[i+j] += left*right
    return trim([value % PRIME for value in out])


def divide(p, q):
    if not q:
        raise ZeroDivisionError
    remainder = list(p)
    quotient = [0] * (len(p)-len(q)+1)
    inverse = pow(q[-1], -1, PRIME)
    for k in range(len(quotient)-1, -1, -1):
        scale = remainder[k+len(q)-1] * inverse % PRIME
        quotient[k] = scale
        if scale:
            for i, value in enumerate(q):
                remainder[k+i] = (remainder[k+i] - scale*value) % PRIME
    return trim(quotient), trim(remainder)


def evaluate(poly, point):
    result = 0
    for value in reversed(poly):
        result = (result*point+value) % PRIME
    return result


def monic(poly):
    inverse = pow(poly[-1], -1, PRIME)
    return [value*inverse % PRIME for value in poly]


def gcd(p, q):
    while q:
        p, q = q, divide(p, q)[1]
    return monic(p)


class Newton:
    def __init__(self, points):
        self.points = points
        self.inverse_differences = [
            [pow(points[i]-points[i-k], -1, PRIME) for i in range(k, len(points))]
            for k in range(1, len(points))]
        self.modulus = [1]
        for point in points:
            self.modulus = product(self.modulus, [-point % PRIME, 1])

    def interpolate(self, values):
        differences = list(values)
        for k, row in enumerate(self.inverse_differences, 1):
            for i in range(len(differences)-1, k-1, -1):
                differences[i] = (differences[i]-differences[i-1])*row[i-k] % PRIME
        result = []
        for point, coefficient in zip(reversed(self.points), reversed(differences)):
            if result:
                result = [(coefficient-point*result[0]) % PRIME] + [
                    (result[j-1]-point*result[j]) % PRIME for j in range(1, len(result))] + [result[-1]]
            elif coefficient:
                result = [coefficient]
        return result

    def rational_denominator(self, training, holdout):
        left, right = self.modulus, self.interpolate([v for _, v in training])
        if not right and all(not v for _, v in holdout):
            return [1]
        prior, current = [], [1]
        while right:
            # Skip the large-degree interpolant and require slack for validation.
            if len(right) + len(current) + 10 <= len(self.points) and all(
                    evaluate(current, q) and evaluate(right, q) == value*evaluate(current, q) % PRIME
                    for q, value in holdout):
                if all(evaluate(current, q) and evaluate(right, q) == value*evaluate(current, q) % PRIME
                       for q, value in training):
                    return monic(current)
            quotient, remainder = divide(left, right)
            left, right = right, remainder
            prior, current = current, plus(prior, product(quotient, current), -1)
        return None


def read_fibres(path):
    samples = sorted((json.loads(line) for line in path.read_text().splitlines()), key=lambda row: row['k'])
    return [(row['q'], sum(row['coefficients'], [])) for row in samples if row['coefficients'] is not None]


def reconstruct(samples, training_count):
    training = samples[:training_count]
    holdout = samples[training_count:]
    points = [q for q, _ in training]
    newton = Newton(points)
    denominator = [1]
    for shift, e in [(0, 9), (1, 6), (2, 3), (3, 0), (4, 0), (5, 0), (6, 2), (7, 6), (8, 10),
                     (5, 58), (0, 31), (8, 24)]:
        index = 60*shift + e
        current = newton.rational_denominator([(q, row[index]) for q, row in training],
                                               [(q, row[index]) for q, row in holdout])
        if current is None:
            raise ValueError(f'no rational reconstruction for L^{shift} Q^{e}')
        common = gcd(denominator, current)
        quotient, remainder = divide(current, common)
        assert not remainder
        denominator = product(denominator, quotient)
    print('common denominator degree', len(denominator)-1, flush=True)
    den_values = [evaluate(denominator, q) for q in points]
    assert all(den_values)
    columns = list(zip(*(row for _, row in training)))
    coefficients = [newton.interpolate([a*b % PRIME for a, b in zip(column, den_values)])
                    for column in columns]
    for q, row in holdout:
        value = evaluate(denominator, q)
        assert value
        mismatches = [(i//60, i%60) for i, (poly, c) in enumerate(zip(coefficients, row))
                      if evaluate(poly, q) != value*c % PRIME]
        if mismatches:
            raise ValueError(f'holdout {q} fails at {mismatches[:15]} ({len(mismatches)} entries)')
    assert coefficients[5*60+59] == denominator
    assert max(map(len, coefficients)) < training_count - 10
    return coefficients


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fibres', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--training', type=int, default=590)
    args = parser.parse_args()
    samples = read_fibres(args.fibres)
    if len(samples) < args.training + 12:
        raise ValueError('fewer than 12 held-out bracket points')
    coefficients = reconstruct(samples, args.training)
    terms = [
        [[k, e, c] for e in range(60) for k, c in enumerate(coefficients[60*j+e]) if c]
        for j in range(9)]
    certificate = {'prime': PRIME, 'training_points': args.training, 'holdout_points': len(samples)-args.training,
                   'max_q_exponent': max(map(len, coefficients))-1,
                   'normalization': [5, 59], 'coefficients_by_shift': terms}
    args.output.write_text(json.dumps(certificate, separators=(',', ':')) + '\n')
    print({k: v for k, v in certificate.items() if k != 'coefficients_by_shift'},
          'terms', sum(map(len, terms)))


if __name__ == '__main__':
    main()
