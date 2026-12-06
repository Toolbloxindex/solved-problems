#!/usr/bin/env python3
"""Lift the fitted operator from two primes and check its classical specialization."""

import argparse
import json
from pathlib import Path

import reconstruct77 as poly
from classical import multiply

P1 = 65537
P2 = 786433


def as_terms(data):
    return {(j, e, k): c for j, row in enumerate(data['coefficients_by_shift']) for k, e, c in row}


def second_field(path):
    poly.PRIME = P2
    samples = poly.read_fibres(path)
    assert len(samples) >= 268
    fit = samples[:244]
    check = samples[244:]
    assert len(check) >= 24
    newton = poly.Newton([q for q, _ in fit])
    def denominator(q):
        return pow(q, 241, P2)*(q-2) % P2
    factors = [denominator(q) for q, _ in fit]
    assert all(factors)
    columns = zip(*(row for _, row in fit))
    polys = [newton.interpolate([a*b % P2 for a, b in zip(column, factors)]) for column in columns]
    assert max(map(len, polys)) == 243
    for q, row in check:
        scale = denominator(q)
        assert scale and all(poly.evaluate(v, q) == scale*c % P2 for v, c in zip(polys, row))
    return {(i//60, i%60, k): c for i, row in enumerate(polys) for k, c in enumerate(row) if c}, len(check)


def classical(terms, path):
    coefficients = [{} for _ in range(9)]
    boundary = [{} for _ in range(9)]
    for (j, e, _k), c in terms.items():
        coefficients[j][e] = coefficients[j].get(e, 0) + c
    coefficients = [{e: c for e, c in row.items() if c} for row in coefficients]
    for j, e, c in json.loads(path.read_text())['7_7']['A']:
        assert e % 2 == 0
        boundary[j][e//2] = c
    assert coefficients[0] and coefficients[-1]
    assert all(multiply(c, boundary[-1]) == multiply(a, coefficients[-1])
               for a, c in zip(boundary, coefficients))
    return [{str(e): c for e, c in sorted(row.items())} for row in coefficients]


def lift(first, second):
    product = P1 * P2
    inverse = pow(P1, -1, P2)
    out = {}
    for term in first.keys() | second.keys():
        a, b = 2*first.get(term, 0) % P1, 2*second.get(term, 0) % P2
        c = a + P1*((b-a)*inverse % P2)
        out[term] = c if c <= product//2 else c-product
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('primary', type=Path)
    parser.add_argument('second_fibres', type=Path)
    parser.add_argument('classical', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    first = as_terms(json.loads(args.primary.read_text()))
    second, holdout = second_field(args.second_fibres)
    terms = lift(first, second)
    assert terms[5, 59, 242] == 2 and terms[5, 59, 241] == -4
    specialized = classical(terms, args.classical)
    coeffs = [[] for _ in range(9)]
    for (j, e, k), c in sorted(terms.items()):
        coeffs[j].append([k, e, c])
    cert = {'status': 'interpolated candidate', 'primes': [P1, P2], 'second_prime_holdout': holdout,
            'normalization': [5, 59, 242, 2], 'max_abs_coefficient': max(map(abs, terms.values())),
            'coefficients_by_shift': coeffs, 'specialization_q1': specialized}
    args.output.write_text(json.dumps(cert, separators=(',', ':')) + '\n')
    print('integer lift:', len(terms), 'terms, max coefficient magnitude', cert['max_abs_coefficient'])
    print('integer q=1 cross-products: all nine equal')


if __name__ == '__main__':
    main()
