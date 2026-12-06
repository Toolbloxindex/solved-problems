#!/usr/bin/env python3
"""Verify rank outputs, controls, and the lifted stage-2 operator."""

import argparse
import json
from math import gcd
from pathlib import Path
import subprocess

from lift77 import as_terms, classical
from modular import c_coefficients_74
import monodromy77
import reconstruct77 as poly


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data'
PRIMARY = 65537


def controls(evaluator, base):
    n_samples = 36
    command = [str(evaluator), '74', str(base), str(n_samples), 'factorial']
    actual = list(map(int, subprocess.check_output(command).split()))
    q = pow(base, 4, PRIMARY)  # The published 7_4 control is mirrored in this convention.
    cyclotomic = c_coefficients_74(q, n_samples)
    for n, value in enumerate(actual, 1):
        center = pow(q, n, PRIMARY) + pow(q, -n, PRIMARY)
        kernel = result = 1
        for k in range(1, n):
            kernel = kernel*(center-pow(q, k, PRIMARY)-pow(q, -k, PRIMARY)) % PRIMARY
            result = (result + cyclotomic[k]*kernel) % PRIMARY
        assert result == value
    command[1] = '77'
    values = list(map(int, subprocess.check_output(command).split()))
    # Knot Atlas 7_7, Coloured Jones Polynomials, index 2 (dimension 3).
    assert values[2] == {3: 11811, 27: 40808}[base]
    return {'bracket_point': base, 'factorial_matrix_matches': n_samples,
            'published_74_windows': n_samples, 'atlas_77_dimension_three': values[2]}


def project(terms, q):
    coeffs = monodromy77.specialize(terms, q)
    return [row + [0]*(60-len(row)) for row in coeffs]


def verify_sequence(terms, color_path, base):
    values = list(map(int, color_path.read_text().split()))
    q = pow(base, -4, PRIMARY)
    coeffs = project(terms, q)
    point = q
    for n in range(len(values)-8):
        window = values[n:n+9]
        total = sum(v*poly.evaluate(c, point) for c, v in zip(coeffs, window)) % PRIMARY
        assert total == 0, (base, n+1)
        point = point*q % PRIMARY
    common = []
    for row in coeffs:
        common = poly.gcd(common, poly.trim(row))
    assert common == [1]
    return {'bracket_point': base, 'windows': len(values)-8, 'primitive_in_meridian': True}


def verify_third(terms, samples_path):
    prime = 1179649
    samples = poly.read_fibres(samples_path)
    assert len(samples) == 16
    for q, row in samples:
        scale = 2*pow(q, 241, prime)*(q-2) % prime
        assert scale
        qpowers = [pow(q, k, prime) for k in range(243)]
        actual = [0]*540
        for j, block in enumerate(terms):
            for k, e, c in block:
                i = 60*j+e
                actual[i] = (actual[i]+c*qpowers[k]) % prime
        assert actual == [c*scale % prime for c in row]
    return {'prime': prime, 'points': len(samples), 'entries_per_point': 540}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('evaluator', type=Path)
    parser.add_argument('scratch', type=Path)
    parser.add_argument('--third-fibres', type=Path)
    args = parser.parse_args()
    integer = json.loads((DATA / 'stage2-candidate77.json').read_text())
    modular = json.loads((DATA / 'stage2-candidate77-mod65537.json').read_text())
    terms = integer['coefficients_by_shift']
    lifted = as_terms(integer)
    reduced = as_terms(modular)
    assert all(2*reduced.get(term, 0) % PRIMARY == lifted.get(term, 0) % PRIMARY
               for term in reduced.keys() | lifted.keys())
    assert len(lifted) == 28876 and max(map(abs, lifted.values())) == 1279741724
    assert gcd(*lifted.values()) == 1
    assert classical(lifted, DATA / 'comparison.json') == integer['specialization_q1']
    results = {'summands': len(lifted), 'integer_specialization_identity': True,
               'controls': [controls(args.evaluator, a) for a in (3, 27)],
               'candidate_windows': [verify_sequence(terms, args.scratch / f'colors-{a}', a) for a in (3, 27)]}
    if args.third_fibres:
        results['third_prime'] = verify_third(terms, args.third_fibres)
    print(json.dumps(results, separators=(',', ':')))


if __name__ == '__main__':
    main()
