#!/usr/bin/env python3
"""Check the constrained-converse witness. The proof covers all real laws."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import product


def witness(p):
    z0 = p[0] + p[3]
    z1 = p[1] + p[2]
    if not z0 or not z1:
        return [tuple(mass if i == atom else 0 for i in range(4))
                for atom, mass in enumerate(p) if mass]
    a, b = p[0] / z0, p[1] / z1
    corners = ((z0, z1, 0, 0), (0, 0, z1, z0), (z0, 0, z1, 0), (0, z1, 0, z0))
    weights = (a * b, (1 - a) * (1 - b), a * (1 - b), (1 - a) * b)
    return [tuple(weight * v for v in corner) for corner, weight in zip(corners, weights) if weight]


def check(p, slices):
    assert len(slices) <= 4
    assert tuple(map(sum, zip(*slices))) == p
    for a, b, c, d in slices:
        assert min(a, b, c, d) >= 0
        assert a * d == b * c
        assert a + d == (p[0] + p[3]) * (a + b + c + d)
        assert (not a or not d) and (not b or not c)


def cmi(a, b, c=''):
    terms = Counter()
    for key, sign in ((a + c, 1), (b + c, 1), (a + b + c, -1), (c, -1)):
        if key:
            terms[''.join(sorted(set(key)))] += sign
    return terms


def check_identity():
    # Check before specializing the joint law to the witness or setting terms to zero.
    terms = Counter()
    summands = ((1, 'X', 'Y', 'T'), (1, 'T', 'J', ''), (1, 'T', 'J', 'XY'),
                (-1, 'X', 'Y', 'TJ'), (-1, 'T', 'J', 'X'), (-1, 'T', 'J', 'Y'),
                (-1, 'X', 'Y', ''), (1, 'X', 'Y', 'J'))
    for sign, a, b, c in summands:
        for key, value in cmi(a, b, c).items():
            terms[key] += sign * value
    assert all(value == 0 for value in terms.values())
    return len(terms)


def check_block(p, slices):
    parity = (0, 1, 1, 0)
    for first, second in product(slices, repeat=2):
        restricted_mass = {}
        for x_y_first, x_y_second in product(range(4), repeat=2):
            m = first[x_y_first] * second[x_y_second]
            z = (parity[x_y_first], parity[x_y_second])
            if m:
                assert z not in restricted_mass
                restricted_mass[z] = m
        parity_law = (p[0] + p[3], p[1] + p[2])
        for z1, z2 in product(range(2), repeat=2):
            assert restricted_mass.get((z1, z2), 0) == sum(first) * sum(second) * parity_law[z1] * parity_law[z2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--denominator', type=int, default=20)
    n = parser.parse_args().denominator
    assert n > 0
    checked = 0
    for a in range(n + 1):
        for b in range(n + 1 - a):
            for c in range(n + 1 - a - b):
                p = tuple(Fraction(m, n) for m in (a, b, c, n - a - b - c))
                check(p, witness(p))
                checked += 1
    p = tuple(Fraction(m, 20) for m in (9, 5, 5, 1))
    slices = witness(p)
    check_block(p, slices)
    print(json.dumps({'grid_denominator': n, 'grid_laws': checked,
                      'target_joint_T_and_XY_slices': [[str(m) for m in row] for row in slices],
                      'target_two_copy_witness': 'PASS',
                      'symbolic_chain_rule_coefficients_zero': check_identity()}))


if __name__ == '__main__':
    main()
