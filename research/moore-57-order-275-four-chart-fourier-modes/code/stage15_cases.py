#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Enumerate indexed four-chart, empty-matching cases for the F11 test."""
from collections import Counter
from itertools import combinations, permutations
import json

from stage14_slots import ORDERINGS, SUPPORTS, basis, central_row, dot, eliminate, inputs


def cases():
    for matching, number, key, matrix, mixed, audit in inputs():
        if matching or audit['rank'] > 4:
            continue
        pivots = basis(matrix)
        candidates = []
        for cubic in SUPPORTS:
            a = tuple(cubic.index(j) + 1 if j in cubic else 0 for j in range(10))
            if any(dot(row, a) for row in matrix):
                continue
            bad = tuple(i for i, row in enumerate(mixed) if dot(row, a))
            if len(bad) <= 1:
                candidates.append((cubic, eliminate(a, pivots), bad))
        for indices in ORDERINGS:
            for d in range(5):
                row_d = indices.index(d) if d else None
                target = eliminate(tuple(dot(col, tuple(i - d for i in indices))
                                         for col in zip(*mixed)), pivots)
                for cubic, residue, bad in candidates:
                    if residue != target or (bad and bad != (row_d,)):
                        continue
                    affine = tuple(j for j in range(10) if j not in cubic)
                    for pair in combinations(affine, 2):
                        j, k = pair
                        if any((row[j] + row[k] + (mixed[row_d][h] if d else 0)) % 5
                               for h, row in enumerate(matrix)):
                            continue
                        own_count = mixed[row_d][j] + mixed[row_d][k] if d else 0
                        if own_count % 5:
                            continue
                        free = tuple(j for j in affine if j not in pair)
                        for perm in permutations(free):
                            by_slope = dict(zip((i for i in range(5) if i != d), perm))
                            if not all(central_row(row, cubic, d, i,
                                                   pair if i == d else (by_slope[i],), 0)
                                       for row, i in zip(mixed, indices)):
                                continue
                            yield number, indices, d, cubic, pair, perm, own_count


if __name__ == '__main__':
    counts = Counter()
    for entry in cases():
        counts[entry[0]] += 1
        print(json.dumps(entry, separators=(',', ':')))
    observed = {}
    with open('data/stage14/slots.txt') as inherited:
        for line in inherited:
            m, n, *_, c = map(int, line.split())
            if not m and c:
                observed[n] = c
    assert counts == observed
