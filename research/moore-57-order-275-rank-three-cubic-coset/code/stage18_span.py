#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check matched-row caps against the unrestricted Stage 17 quartic test."""
from collections import Counter
from itertools import product

from redteam17_check import dot, inverse, matrices, principal


def main():
    sizes = Counter()
    spectra = Counter()
    for matching, line, b, v in matrices():
        indices = principal(b)
        rank = len(indices)
        admissible = all(max(row) <= 2 for row in v[:2*matching])
        sizes[matching, rank, admissible] += 1
        if rank > 4:
            continue
        assert rank in (3, 4)
        n_inverse = inverse([[b[i][j] for j in indices] for i in indices])
        columns = [[row[i] for i in indices] for row in b]
        interpolation = [[dot(row, col) % 5 for col in zip(*n_inverse)]
                         for row in columns]
        assert all(dot(row, [b[i][j] for i in indices]) % 5 == b[k][j]
                   for k, row in enumerate(interpolation) for j in range(10))
        counts = Counter()
        for p in product(range(5), repeat=rank):
            q = tuple(dot(row, p) % 5 for row in interpolation)
            if dot(q, q) % 5 or any(dot(row, q) % 5 for row in v):
                continue
            if rank == 4 and dot(p, [dot(row, p) for row in n_inverse]) % 5:
                continue
            counts[sum(x != 0 for x in q)] += 1
        assert counts[0] == 1
        print(matching, line, rank, int(admissible), *(counts[s] for s in range(1, 11)))
        if matching == 2 and admissible:
            assert all(counts[s] == 0 for s in range(1, 6))
        for s in range(1, 11):
            spectra[matching, rank, admissible, s] += counts[s]
    print('counts_by_matching_rank_admissibility', sorted(sizes.items()))
    for matching, rank in product(range(3), (3, 4)):
        print('admissible', matching, rank,
              *(spectra[matching, rank, True, s] for s in range(1, 11)))


if __name__ == '__main__':
    main()
