#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Enumerate the corrected nonzero affine anchor moment kernels."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

from stage11_moments import pairings, reduce


def normalized_kernel(matrix):
    echelon, pivots = reduce(matrix)
    free = [j for j in range(4) if j not in pivots]
    directions = set()
    for coordinates in product(range(11), repeat=len(free)):
        if not any(coordinates):
            continue
        vector = [0] * 4
        for j, value in zip(free, coordinates):
            vector[j] = value
        for row, j in enumerate(pivots):
            vector[j] = -sum(echelon[row][f] * vector[f] for f in free) % 11
        inverse = pow(next(value for value in vector if value), -1, 11)
        directions.add(tuple(value * inverse % 11 for value in vector))
    for vector in directions:
        assert all(sum(a * b for a, b in zip(row, vector)) % 11 == 0 for row in matrix)
    assert len(directions) == (11 ** len(free) - 1) // 10
    return len(pivots), sorted(directions)


def main():
    for mu in (3, 4, 5, 9):
        coefficient = (3 + pow(mu, 2, 11) + pow(mu, -2, 11)) * pow(5, -1, 11) % 11
        for matching in range(3):
            ranks = Counter()
            count = 0
            path = Path(f"data/stage10/compressed-{matching}.txt")
            for index, line in enumerate(path.read_text().splitlines()):
                key = line.split()[1]
                matrix = [list(map(int, key[10 * i:10 * i + 10])) for i in range(4)]
                for pairs in pairings(matrix):
                    moment = [
                        [
                            coefficient * (i == j)
                            + (i != j and i // 2 == j // 2 < matching)
                            + matrix[i][left] + matrix[i][right]
                            for j, (left, right) in enumerate(pairs)
                        ]
                        for i in range(4)
                    ]
                    rank, directions = normalized_kernel(moment)
                    ranks[rank] += 1
                    remaining = sorted(set(range(10)) - {j for pair in pairs for j in pair})
                    for anchors in directions:
                        print(mu, matching, index, key, *remaining,
                              *(j for pair in pairs for j in pair), *anchors)
                        count += 1
            print(f"mu={mu} lambda={coefficient} matching={matching} "
                  f"ranks={dict(sorted(ranks.items()))} directions={count}", file=sys.stderr)


if __name__ == "__main__":
    main()
