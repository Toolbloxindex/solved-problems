#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the repaired equal-anchor branch using the compressed V keys."""

from collections import Counter
from itertools import combinations
from pathlib import Path


P = 11
COLUMNS = frozenset(range(10))
ROOTS = tuple(a for a in range(2, P) if pow(a, 5, P) == 1)
SQUARES = {a * a % P for a in range(1, P)}


def boundary_checks():
    for root in ROOTS:
        coefficient = (3 + pow(root, 2, P) + pow(root, -2, P)) % P
        diagonal = coefficient * pow(5, -1, P) % P
        for i in range(1, 5):
            for k in range(P):
                endpoints = [(k, 0), (k, i), (k, -i % 5)]
                for phase in (-2, 2):
                    # The neighbor of x_i in phase s has these coordinates.
                    leaf = (pow(root, phase, P) * k % P, i * phase % 5)
                    # From phase s, a leaf edge of step -s keeps both.
                    endpoints.append(leaf)
                assert {center for _, center in endpoints} == set(range(5))
                assert (len({value for value, _ in endpoints}) == 1) == (k == 0)
                assert sum(value for value, _ in endpoints) % P == coefficient * k % P
        slope_zero_total = (diagonal + 10) % P
        assert slope_zero_total in (1, 9)
        print(f"mu={root}: moment diagonal={diagonal}, slope-zero row total={slope_zero_total}")

    for exponent in (2, 3, 4):
        for sign in (-1, 1):
            possibilities = []
            for label in range(P):
                endpoints = {
                    (q * label + sign * pow(q, 1 - exponent, P)) % P
                    for q in SQUARES
                }
                if 0 not in endpoints and len(endpoints) == 5:
                    possibilities.append(label)
            assert possibilities == [0]
    print("At each protected central coordinate the only own-slope input is u=0")


def assign_slopes(rows, available):
    """Place the indexed nonzero slopes, only in zero entries of their rows."""
    if not rows:
        yield available
        return
    for pair in combinations(sorted(j for j in available if rows[0][j] == 0), 2):
        yield from assign_slopes(rows[1:], available.difference(pair))


def scan():
    # A row contributes at most 3 per mixed column, so two columns cannot
    # realize total 9. Enumerate total 1 with all possible nonzero slopes.
    directory = Path(__file__).resolve().parents[1] / "data" / "stage10"
    for matching in range(3):
        source = directory / f"compressed-{matching}.txt"
        keys = [line.split()[1] for line in source.read_text().splitlines()]
        zero_pairs = 0
        candidates = Counter()
        for key in keys:
            rows = tuple(tuple(map(int, key[j:j+10])) for j in range(0, 40, 10))
            assert len(key) == 40 and all(max(row) <= 3 for row in rows)
            for pair in combinations(sorted(COLUMNS), 2):
                if all(row[pair[0]] + row[pair[1]] == 1 for row in rows):
                    zero_pairs += 1
                    count = sum(1 for _ in assign_slopes(rows, COLUMNS.difference(pair)))
                    if count:
                        candidates[key] += count
        print(f"m={matching}: keys={len(keys)}, zero-slope pairs={zero_pairs}, "
              f"extendible assignments={sum(candidates.values())}")
        assert not candidates, candidates


if __name__ == "__main__":
    boundary_checks()
    scan()
