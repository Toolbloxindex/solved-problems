#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent exact ranks from factorizations of actual cycle representatives."""

import csv
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import gcd
from pathlib import Path


@cache
def partitions(weight, largest):
    if weight == 0:
        return ((),)
    return tuple(
        (part,) + rest
        for part in range(min(weight, largest), 0, -1)
        for rest in partitions(weight - part, part)
    )


def reduce_lengths(lengths):
    return tuple(sorted((size - 1 for size in lengths if size > 1), reverse=True))


@cache
def count_subsets(length, size):
    """Count right-cycle supports by the reduced type left inside the target."""
    counts = Counter()
    for points in combinations(range(length), size):
        gaps = [b - a for a, b in zip(points, points[1:])]
        gaps.append(length + points[0] - points[-1])
        counts[reduce_lengths(gaps)] += 1
    return counts


def count_cycles(length, size):
    """Enumerate all right cycles and explicitly factor the long cycle."""
    counts = Counter()
    for points in combinations(range(length), size):
        for tail in permutations(points[1:]):
            cycle = (points[0],) + tail
            inverse = list(range(length))
            for previous, current in zip(cycle, cycle[1:] + cycle[:1]):
                inverse[current] = previous
            left = [(value + 1) % length for value in inverse]
            unseen = set(range(length))
            sizes = []
            while unseen:
                point = min(unseen)
                size_of_cycle = 0
                while point in unseen:
                    unseen.remove(point)
                    point = left[point]
                    size_of_cycle += 1
                sizes.append(size_of_cycle)
            if len(sizes) == size:
                counts[reduce_lengths(sizes)] += 1
    return counts


@cache
def transpose_row(target):
    """Entries indexed by (right norm, reduced left type)."""
    row = Counter()
    for index, part in enumerate(target):
        outside = target[:index] + target[index + 1:]
        for j in range(1, part + 1):
            for inside, count in count_subsets(part + 1, j + 1).items():
                source = tuple(sorted(outside + inside, reverse=True))
                row[j, source] += count
    return row


def exact_rank(rows):
    """Fraction-free sparse elimination with primitive integer rows."""
    pivots = {}
    for row in rows:
        while row:
            lead = max(row)
            common = gcd(*row.values())
            if common > 1:
                row = {key: value // common for key, value in row.items()}
            if lead not in pivots:
                pivots[lead] = row
                break
            pivot = pivots[lead]
            common = gcd(row[lead], pivot[lead])
            a, b = pivot[lead] // common, row[lead] // common
            reduced = {key: a * value for key, value in row.items()}
            for key, value in pivot.items():
                coefficient = reduced.get(key, 0) - b * value
                if coefficient:
                    reduced[key] = coefficient
                else:
                    reduced.pop(key, None)
            row = reduced
    return len(pivots)


def relation_rank(d, n):
    targets = [p for p in partitions(n, n) if n + len(p) > d]
    rank = exact_rank(
        {key: value for key, value in transpose_row(p).items()
         if n - key[0] + len(key[1]) > d}
        for p in targets
    )
    return len(targets), rank, len(targets) - rank - int(n > d // 2)


def low_degree_nullity(weight, first_index, degree):
    # In weight w the common kernel of D_1,...,D_(b-1) is Q[u_b,u_(b+1),...].
    candidates = [p for p in partitions(weight, weight) if len(p) <= degree]
    rank = exact_rank(
        {key: value for key, value in transpose_row(p).items() if key[0] < first_index}
        for p in candidates
    )
    return len(candidates) - rank


def main():
    for length in range(2, 9):
        for size in range(2, length + 1):
            assert count_cycles(length, size) == count_subsets(length, size), (length, size)
    print("28 single-target controls: exhaustive permutation factors through cycle length 8")

    data = Path(__file__).resolve().parents[1] / "data"
    with (data / "upper-edge.csv").open() as source:
        for row in csv.DictReader(source):
            d, n, dimension, rank, count = map(int, row.values())
            assert (dimension, rank, count) == relation_rank(d, n), (d, n)
    print("26 manuscript replay rows: every rank and relation count agrees over Q")

    for d in range(2, 17):
        for offset in range(3 if d < 16 else 2):
            expected = 0 if offset else 1 + int(d >= 4 and d % 2 == 0)
            assert relation_rank(d, d + offset)[2] == expected, (d, offset)
    print("44 relation ranks over Q: d through 16, offsets 0 to 2 through d=15")

    cases = 0
    for weight in range(2, 18):
        for first_index in range(2, weight + 1):
            assert low_degree_nullity(weight, first_index, first_index - 1) == 0
            assert low_degree_nullity(weight, first_index, first_index) == int(first_index == weight)
            cases += 1
    print(f"{2 * cases} exact degree-lemma ranks in x coordinates: 2 <= b <= w <= 17")


if __name__ == "__main__":
    main()
