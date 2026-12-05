#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Enumerate the central projection for at most four nonaffine charts."""
from collections import defaultdict
from itertools import combinations_with_replacement, product
import json


def histogram(differences):
    shifts = [(differences[i] + differences[(i + 1) % 5]) % 5 for i in range(5)]
    return tuple(differences.count(a) for a in range(5)) + tuple(
        shifts.count(2*a % 5) for a in range(5)
    )


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def bucket(counts):
    return tuple(a % 5 for a in counts[:5]) + tuple(
        a - b for a,b in zip(counts[:5], counts[5:])
    )


def opposite(key):
    return tuple(-a % 5 for a in key[:5]) + tuple(-v for v in key[5:])


def main():
    types = defaultdict(set)
    for first in product(range(5), repeat=4):
        differences = (*first, -sum(first) % 5)
        if len(set(differences)) > 1:
            canonical = min(differences[r:] + differences[:r] for r in range(5))
            types[histogram(differences)].add(canonical)
    keys = sorted(types)
    zero = (0,) * 10
    print(json.dumps({"nonaffine_derivative_words": 620, "distinct_histogram_pairs": len(keys)}))
    table = defaultdict(list)
    for indices in combinations_with_replacement(range(len(keys)), 2):
        counts = add(*(keys[i] for i in indices))
        if max(counts) <= 10:
            table[bucket(counts)].append((indices, counts))
    for n in range(1, 5):
        normalized = []
        prefix = n if n <= 2 else n - 2
        for indices in combinations_with_replacement(range(len(keys)), prefix):
            counts = add(*(keys[i] for i in indices))
            if n <= 2:
                if max(counts) <= 10 and bucket(counts) == zero:
                    normalized.append(indices)
                continue
            for other, tail in table[opposite(bucket(counts))]:
                if indices[-1] <= other[0] and max(add(counts, tail)) <= 10:
                    normalized.append(indices + other)
        print(json.dumps({"nonaffine": n, "histogram_multisets": len(normalized)}))
        for indices in normalized:
            selected = [keys[i] for i in indices]
            counts = add(*selected)
            affine = [(10-a)//5 for a in counts[:5]]
            assert sum(affine) == 10-n
            assert n == 4 and all(len(types[k]) == 1 for k in selected)
            doubled, = (a for a, times in enumerate(affine) if times == 2)
            assert all(k[doubled] == k[5+doubled] == 0 for k in selected)
            print(json.dumps({"pairs": selected,
                              "derivatives_up_to_rotation": [min(types[k]) for k in selected],
                              "affine_slope_multiplicities": affine}))


if __name__ == "__main__":
    main()
