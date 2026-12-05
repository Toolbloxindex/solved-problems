#!/usr/bin/env python3
"""Identify the binary hosts and the MacLane dual in the certificate census."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def masks(n, cardinality):
    return [sum(1 << i for i in subset) for subset in combinations(range(n), cardinality)]


def binary_rank(vectors):
    pivots = {}
    for value in vectors:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def represents_binary(n, bases):
    # With one basis put in identity coordinates, replacements determine the
    # unique candidate for each other column over F_2.
    basis = min(bases)
    columns = [i for i in range(n) if basis >> i & 1]
    vectors = []
    for i in range(n):
        if i in columns:
            vectors.append(1 << columns.index(i))
        else:
            vectors.append(sum(
                1 << j for j, b in enumerate(columns)
                if ((basis ^ (1 << b)) | (1 << i)) in bases
            ))
    candidate = {
        sum(1 << i for i in c)
        for c in combinations(range(n), 5)
        if binary_rank(vectors[i] for i in c) == 5
    }
    return bases == candidate


def main():
    types = Counter()
    census = {}
    for line in Path(sys.argv[1]).read_text(encoding="ascii").splitlines():
        i, n, size, *data = map(int, line.split())
        bases = set(data)
        assert len(bases) == size, i
        types[n, represents_binary(n, bases)] += 1
        census[i] = n, bases
    for n in range(5, 9):
        print(f"n={n} binary={types[n, True]} nonbinary={types[n, False]}")

    # Equation (18), arXiv:2611.32956, with labels converted to zero-based
    # census points by the following map.
    lines = ("126", "145", "178", "235", "248", "347", "368", "567")
    relabel = (0, 1, 5, 4, 3, 2, 6, 7)
    nonbases = {sum(1 << relabel[int(point) - 1] for point in line) for line in lines}
    maclane_dual = {255 ^ triple for triple in masks(8, 3) if triple not in nonbases}
    assert census[85] == (8, maclane_dual)
    print(f"MacLane dual is host 85 with {len(maclane_dual)} bases")


if __name__ == "__main__":
    main()
