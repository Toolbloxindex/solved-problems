#!/usr/bin/env python3
"""Count necessary incidence profiles at a single cross-ratio prime level."""

import argparse
from itertools import combinations
import json
from time import process_time



def count_profiles(n, odd):
    """Count block families, with no assertion of geometric realizability."""
    points = tuple(range(n))
    subsets = [frozenset(c) for size in range(4, n) for c in combinations(points, size)]
    compatible = [
        sum(1 << j for j in range(i + 1, len(subsets))
            if len(block & subsets[j]) <= 2)
        for i, block in enumerate(subsets)
    ]
    third = {}
    if odd:
        for local in map(frozenset, combinations(points, 6)):
            traces = [(i, local - block) for i, block in enumerate(subsets)
                      if len(block & local) == 4]
            for (i, a), (j, b), (k, c) in combinations(traces, 3):
                if not (a & b or a & c or b & c):
                    third[i, j] = third.get((i, j), 0) | (1 << k)

    counts = [0] * (len(subsets) + 1)

    def visit(candidates, selected):
        counts[len(selected)] += 1
        while candidates:
            first = candidates & -candidates
            candidates ^= first
            i = first.bit_length() - 1
            rest = candidates & compatible[i]
            if odd:
                for j in selected:
                    rest &= ~third.get((j, i), 0)
            visit(rest, (*selected, i))

    visit((1 << len(subsets)) - 1, ())
    return dict(block_candidates=len(subsets),
                profiles=sum(counts),
                by_number_of_blocks=counts[:max(i for i, count in enumerate(counts) if count) + 1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=int, choices=range(5, 9))
    args = parser.parse_args()
    output = []
    for n in args.n:
        for odd in (False, True):
            start = process_time()
            result = count_profiles(n, odd)
            output.append(dict(n=n, odd_relative_degree=odd,
                               cpu_seconds=process_time() - start, **result))
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
