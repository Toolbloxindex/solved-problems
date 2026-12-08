"""Check the supplied cycle clauses and build the canonical-coverage CNF."""

import argparse
import gzip
from itertools import combinations
from pathlib import Path

from construct import necklaces


def masks(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as source:
        for record in source:
            words = record.split()[0]
            assert len(words) == 64
            yield [
                offset + i
                for offset in range(0, 256, 64)
                for block in [int(words[offset // 4 : offset // 4 + 16], 16)]
                for i in range(64)
                if (block >> i) & 1
            ]


def clauses(k, cycles_path, masks_path):
    n = 1 << (k - 1)
    groups = list(necklaces(k))
    for group in groups:
        yield [word + 1 for word in group]
        for a, b in combinations(group, 2):
            yield [-a - 1, -b - 1]
    # The homopolymer loops are fixed by their singleton necklaces.
    yield [n + 1]
    for v in range(1, n):
        yield [-v - 1, -n - v - 1]
    opener = gzip.open if cycles_path.suffix == ".gz" else open
    with opener(cycles_path, "rt") as source:
        for line in source:
            cycle = list(map(int, line.split()))
            assert cycle and all(0 <= word < 2 * n for word in cycle)
            assert len({word >> 1 for word in cycle}) == len(cycle)
            for a, b in zip(cycle, cycle[1:] + cycle[:1]):
                assert (a & (n - 1)) == b >> 1
            yield [word + 1 for word in cycle]
    for selected in masks(masks_path):
        selected_set = set(selected)
        assert len(selected) == len(groups)
        assert all(len(selected_set.intersection(group)) == 1 for group in groups)
        yield [-word - 1 for word in selected]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("cycles", type=Path)
    parser.add_argument("tree", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    formula = list(clauses(args.order, args.cycles, args.tree))
    with args.output.open("w") as out:
        print(f"p cnf {1 << args.order} {len(formula)}", file=out)
        for clause in formula:
            print(*clause, 0, file=out)
    print(f"validated coverage CNF: {len(formula)} clauses")


if __name__ == "__main__":
    main()
