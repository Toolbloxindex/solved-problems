"""Verify every height-three-or-higher candidate through 15 from small tables.

This replay needs only the supplied JSON, LNY Theorem 1 and the two
obstructions proved in RESULT.md. It does not import the source catalogue.
"""

import argparse
from collections import Counter
from itertools import product
import json
from math import gcd, prod
from pathlib import Path
from time import perf_counter

from verify import isomorphic, validate


def prime_factors(k):
    return {p for p in range(2, k + 1)
            if k % p == 0 and all(p % q for q in range(2, p))}


def integer_partitions(total, floor=1):
    if total == 0:
        yield ()
    for first in range(floor, total + 1):
        for rest in integer_partitions(total - first, first):
            yield (first, *rest)


def factorisations(k):
    if k == 1:
        yield ()
    for first in range(2, k + 1):
        if k % first == 0:
            for tail in factorisations(k // first):
                yield (first, *tail)


def candidates(n):
    answer = set()
    for parts in integer_partitions(n):
        if len(parts) < 2:
            continue
        for sequences in product(*(factorisations(part) for part in parts)):
            if max(map(len, sequences)) < 2:
                continue
            if all(prime_factors(b) <= prime_factors(a)
                   for seq in sequences for a, b in zip(seq, seq[1:])):
                answer.add(tuple(sorted(sequences)))
    return answer


def obstruction(shape):
    for i, seq in enumerate(shape):
        others = prod(prod(branch) for j, branch in enumerate(shape) if i != j)
        if any(gcd(p, others) == 1 for p in prime_factors(prod(seq[1:]))):
            return "prime-support obstruction"
    deep = [seq for seq in shape if len(seq) > 1]
    if len(deep) == 1 and len(deep[0]) == 2 and deep[0][0] == 2 and deep[0][1] > 2:
        return "two-block obstruction"
    return None


def branching(tree):
    if not tree:
        return ()
    child = branching(tree[0])
    assert all(branching(other) == child for other in tree)
    return (len(tree), *child)


def expand(sequence):
    if sequence:
        return (expand(sequence[1:]),) * sequence[0]
    return ()


def verify_order(folder, n):
    if n <= 13:
        entries = json.loads((folder / f"order-{n:02d}.json").read_text())["trees"]
        tables = {tuple(sorted(map(branching, entry["shape"]))): [
            w["table"] for w in entry["witnesses"]
        ] for entry in entries if entry["height"] >= 3}
    else:
        entries = json.loads((folder / f"extension-{n:02d}.json").read_text())
        tables = {tuple(map(tuple, entry["branches"])): entry["witnesses"]
                  for entry in entries if "witnesses" in entry}

    counts = Counter()
    consumed = set()
    for shape in sorted(candidates(n)):
        reason = obstruction(shape)
        if reason:
            counts[reason] += 1
            continue
        assert shape in tables, (n, shape)
        a, b = tables[shape]
        expected = tuple(sorted(map(expand, shape)))
        for table in (a, b):
            assert len(table) == n
            validate(table, expected)
        assert not isomorphic(a, b)
        consumed.add(shape)
        counts["two verified witnesses"] += 1
    assert consumed == tables.keys()
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    args = parser.parse_args()
    for n in range(1, 16):
        start = perf_counter()
        counts = verify_order(args.data, n)
        print(json.dumps({"order": n, "wall_seconds": perf_counter() - start, **counts}),
              flush=True)


if __name__ == "__main__":
    main()
