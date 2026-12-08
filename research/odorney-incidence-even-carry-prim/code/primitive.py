#!/usr/bin/env python3
"""Exact primitive dimensions from multiplication ranks in a truncated box."""
import argparse
from collections import Counter
import json
from math import factorial, isqrt
from pathlib import Path
from time import perf_counter, process_time

PAIRS = ((3, 2), (3, 3), (3, 5), (4, 2), (4, 3), (5, 2))


def compositions(total, n, upper=None):
    if total < 0:
        return
    if n == 1:
        if upper is None or total <= upper[0]:
            yield (total,)
        return
    lower = 0 if upper is None else max(0, total - sum(upper[1:]))
    limit = total if upper is None else min(total, upper[0])
    for first in range(lower, limit + 1):
        for rest in compositions(total - first, n - 1, None if upper is None else upper[1:]):
            yield (first,) + rest


def partitions(total, n, maximum=None):
    maximum = total if maximum is None else min(total, maximum)
    if n == 1:
        if total <= maximum:
            yield (total,)
        return
    for first in range((total + n - 1) // n, maximum + 1):
        for tail in partitions(total - first, n - 1, first):
            yield (first,) + tail


def rank(columns, p):
    pivots = {}
    if p == 2:
        for column in columns:
            bits = sum(1 << i for i in column)
            while bits:
                pivot = bits.bit_length() - 1
                if pivot not in pivots:
                    pivots[pivot] = bits
                    break
                bits ^= pivots[pivot]
    else:
        for column in columns:
            while column:
                pivot = max(column)
                if pivot not in pivots:
                    inverse = pow(column[pivot], -1, p)
                    pivots[pivot] = {i: x * inverse % p for i, x in column.items()}
                    break
                scale = column[pivot]
                for i, x in pivots[pivot].items():
                    value = (column.get(i, 0) - scale * x) % p
                    if value:
                        column[i] = value
                    else:
                        column.pop(i, None)
    return len(pivots)


def power_terms(exponent, n, p):
    if exponent == p:
        return [(tuple(p * (i == j) for j in range(n)), 1) for i in range(n)]
    terms = []
    for step in compositions(exponent, n):
        denominator = 1
        for amount in step:
            denominator *= factorial(amount)
        coefficient = (factorial(exponent) // denominator) % p
        if coefficient:
            terms.append((step, coefficient))
    return terms


def weight_data(u, p):
    n, size = len(u), sum(u)
    slices = [list(compositions(i, n, u)) for i in range(size + 1)]
    indices = [{value: i for i, value in enumerate(layer)} for layer in slices]
    terms = {j: power_terms(j, n, p) for j in {1, p - 1, p}}
    ranks = {}

    def power_rank(start, exponent):
        finish = start + exponent
        if start < 0 or finish > size:
            return 0
        key = (start, exponent)
        if key not in ranks:
            target = indices[finish]

            def columns():
                for point in slices[start]:
                    column = {}
                    for step, coefficient in terms[exponent]:
                        row = target.get(tuple(x + y for x, y in zip(point, step)))
                        if row is not None:
                            column[row] = coefficient
                    yield column

            ranks[key] = rank(columns(), p)
        return ranks[key]

    for t, layer in enumerate(slices):
        r1 = power_rank(t, 1)
        rp1 = power_rank(t - p + 1, p - 1)
        rp = power_rank(t - p + 1, p)
        primitive = len(layer) - r1 - rp1 + rp
        assert 0 <= primitive <= len(layer) - r1
        yield [len(layer), r1, rp1, rp, primitive]


def even_carry(a, p):
    total = sum(a) + 1
    place = p
    while place <= total:
        if (total // place - sum(x // place for x in a)) % 2:
            return False
        place *= p
    return True


def expected_carry(u, p):
    half, parity = divmod(sum(u), 2)
    a = tuple(half - i for i in u)
    return int(not parity and min(a) >= 0 and even_carry(a, p))


def expected_nim(u):
    if any(x % 2 for x in u):
        return 0
    xor = 0
    for value in u:
        xor ^= value // 2
    return int(xor == 0)


def orbit_size(u):
    size = factorial(len(u))
    for count in Counter(u).values():
        size //= factorial(count)
    return size


def sweep(n, p, bound, output):
    start, cpu = perf_counter(), process_time()
    count = mismatch = off_diagonal = max_layer = 0
    bidegrees = Counter()
    dimensions = Counter()
    with output.open("w") as log:
        for degree in range(bound):
            for u in partitions(degree, n):
                values = list(weight_data(u, p))
                log.write(json.dumps([u, values], separators=(",", ":")) + "\n")
                for t, row in enumerate(values):
                    d, e = degree - t, t + 1
                    primitive = row[-1]
                    max_layer = max(max_layer, row[0])
                    count += 1
                    if d != e - 1:
                        off_diagonal += bool(primitive)
                    else:
                        if n == 3:
                            mismatch += primitive != expected_carry(u, p)
                        if p == 2:
                            mismatch += primitive != expected_nim(u)
                        dimensions[e] += primitive * orbit_size(u)
                    if primitive:
                        bidegrees[e - d] += 1
            log.flush()
    return dict(n=n, p=p, bound=bound, orbit_bidegrees=count,
                max_layer=max_layer, normalized_42_mismatches=mismatch,
                off_diagonal_nonzero=off_diagonal,
                nonzero_by_e_minus_d=dict(sorted(bidegrees.items())),
                diagonal_dimensions=dict(sorted(dimensions.items())),
                cpu_s=round(process_time() - cpu, 4), wall_s=round(perf_counter() - start, 4))


def check_controls():
    dimensions = []
    for m in range(1, 5):
        total = 0
        for u in partitions(2 * m - 2, 3):
            actual = list(weight_data(u, 3))[m - 1][-1]
            assert actual == expected_carry(u, 3), (m, u, actual)
            total += actual * orbit_size(u)
        dimensions.append(total)
    assert dimensions == [1, 3, 0, 3]
    known = {(6, 6, 0, 0): 1, (6, 3, 3, 0): 1, (4, 4, 4, 0): 1,
             (4, 4, 3, 1): 1, (3, 3, 3, 3): 3}
    actual = {u: list(weight_data(u, 3))[6][-1] for u in partitions(12, 4)}
    assert {u: x for u, x in actual.items() if x} == known
    print(json.dumps({"even_carry_dimensions": dimensions,
                      "remark_4_3": sorted(known.items()),
                      "remark_4_3_dimension": sum(orbit_size(u) * x for u, x in known.items()),
                      "boxed_ranks": list(weight_data((3, 3, 3, 3), 3))[6]}),
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, action="append", default=[])
    parser.add_argument("--pair", nargs=2, type=int, action="append")
    parser.add_argument("--output", type=Path, default=Path("data"))
    args = parser.parse_args()
    check_controls()
    for bound in args.bound:
        for n, p in args.pair or PAIRS:
            assert n >= 3 and p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))
            filename = args.output / f"ranks-n{n}-p{p}-B{bound}.jsonl"
            print(json.dumps(sweep(n, p, bound, filename)), flush=True)


if __name__ == "__main__":
    main()
