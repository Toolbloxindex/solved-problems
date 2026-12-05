#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check moment certificates by minors, and check finite-run coverage."""
import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path


INPUT = Path("data/stage12")
COLUMNS = frozenset(range(10))


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum(
        (-1)**j * value * determinant([row[:j] + row[j + 1:] for row in matrix[1:]])
        for j, value in enumerate(matrix[0]) if value
    )


def rank_by_minors(matrix):
    if determinant(matrix) % 11:
        return 4
    for rank in (3, 2, 1):
        for rows in combinations(matrix, rank):
            for columns in combinations(range(4), rank):
                if determinant([[row[j] for j in columns] for row in rows]) % 11:
                    return rank
    return 0


def slope_positions(rows, available):
    if not rows:
        yield (tuple(sorted(available)),)
        return
    row = rows[-1]
    for pair in combinations(sorted(j for j in available if row[j] == 0), 2):
        for tail in slope_positions(rows[:-1], available.difference(pair)):
            yield (*tail, pair)


def verify_moments():
    directions = defaultdict(set)
    cases = defaultdict(list)
    for line in (INPUT / "moments.txt").read_text().splitlines():
        # Retain digitwise entry values for the exactly four 10-entry rows.
        mu, matching, index, key, *rest = line.split()
        mu, matching, index = map(int, (mu, matching, index))
        values = tuple(map(int, rest))
        assert len(values) == 14
        pair = tuple(values[j:j + 2] for j in range(0, 10, 2))
        anchor = values[-4:]
        assert all(0 <= v < 11 for v in anchor)
        assert next(v for v in anchor if v) == 1
        identifier = (mu, matching, index, key, pair)
        assert anchor not in directions[identifier]
        directions[identifier].add(anchor)
        cases[mu].append((matching, index))
    unused = set(directions)
    for matching in range(3):
        file = Path(f"data/stage10/compressed-{matching}.txt")
        counts = defaultdict(Counter)
        for index, line in enumerate(file.read_text().splitlines()):
            key = line.split()[1]
            rows = tuple(tuple(map(int, key[j:j+10])) for j in range(0, 40, 10))
            for pairs in slope_positions(rows, COLUMNS):
                for coefficient, roots in ((10, (3, 4)), (2, (5, 9))):
                    matrix = [[sum(row[column] for column in pairs[j + 1])
                               for j in range(4)] for row in rows]
                    for i in range(4):
                        matrix[i][i] += coefficient
                        if i // 2 < matching:
                            matrix[i][i ^ 1] += 1
                    rank = rank_by_minors(matrix)
                    counts[coefficient][rank] += 1
                    for mu in roots:
                        identifier = (mu, matching, index, key, pairs)
                        vectors = directions.get(identifier, ())
                        assert len(vectors) == (11**(4 - rank) - 1) // 10
                        for anchor in vectors:
                            assert not any(sum(a*b for a,b in zip(row, anchor)) % 11
                                           for row in matrix)
                        unused.discard(identifier)
        print(f"matching={matching}: " +
              " ".join(f"lambda={n} ranks={dict(sorted(counter.items()))}"
                       for n, counter in sorted(counts.items())))
    assert not unused
    return cases


def verify_center():
    types = defaultdict(set)
    for remaining in product(range(5), repeat=4):
        c = (0, *remaining)
        first = tuple((c[(i + 1) % 5] - c[i]) % 5 for i in range(5))
        if len(set(first)) == 1:
            continue
        second = tuple((c[(i + 2) % 5] - c[i]) % 5 for i in range(5))
        key = tuple(first.count(a) for a in range(5)) + tuple(
            second.count(2*a % 5) for a in range(5)
        )
        types[key].add(min(first[r:] + first[:r] for r in range(5)))
    keys = sorted(types)
    assert len(keys) == 71
    # Pack the ten counts into base-32 digits. Four words cannot put
    # more than twenty in any digit, so their integer sum has no carries.
    packed = [sum(k[j] << (5*j) for j in range(10)) for k in keys]
    mask = (1 << 25) - 1
    observed = {}
    for n in range(1, 5):
        number = 0
        for indices in combinations_with_replacement(range(len(keys)), n):
            value = sum(packed[j] for j in indices)
            low = value & mask
            if low != value >> 25:
                continue
            if any((low >> b & 31) not in (0, 5, 10) for b in range(0, 25, 5)):
                continue
            number += 1
            assert n == 4
            profile = tuple(keys[j] for j in indices)
            assert all(len(types[k]) == 1 for k in profile)
            observed[profile] = tuple(min(types[k]) for k in profile)
        print(f"nonaffine={n}: all central histogram multisets={number}")
    rows = (json.loads(line) for line in (INPUT / "center.jsonl").read_text().splitlines())
    expected = {tuple(tuple(h) for h in row["pairs"]):
                tuple(tuple(word) for word in row["derivatives_up_to_rotation"])
                for row in rows if "pairs" in row}
    assert observed == expected


def verify_runs(cases, final):
    if final:
        for mu in (3, 5):
            direct = INPUT / f"rows-{mu}.txt"
            independent = INPUT / f"replay-{mu}.txt"
            assert direct.read_bytes() == independent.read_bytes()
    for mu, tests in sorted(cases.items()):
        for implementation in ("rows", "replay"):
            receipt = INPUT / f"{implementation}-{mu}.txt"
            if not receipt.exists():
                continue
            completed = {}
            positive = Counter()
            for row in receipt.read_text().splitlines():
                if row.startswith("witness "):
                    a, b, c, d, e, code = map(int, row.split()[1:])
                    assert a == mu and e in (2, 3) and 0 <= code < 100000
                    assert (b, c) == tests[d]
                    positive[d,e] += 1
                    continue
                a, b, c, d, e, n0, *counts = map(int, row.split())
                assert a == mu and (b,c) == tests[d] and e in (2,3) and n0 == 100000
                assert len(counts) == 4 and [n0, *counts] == sorted([n0, *counts], reverse=True)
                assert (d,e) not in completed
                completed[d,e] = counts
            if final:
                assert len(completed) == 2 * len(tests)
                assert all(completed[k][-1] == positive[k] for k in completed)
            totals = tuple(sum(counts[j] for counts in completed.values()) for j in range(4))
            print(f"{implementation} mu={mu} complete={len(completed)}/{2*len(tests)} "
                  f"successive_passes={totals}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--final", action="store_true", help="require every existing shard complete")
    args = parser.parse_args()
    verify_center()
    verify_runs(verify_moments(), args.final)
