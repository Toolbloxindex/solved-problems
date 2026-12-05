#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Test quartic coefficient vectors in the compressed orbit equations."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data/stage17'
MATRICES = ROOT / 'data/stage13'


def patterns():
    lines = (DATA / 'charts.txt').read_text().splitlines()
    result = Counter()
    for line in lines[1:]:
        affine, *words = line.split()
        assert affine == '11111'
        q = tuple(sorted(-sum(map(int, word)) % 5 for word in words) + [0] * 5)
        if any(q):
            result[tuple(sorted(q))] += 1
    return result


def matrices():
    for matching in range(3):
        data = (MATRICES / f'all-{matching}.txt').read_text().splitlines()
        for index, line in enumerate(data, 1):
            m, key, *flat = line.split()
            assert int(m) == matching and len(key) == 40 and len(flat) == 100
            v = tuple(tuple(map(int, key[i:i+10])) for i in range(0, 40, 10))
            c = tuple(tuple(map(int, flat[i:i+10])) for i in range(0, 100, 10))
            b = tuple(tuple((c[i][j] - 2 * (i == j)) % 5 for j in range(10))
                      for i in range(10))
            yield matching, index, b, v


def rank(rows):
    echelon = {}
    for row in rows:
        rem = list(row)
        for i in range(len(rem)):
            x = rem[i]
            if not x:
                continue
            if i not in echelon:
                echelon[i] = tuple(xi * pow(x, -1, 5) % 5 for xi in rem)
                break
            rem = [(a - x * b) % 5 for a, b in zip(rem, echelon[i])]
    return len(echelon)


def signature_groups(rows, sign):
    groups = defaultdict(list)
    for values in product(range(5), repeat=5):
        sig = tuple(sign * sum(x * y for x, y in zip(row, values)) % 5 for row in rows)
        groups[sig].append(values)
    return groups


def accepted(b, v, allowed):
    rows = b + v
    left = signature_groups([row[:5] for row in rows], 1)
    right = signature_groups([row[5:] for row in rows], -1)
    for sig in left.keys() & right.keys():
        for l, r in product(left[sig], right[sig]):
            q = l + r
            if tuple(sorted(q)) in allowed:
                yield q


if __name__ == '__main__':
    allowed = patterns()
    total_by = defaultdict(Counter)
    supported = {m: set() for m in range(3)}
    with (DATA / 'quartic-vectors.jsonl').open('w') as ledger:
        for m, index, b, v in matrices():
            if rank(b) > 4:
                continue
            hit = sorted(accepted(b, v, allowed))
            ledger.write(json.dumps([m, index, hit], separators=(',', ':')) + '\n')
            local = Counter(sum(x != 0 for x in q) for q in hit)
            for s in (2, 4, 5):
                total_by[m][s] += local[s]
                if local[s]:
                    supported[m].add((index, s))
    for m in range(3):
        print(m, *(total_by[m][s] for s in (2, 4, 5)),
              *(sum(s == t for _, s in supported[m]) for t in (2, 4, 5)))
