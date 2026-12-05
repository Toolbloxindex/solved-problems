#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Audit the image and induced inverse-norm cuts on the quartic ledger."""
from collections import Counter
from itertools import product
import json

from stage17_quartic import DATA, MATRICES, matrices, rank


def reduction(b):
    pivots = []
    for j, row in enumerate(b):
        lift = tuple(int(i == j) for i in range(10))
        for k, basis_row, preimage in pivots:
            x = row[k]
            row = tuple((a - x * c) % 5 for a, c in zip(row, basis_row))
            lift = tuple((a - x * c) % 5 for a, c in zip(lift, preimage))
        i = next((i for i, x in enumerate(row) if x), None)
        if i is not None:
            inv = pow(row[i], -1, 5)
            pivots.append((i, tuple(inv * x % 5 for x in row),
                           tuple(inv * x % 5 for x in lift)))
    return pivots


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 5


def preimage(q, pivots):
    rem = q
    lift = [0] * 10
    for k, row, pre in pivots:
        x = rem[k]
        rem = tuple((a - x * c) % 5 for a, c in zip(rem, row))
        lift = [(a + x * c) % 5 for a, c in zip(lift, pre)]
    return None if any(rem) else lift


def boundary_vectors():
    for j in range(10):
        for k in range(j + 1, 10):
            for x in range(1, 5):
                for y in range(1, 5):
                    if (x*x + y*y) % 5 == 0:
                        yield tuple(x if i == j else y if i == k else 0 for i in range(10))


def main():
    inputs = {(m, n): (b, v) for m, n, b, v in matrices()}
    audits = {(m, a['line']): a for m in range(3)
              for line in (MATRICES / f'audit-{m}.jsonl').read_text().splitlines()
              for a in (json.loads(line),)}
    assert len(inputs) == len(audits) == 134
    ranks = {k: rank(b) for k, (b, v) in inputs.items()}
    assert ranks == {k: a['rank'] for k, a in audits.items()}
    eligible = {k for k, r in ranks.items() if r <= 4}
    assert len(eligible) == 91 and {ranks[k] for k in eligible} == {3, 4}
    counts = Counter()
    unrestricted = Counter()
    seen = set()
    boundary = tuple(boundary_vectors())
    assert len(boundary) == 360
    for line in (DATA / 'quartic-vectors.jsonl').read_text().splitlines():
        m, n, vectors = json.loads(line)
        key = (m, n)
        assert key in eligible and key not in seen
        seen.add(key)
        b, v = inputs[key]
        r = ranks[key]
        pivots = reduction(b)
        assert len(pivots) == r
        for q in boundary:
            assert preimage(q, pivots) is None
        for coeffs in product(range(5), repeat=r):
            if not any(coeffs):
                continue
            q = tuple(sum(c * row[j] for c, (_, row, _) in zip(coeffs, pivots)) % 5
                      for j in range(10))
            if dot(q, q) or any(dot(row, q) for row in b+v):
                continue
            x = preimage(q, pivots)
            assert x is not None
            if r == 3 or dot(q, x) == 0:
                unrestricted[m, r, sum(x != 0 for x in q)] += 1
        for q in map(tuple, vectors):
            s = sum(x != 0 for x in q)
            assert all(dot(row, q) == 0 for row in b+v) and dot(q, q) == 0
            counts[m, r, s, 'kernel'] += 1
            x = preimage(q, pivots)
            if x is None:
                continue
            assert tuple(dot(row, x) for row in b) == q
            counts[m, r, s, 'image'] += 1
            if r == 3 or dot(q, x) == 0:
                counts[m, r, s, 'norm'] += 1
    assert seen == eligible
    print('rank-eligible matrices', len(eligible), 'isotropic support-two vectors per matrix', len(boundary))
    print('matching rank support kernel image inverse_cut')
    for m in range(3):
        for r in (3, 4):
            for s in (2, 4, 5):
                print(m, r, s, *(counts[m, r, s, k] for k in ('kernel', 'image', 'norm')))
    print('totals', *(sum(n for (*_, kind), n in counts.items() if kind == k)
                      for k in ('kernel', 'image', 'norm')))
    for m in range(3):
        for r in (3, 4):
            print('unrestricted', m, r, *(unrestricted[m, r, s] for s in range(1, 11)))


if __name__ == '__main__':
    main()
