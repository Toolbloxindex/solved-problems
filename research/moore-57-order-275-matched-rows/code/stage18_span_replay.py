#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent F5 audit using actual-column spans and tracked preimages."""
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DIM = 10
ZERO = (0,) * DIM


def span(columns):
    seen = {ZERO: ZERO}
    for i, col in enumerate(columns):
        if col in seen:
            continue
        for point, preimage in list(seen.items()):
            for k in range(1, 5):
                q = tuple((x + k * y) % 5 for x, y in zip(point, col))
                u = preimage[:i] + (k,) + preimage[i+1:]
                assert q not in seen
                seen[q] = u
    return seen


def main():
    lines_seen = 0
    for m in range(3):
        path = ROOT / f'data/stage13/all-{m}.txt'
        for n, line in enumerate(path.read_text().splitlines(), 1):
            size, mixed, *c = line.split()
            assert size == str(m) and len(mixed) == 40 and len(c) == DIM**2
            b = [tuple((int(c[DIM * i + j]) - 2 * (i == j)) % 5
                       for j in range(DIM)) for i in range(DIM)]
            points = span(list(zip(*b)))
            lines_seen += 1
            rank = {125: 3, 625: 4, 3125: 5}[len(points)]
            if rank == 5:
                continue
            v = [tuple(map(int, mixed[DIM*i:DIM*(i+1)])) for i in range(4)]
            cap = all(x <= 2 for x in map(int, mixed[:20*m]))
            counts = [0] * DIM
            for q, u in points.items():
                w = DIM - q.count(0)
                if not w or sum(x*x for x in q) % 5:
                    continue
                if any(sum(x*y for x,y in zip(row,q)) % 5 for row in v):
                    continue
                if rank == 4 and sum(x*y for x,y in zip(q,u)) % 5:
                    continue
                counts[w-1] += 1
            print(m, n, rank, int(cap), *counts)
    assert lines_seen == 134


if __name__ == '__main__':
    main()
