#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Test the rank-three cubic coset for the rotating order-275 quotient."""
from collections import Counter
from pathlib import Path
import sys

from stage17_image import dot, preimage, reduction
from stage17_quartic import matrices
from stage19_sectors import derivative_cover, maxdiagonal, shifted, span, square_root_in_kernel


def cases():
    for edges, line, b, v in matrices():
        if any(max(row) > 2 for row in v[:2*edges]):
            continue
        pivots = reduction(b)
        if len(pivots) != 3:
            continue
        outside = sum(preimage(row, pivots) is None for row in v)
        assert (len(reduction(b + v)), outside) in ((3, 0), (4, 4))
        assert all(dot(row, col) == 0 for row in v for col in b + v)
        for order in (2, 3):
            indices = (1, order, 4, 5 - order)
            weighted = tuple(sum(i * row[j] for i, row in zip(indices, v)) % 5
                             for j in range(10))
            yield edges, line, order, b, v, pivots, indices, weighted


def scan():
    print('edges matrix row1_label delta cubics quadratics moment_pairs')
    for edges, line, order, b, v, pivots, indices, weighted in cases():
        image = span(pivots)
        counts = Counter()
        profile_125 = maxdiagonal(edges, line) <= 8
        for direction in image:
            a = shifted(weighted, direction, 1)
            assert all(dot(row, a) == 0 for row in b + v)
            cubics = sum(x != 0 for x in a)
            for d in range(5):
                if d == 0 and not profile_125:
                    continue
                offset = shifted((0,) * 10, a, 2 * d)
                if d:
                    offset = shifted(offset, v[indices.index(d)], 2 * d * d)
                for m in image:
                    m = shifted(m, offset, 1)
                    if any(x == 0 and y not in (0, 1, 4) for x, y in zip(a, m)):
                        continue
                    quadratics = sum(x == 0 and y != 0 for x, y in zip(a, m))
                    if cubics + quadratics < 5 or not derivative_cover(a, m):
                        continue
                    if cubics == 0 and not square_root_in_kernel(m, b):
                        continue
                    counts[d, cubics, quadratics] += 1
        for key, count in sorted(counts.items()):
            print(edges, line, order, *key, count)
        print(edges, line, order, 'total', sum(counts.values()))


def prior_placements(path):
    inputs = {(line, order): (b, v, pivots, weighted)
              for edges, line, order, b, v, pivots, _, weighted in cases() if edges == 2}
    totals = Counter()
    projected = set()
    for raw in path.read_text().splitlines():
        line, order, *charts = map(int, raw.split())
        if (line, order) not in inputs:
            continue
        _, v, pivots, weighted = inputs[line, order]
        a = tuple(charts[2::3])
        assert len(a) == 10 and dot(a, a) == 0 and all(dot(row, a) == 0 for row in v)
        assert preimage(shifted(a, weighted, -1), pivots) is None
        totals[line, order, sum(x != 0 for x in a)] += 1
        projected.add((line, order, a))
    print('matrix row1_label cubics placements_rejected distinct_cubic_vectors')
    for key, count in sorted(totals.items()):
        n = sum((line, order, sum(x != 0 for x in a)) == key for line, order, a in projected)
        print(*key, count, n)
    print('total', sum(totals.values()), len(projected))


if __name__ == '__main__':
    if len(sys.argv) == 2:
        prior_placements(Path(sys.argv[1]))
    else:
        assert len(sys.argv) == 1
        scan()
