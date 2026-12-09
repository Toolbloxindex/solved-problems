#!/usr/bin/env python3
"""Check saved experiment coverage and numerical cross-checks, then summarize."""

import collections
import csv
import math
import statistics
from pathlib import Path


with Path('data/samples.csv').open() as stream:
    rows = list(csv.DictReader(stream))
groups = collections.defaultdict(list)
for row in rows:
    groups[row['ensemble'], int(row['n'])].append(row)
assert set(groups) == {(e, n) for e in ('O', 'U') for n in (4, 6, 12, 24, 40, 60)}


def values(items, key):
    return [float(item[key]) for item in items if item[key]]


for key, count, tolerance in (('eq30_error', 40192, 1e-12), ('residual', 448, 1e-10),
                              ('svd_error', 256, 1e-10), ('lanczos_error', 272, 1e-9)):
    results = values(rows, key)
    assert len(results) == count, (key, len(results), count)
    assert all(0 <= value <= tolerance for value in results), (key, max(results))
    print(f'{key}: {len(results)} checks, maximum {max(results):.5g}')

for (ensemble, n), items in groups.items():
    expected_count = 10000 if n <= 6 else 24
    assert [int(item['index']) for item in items] == list(range(expected_count))
    mal = values(items, 'mal')
    times = values(items, 'solver_s')
    iterations = values(items, 'iterations')
    standard_error = statistics.stdev(mal) / math.sqrt(len(mal))
    print(f'{ensemble}({n}): N={len(mal)} mean={statistics.mean(mal):.8f} '
          f'SE={standard_error:.8f} median-solver-s={statistics.median(times):.7f} '
          f'mean-solver-s={statistics.mean(times):.7f} '
          f'median-iters={statistics.median(iterations):.0f}')
    full = values(items, 'full_orthogonal_mal')
    if full:
        assert len(full) == len(mal)
        assert all(m <= s + 1e-10 for m, s in zip(full, mal))
        count = sum(m < s - 1e-10 for m, s in zip(full, mal))
        print(f'  full complex Hermitian mean={statistics.mean(full):.8f}, '
              f'lower in {count} samples')

with Path('data/free_model.csv').open() as stream:
    ritz = list(csv.DictReader(stream))
assert [int(item['radius']) for item in ritz] == list(range(1, len(ritz) + 1))
assert all(int(item['dimension']) == 2 * (3 ** int(item['radius']) - 1) for item in ritz)
assert abs(float(ritz[0]['sqrt_ritz']) - 0.5) <= 1e-12
assert max(values(ritz, 'residual')) <= 1e-10
edges = values(ritz, 'sqrt_ritz')
assert all(next_edge <= edge + 1e-12 for edge, next_edge in zip(edges, edges[1:]))
print(f'free compression through radius {len(ritz)}, final square-root Ritz value {edges[-1]:.9f}')
