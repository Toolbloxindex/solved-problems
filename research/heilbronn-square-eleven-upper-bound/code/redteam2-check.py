#!/usr/bin/env python3
"""Independent exact oracles for the Stage 2 split data, strip and box cuts."""

import argparse
from collections import Counter
from fractions import Fraction as R
from gzip import open as gzip_open
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
from random import Random
import subprocess
from zipfile import ZipFile

Q = 2**16
TARGET = R(221, 2500)
ORDERS = {4: "bf", 5: "bdef", 6: "abcdef"}
GOLDBERG = [(6, 0), (12, 0), (0, 4), (18, 4), (6, 8), (12, 8),
            (0, 12), (18, 12), (9, 14), (3, 18), (15, 18)]


def area2(points):
    """Doubled area via differences of cross products."""
    return abs(sum(x * Y - y * X for (x, y), (X, Y)
                   in zip(points, points[1:] + points[:1])))


def boxmax(box):
    return max(area2(tuple(zip(v[::2], v[1::2]))) for v in product(*box))


def all_roots(archives):
    """Ascend from every terminal to validate the cover, without author code."""
    output = {}
    for family, axes in ORDERS.items():
        filename = archives / f"Heilbronn10_Certificates_M{family}_v1.1.zip"
        with ZipFile(filename) as archive:
            names = [name for name in archive.namelist() if "/results/" in name and name.endswith("/cover_state.json")]
            assert len(names) == 1, names
            state = json.loads(archive.read(names[0]))
        assert state['family'] == f'F{family}' and state['denominator'] == Q
        assert state['root'] == {axis: [0, Q] for axis in axes}
        records = {row['path']: row for row in state['splits']}
        assert len(records) == len(state['splits']) and 'root' in records
        forks = {path + bit for path in records for bit in 'LR'}
        assert records.keys() - {'root'} <= forks
        leaves = forks - records.keys()
        assert len(leaves) == len(records) + 1
        boxes = {}
        for leaf in leaves:
            box = {axis: (0, Q) for axis in axes}
            # Recover a leaf by imposing the halfspaces along its path.
            for index in range(4, len(leaf)):
                row = records[leaf[:index]]
                axis, pos = row['var'], row['mid']
                lo, hi = box[axis]
                assert type(pos) is int and lo < pos < hi
                box[axis] = (lo, pos) if leaf[index] == 'L' else (pos, hi)
            boxes[leaf] = box
        assert sum(prod(hi - lo for lo, hi in box.values()) for box in boxes.values()) == Q**len(axes)
        output[family] = boxes
    return output


def support(family, v):
    others = [(0, Q, 0, Q)] * (11 - family)
    if family == 4:
        return [(0, 0, 0, 0), (Q, Q, 0, 0), (0, 0, *v['b']), (*v['f'], Q, Q)] + others
    if family == 5:
        return [(0, 0, 0, 0), (0, 0, *v['b']), (*v['d'], 0, 0),
                (Q, Q, *v['e']), (*v['f'], Q, Q)] + others
    return [(0, 0, *v['a']), (0, 0, *v['b']), (*v['c'], 0, 0), (*v['d'], 0, 0),
            (Q, Q, *v['e']), (*v['f'], Q, Q)] + others


def rational_strip(family, box):
    """Use rectangle dimensions in ordinary units and exact rational comparisons."""
    spans = [[list(p[:2]), list(p[2:])] for p in box]
    left, bottom = {4: ((0, 2), (0, 1)), 5: ((0, 1), (0, 2)),
                    6: ((0, 1), (2, 3))}[family]
    inequalities = {
        4: (), 5: ((1, 3, 1), (0, 4, 2)),
        6: ((1, 0, 4), (1, 4, 1), (0, 2, 5), (0, 5, 3)),
    }[family]
    for coordinate, smaller, larger in inequalities:
        small, large = spans[smaller][coordinate], spans[larger][coordinate]
        low, high = small[0], large[1]
        large[0] = max(large[0], low)
        small[1] = min(small[1], high)
    dx = R(spans[bottom[1]][0][1] - spans[bottom[0]][0][0], Q)
    dy = R(spans[left[1]][1][1] - spans[left[0]][1][0], Q)
    if min(dx, dy) <= TARGET:
        return None
    strip_x, strip_y = TARGET / dy, TARGET / dx
    eight = R(181, 2500)
    both = R(7, 80) if family == 6 else eight
    if min(eight * (1 - strip_x), eight * (1 - strip_y),
           both * (1 - strip_x) * (1 - strip_y)) <= TARGET / 2:
        return None
    for index, (x, y) in enumerate(spans):
        if index not in left:
            x[0] = max(x[0], (strip_x * Q).__floor__())
        if index not in bottom:
            y[0] = max(y[0], (strip_y * Q).__floor__())
        if x[0] > x[1] or y[0] > y[1]:
            return None
    return [bound for axes in spans for interval in axes for bound in interval]


def run_rows(binary, args, rows):
    data = ''.join(' '.join(map(str, row)) + '\n' for row in rows)
    completed = subprocess.run([binary, *args], input=data, capture_output=True,
                               text=True, check=True, timeout=160)
    parsed = [list(map(int, row.split())) for row in completed.stdout.splitlines()]
    assert len(parsed) == len(rows)
    return parsed


def strips(probe, roots, rng):
    cases = [(family, support(family, vals)) for family, boxes in roots.items()
             for vals in boxes.values()]
    # Put the two cap tests near their rational critical separations, with ties
    # in the support orders and points on both sides of the rounded strip edge.
    eight = R(181, 2500)
    single_break = int(Q * TARGET / (1 - TARGET / (2 * eight)))
    for family in ORDERS:
        for _ in range(1800):
            L = rng.choice([Q, Q // 2, single_break + rng.randint(-7, 7), rng.randint(1, Q)])
            B = rng.choice([Q, Q // 2, single_break + rng.randint(-7, 7), rng.randint(1, Q)])
            a = rng.randint(0, Q - L) if family == 6 else 0
            c = rng.randint(0, Q - B) if family == 6 else 0
            vals = dict(zip('abcdef', map(lambda x: (x, x), (a, a + L, c, c + B, a + L, c + B))))
            box = support(family, vals)
            x = max(0, min(Q, int(TARGET * Q * Q / L) + rng.randint(-2, 2)))
            y = max(0, min(Q, int(TARGET * Q * Q / B) + rng.randint(-2, 2)))
            box[-1] = (0, x, 0, y)
            cases.append((family, box))
    rows = [[family, *(v for point in box for v in point)] for family, box in cases]
    outputs = run_rows(probe, [], rows)
    summary = Counter()
    for (family, box), actual in zip(cases, outputs):
        expected = rational_strip(family, box)
        assert actual == ([0] if expected is None else [1, *expected]), (family, box, actual, expected)
        summary[family, bool(actual[0])] += 1
    print('strip oracle', sorted(summary.items()), flush=True)


def contractions(binary, rng):
    for rho in (TARGET, R(3, 32)):
        scale = rho * Q**2
        cases = []
        for _ in range(2400):
            # Base triangle with a horizontal floor, x or y endpoint perturbations
            # on either side of the threshold, then permute and reflect.
            low = int(Q * rho) + rng.randint(-48, 48)
            points = [(0, 0), (Q, 0), (rng.randrange(Q + 1), low)]
            if rng.randrange(3) == 0:
                points = [(rng.randrange(Q + 1), rng.randrange(Q + 1)) for _ in range(3)]
            rng.shuffle(points)
            coords = [c for x, y in points for c in ((Q - x, y) if rng.randrange(2) else (x, y))]
            cases.append([(max(0, c - rng.randint(0, w)), min(Q, c + rng.randint(0, w)))
                          for c, w in zip(coords, (rng.choice((0, 8, 63, 512, Q)) for _ in coords))])
        for delta in (-1, 0, 1):
            cases.append([(p, p) for p in (0, 0, Q, 0, 0, int(Q * rho) + delta)])
        rows = [[v for ends in case for v in ends] for case in cases]
        results = run_rows(binary, ['inspect', str(rho.numerator), str(rho.denominator)], rows)
        slabs = 0
        for original, (small, keep, *updated) in zip(cases, results):
            assert small == (boxmax(original) <= scale)
            current = original.copy()
            for index, (lo, hi) in enumerate(zip(updated[::2], updated[1::2])):
                a, b = current[index]
                if lo > a:
                    slab = current.copy()
                    slab[index] = (a, min(lo, b))
                    assert boxmax(slab) <= scale
                    slabs += 1
                if hi < b:
                    slab = current.copy()
                    slab[index] = (max(hi, a), b)
                    assert boxmax(slab) <= scale
                    slabs += 1
                current[index] = (lo, hi)
                if lo > hi:
                    assert not keep
                    break
            else:
                if not keep:
                    assert boxmax(current) <= scale
        print(f'determinant oracle rho={rho} boxes={len(cases)} slabs={slabs}', flush=True)


def graphs(probe, rng):
    rows = []
    existence = []
    pool = (0, 1, 62, 63, 64, 65, 127, 128, 191, 255, 511, 512, 768, 1022, 1023)
    for family in ORDERS:
        for _ in range(120):
            nodes = tuple(sorted(rng.sample(pool, rng.randint(8, len(pool)))))
            edge_density = rng.choice((20, 45, 70, 90, 100))
            triple_density = rng.choice((30, 65, 90, 100))
            edges = [e for e in combinations(nodes, 2) if rng.randrange(100) < edge_density]
            triples = [t for t in combinations(nodes, 3) if rng.randrange(100) < triple_density]
            pair_set, triple_set = set(edges), set(triples)
            exists = any(all(e in pair_set for e in combinations(chosen, 2)) and
                         all(t in triple_set for t in combinations(chosen, 3))
                         for chosen in combinations(nodes, 11 - family))
            tail = [len(nodes), len(edges), len(triples), *nodes,
                    *(v for edge in edges for v in edge), *(v for tri in triples for v in tri)]
            rows.extend(([family, 0, *tail], [family, 1, *tail]))
            existence.extend((exists, exists))
    results = run_rows(probe, ['graph'], rows)
    assert [row[0] for row in results] == existence
    print(f'graph oracle: {len(rows)} runs, {sum(existence)} viable, '
          f'{sum(row[1] for row in results)} coloring closures', flush=True)


def source_arithmetic():
    values = Counter(R(area2(tri), 2 * 18**2) for tri in combinations(GOLDBERG, 3))
    assert sum(values.values()) == 165 and min(values) == R(1, 27) and values[min(values)] == 28
    assert (1 + 36 * R(181, 2500))**2 > 13
    z = R(29, 100)
    assert z**3 + 5*z*z - 5*z + 1 < 0
    assert (2*z*z + 14*z - 1) / 38 < R(7, 80)
    assert 221 * R(1, 5000) - R(1, 27) == R(967, 135000)
    p = lambda t: ((3456*t - 1764)*t + 268)*t - 9
    lower, upper = R('0.04653741958254177'), R('0.04653741958254178')
    assert p(lower) < 0 < p(upper) and TARGET / 2 < R(95, 100)*lower
    print(f'Goldberg {sum(values.values())} triples, {values[min(values)]} minima; relative decrease > {float(100*(1-TARGET/(2*lower))):.8f}%', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary')
    parser.add_argument('strip_probe')
    parser.add_argument('archives', type=Path)
    parser.add_argument('replay', type=Path)
    args = parser.parse_args()
    rng = Random(934870)
    source_arithmetic()
    roots = all_roots(args.archives)
    for family, paths in roots.items():
        rows = [row.split() for file in args.replay.glob(f'F{family}.*.txt')
                for row in file.read_text().splitlines()]
        assert len(rows) == len(paths) and {row[0] for row in rows} == paths.keys()
        assert all(len(row) == 10 and row[1] == '1' and row[-1] == '0' for row in rows)
    recorded = {i: {} for i in ORDERS}
    with gzip_open('data/stage2-leaves.tsv.gz', 'rt') as receipt:
        for line in receipt:
            family, path, *fields = line.split()
            recorded[int(family)][path] = fields
    for family, paths in roots.items():
        fresh = {row[0]: row[1:] for file in args.replay.glob(f'F{family}.*.txt')
                 for line in file.read_text().splitlines() if (row := line.split())}
        assert fresh == recorded[family]
    print('split leaves, full volumes and exact receipt matches:',
          {i: len(paths) for i, paths in roots.items()}, flush=True)
    strips(args.strip_probe, roots, rng)
    contractions(args.binary, rng)
    graphs(args.strip_probe, rng)


if __name__ == '__main__':
    main()
