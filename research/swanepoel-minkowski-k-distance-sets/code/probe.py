#!/usr/bin/env python3
"""Exact distance-graph maximization on integer boxes with polytopal norms."""

import argparse
import hashlib
import itertools as it
import json
from math import gcd, lcm
from pathlib import Path
import platform
import resource
import time


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def zonotope_rows(generators):
    """For sum_g [-g,g], use its zone-plane normals and integral scaling."""
    supports = {}
    for a, b in it.combinations(generators, 2):
        normal = cross(a, b)
        if any(normal):
            divisor = gcd(*normal)
            if next(c for c in normal if c) < 0:
                divisor = -divisor
            normal = tuple(c // divisor for c in normal)
            supports[normal] = sum(abs(dot(normal, g)) for g in generators)
    scale = lcm(*supports.values())
    return tuple(tuple(c * (scale // h) for c in normal)
                 for normal, h in sorted(supports.items()))


AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
SIGNS = tuple((1, y, z) for y, z in it.product((-1, 1), repeat=2))
NORMS = {
    "linf": AXES,
    "l1": SIGNS,
    "rhombic_dodecahedron": tuple(
        tuple(1 if i == a else s if i == b else 0 for i in range(3))
        for a, b in it.combinations(range(3), 2) for s in (-1, 1)
    ),
    "truncated_octahedron": tuple(tuple(3 * c for c in row) for row in AXES)
    + tuple(tuple(2 * c for c in row) for row in SIGNS),
    "clipped_cube": ((5, 0, 0), (0, 5, 0), (0, 0, 5), (2, 2, 2)),
    "skew_clipped_cube": ((6, 0, 0), (0, 6, 0), (0, 0, 6), (4, 1, 2), (1, -3, 3)),
    "zonotope": zonotope_rows((*AXES, (1, 1, 1), (1, -1, 2))),
}


def digest(value):
    payload = json.dumps(value, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(payload.encode()).hexdigest()


def distance_spectrum(points, rows):
    return sorted({max(abs(dot(row, tuple(x - y for x, y in zip(a, b, strict=True))))
                       for row in rows) for a, b in it.combinations(points, 2)})


def controls():
    records = []
    for dim, k in ((2, 2), (2, 3), (3, 2), (3, 3)):
        rows = [tuple(int(i == j) for j in range(dim)) for i in range(dim)]
        points = list(it.product(range(k + 1), repeat=dim))
        records.append((f"linf_{dim}_{k}", rows, points, list(range(1, k + 1))))
    points = [tuple(s * c for c in axis) for axis in AXES for s in (-1, 1)]
    records.append(("l1_octahedron", NORMS["l1"], points, [2]))
    points = [x for x in it.product(range(-1, 2), repeat=3) if sum(map(abs, x)) in (0, 2)]
    records.append(("l1_cuboctahedron_and_origin", NORMS["l1"], points, [2, 4]))
    results = []
    for name, rows, points, expected in records:
        actual = distance_spectrum(points, rows)
        if actual != expected:
            raise ValueError(f"{name}: expected {expected}, found {actual}")
        results.append(dict(name=name, rows=rows, size=len(points), points=points, distances=actual))
    return results


def shells(side, rows):
    """For each distance, build one neighbor bit mask per box point."""
    points = list(it.product(range(side + 1), repeat=3))
    distances = {
        delta: max(abs(dot(row, delta)) for row in rows)
        for delta in it.product(range(-side, side + 1), repeat=3)
        if delta > (0, 0, 0)
    }
    masks = {dist: [0] * len(points) for dist in sorted(set(distances.values()))}
    bits = [1 << i for i in range(len(points))]
    for i, (x, y, z) in enumerate(points):
        for j in range(i + 1, len(points)):
            a, b, c = points[j]
            neighbors = masks[distances[a - x, b - y, c - z]]
            neighbors[i] |= bits[j]
            neighbors[j] |= bits[i]
    return points, masks


def maximum_clique(adjacency, incumbent, limit):
    """Return any improvement. Greedy independent color classes bound each prefix."""
    best = ()
    calls = 0

    def expand(candidates, path):
        nonlocal best, incumbent, calls
        calls += 1
        if len(path) + candidates.bit_count() <= incumbent:
            return
        order, colors = [], []
        rest = candidates
        color = 0
        while rest:
            color += 1
            available = rest
            while available:
                bit = available & -available
                v = bit.bit_length() - 1
                order.append(v)
                colors.append(color)
                rest ^= bit
                available &= ~(bit | adjacency[v])
        for v, bound in zip(reversed(order), reversed(colors), strict=True):
            if len(path) + bound <= incumbent:
                return
            extended = (*path, v)
            if len(extended) > incumbent:
                incumbent, best = len(extended), extended
                if incumbent >= limit:
                    return
            expand(candidates & adjacency[v], extended)
            if incumbent >= limit:
                return
            candidates ^= 1 << v

    expand((1 << len(adjacency)) - 1, ())
    return best, calls


def run_box(name, side):
    start = time.process_time()
    wall_start = time.monotonic()
    rows = NORMS[name]
    points, masks = shells(side, rows)
    shell_time = time.process_time() - start
    keys = list(masks)
    pairs = list(it.combinations(keys, 2)) if len(keys) > 1 else [(keys[0], keys[0])]
    # Favor small ratios and then shells with many edges. This only changes search order.
    degree_sums = {d: sum(a.bit_count() for a in mask) for d, mask in masks.items()}
    pairs.sort(key=lambda pair: (pair[1] > 2 * pair[0], -sum(degree_sums[d] for d in pair), pair))
    best = {"at_most_two": [points[0]], "greater_than_two": [points[0]]}
    stats = []
    full_graph_hash = hashlib.sha256()
    for a, b in pairs:
        ratio_class = "greater_than_two" if b > 2 * a else "at_most_two"
        incumbent = len(best[ratio_class])
        adj = [x | y for x, y in zip(masks[a], masks[b], strict=True)]
        graph_hash = digest(adj)
        full_graph_hash.update(bytes.fromhex(graph_hash))
        if ratio_class == "greater_than_two":
            # Search only cliques using both distances by first finding improvements
            # among all cliques. Any size > 8 automatically uses both distances.
            # Small best scores are kept as upper bounds for the ratio class.
            limit = len(points) + 1
        else:
            limit = min(27, len(points))
        if incumbent >= limit:
            witness, calls = (), 0
        else:
            witness, calls = maximum_clique(adj, incumbent, limit)
        if witness:
            best[ratio_class] = [points[i] for i in witness]
        stats.append([a, b, len(best[ratio_class]), calls, graph_hash])
    return dict(name=name, side=side, vertices=len(points), rows=rows, distances=keys,
                distance_pairs=stats, graph_sha256=full_graph_hash.hexdigest(),
                cases={label: dict(size=len(w), points=w, distances=distance_spectrum(w, rows))
                       for label, w in best.items()},
                shell_cpu_seconds=round(shell_time, 6),
                cpu_seconds=round(time.process_time() - start, 6),
                wall_seconds=round(time.monotonic() - wall_start, 6),
                peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--norm", choices=NORMS, action="append")
    parser.add_argument("--side", type=int, action="append")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    sides = args.side or [2, 3, 4]
    if any(side < 1 for side in sides):
        parser.error("--side must be positive")
    with args.output.open("w", encoding="utf-8", buffering=1) as ledger:
        def write(record):
            ledger.write(json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n")

        write(dict(format=1, python=platform.python_version(), controls=controls()))
        for side in sides:
            for name in args.norm or NORMS:
                result = run_box(name, side)
                write(result)
                print(f"{name:23} L={side} "
                      f"sizes={[case['size'] for case in result['cases'].values()]} "
                      f"CPU={result['cpu_seconds']:.3f}s", flush=True)


if __name__ == "__main__":
    main()
