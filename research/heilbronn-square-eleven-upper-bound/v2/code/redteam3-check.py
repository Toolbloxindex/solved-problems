#!/usr/bin/env python3
"""Independent Stage 3 partition, replay-row and exact witness checks."""

import argparse
from collections import Counter
from fractions import Fraction
from gzip import open as gzip_open
from itertools import combinations, product
import json
from math import ceil, floor, prod
from pathlib import Path
import subprocess
from zipfile import ZipFile

CAMPAIGN = Path(__file__).resolve().parents[1]
Q = 65536
AXES = {4: "bf", 5: "bdef", 6: "abcdef"}
COUNTS = {4: 240, 5: 838, 6: 2607}
GOLDBERG = [(6, 0), (12, 0), (0, 4), (18, 4), (6, 8), (12, 8),
            (0, 12), (18, 12), (9, 14), (3, 18), (15, 18)]


def partition():
    """Recover each terminal as the intersection of its ancestors' halfspaces."""
    portable = {}
    with gzip_open(CAMPAIGN / "data/stage3/support-splits.tsv.gz", "rt") as source:
        for line in source:
            family, path, axis, middle = line.split()
            key = int(family), path
            assert key not in portable
            portable[key] = (axis, int(middle))

    leaves = {}
    for family, axes in AXES.items():
        name = f"Heilbronn10_Certificates_M{family}_v1.1.zip"
        with ZipFile(CAMPAIGN / ".work" / name) as archive:
            member, = [name for name in archive.namelist()
                       if "/results/" in name and name.endswith("/cover_state.json")]
            state = json.loads(archive.read(member))
        assert state["denominator"] == Q
        assert state["root"] == {axis: [0, Q] for axis in axes}
        records = {row["path"]: (row["var"], row["mid"]) for row in state["splits"]}
        assert len(records) == len(state["splits"])
        assert records == {path: split for (n, path), split in portable.items() if n == family}
        children = {path + turn for path in records for turn in "LR"}
        assert "root" in records and set(records) - {"root"} <= children
        volumes = []
        for path in children - records.keys():
            box = {axis: (0, Q) for axis in axes}
            for i, turn in enumerate(path[4:], start=4):
                axis, middle = records[path[:i]]
                lo, hi = box[axis]
                assert lo < middle < hi
                box[axis] = (lo, middle) if turn == "L" else (middle, hi)
            volumes.append(prod(hi - lo for lo, hi in box.values()))
            leaves[family, path] = tuple(x for axis in axes for x in box[axis])
        assert len(volumes) == COUNTS[family] and sum(volumes) == Q**len(axes)
    print("Partition: all 3,685 leaf boxes validated against both split encodings.", flush=True)
    return leaves


def native_rows(directory):
    rows = {}
    for source in sorted(directory.glob("F*.*.txt")):
        family = int(source.name.split(".")[0][1:])
        for line in source.read_text().splitlines():
            path, closed, *fields = line.split()
            key = family, path
            assert key not in rows and closed in ("0", "1")
            values = tuple(map(int, fields))
            assert len(values) >= 8 and min(values[:8]) >= 0
            assert (values[7] == 0) == (closed == "1") == (len(values) == 8)
            rows[key] = (int(closed), *values)
    return rows


def submitted_rows(filename):
    with gzip_open(CAMPAIGN / "data/stage3" / filename, "rt") as source:
        rows = {}
        for line in source:
            family, path, *values = line.split()
            key = int(family[1:]), path
            assert key not in rows
            rows[key] = tuple(map(int, values))
    return rows


def compare_replay(full_dir, retry_dir):
    leaves = partition()
    full, retry = native_rows(full_dir), native_rows(retry_dir)
    assert full.keys() == leaves.keys()
    assert retry.keys() == {key for key, row in full.items() if not row[0]}
    assert len(retry) == 2 and all(row[0] for row in retry.values())
    assert full == submitted_rows("full-1over24-leaves.tsv.gz")
    assert retry == submitted_rows("retry-1over24-leaves.tsv.gz")
    print("Replay: every full and retry status, counter and residual row agrees.")


def area(points):
    return abs(sum(x * Y - y * X
                   for (x, y), (X, Y) in zip(points, points[1:] + points[:1]))) / 2


def candidate_labels(point):
    indices = [
        [j for j in range(32) if Fraction(j, 32) <= coordinate <= Fraction(j + 1, 32)]
        for coordinate in point
    ]
    return [32 * j + k for j, k in product(*indices)]


def normalized(points):
    left = sorted(p for p in points if p[0] == 0)
    bottom = sorted(p for p in points if p[1] == 0)
    right = [p for p in points if p[0] == 1 and left[0][1] <= p[1] <= left[1][1]]
    top = [p for p in points if p[1] == 1 and bottom[0][0] <= p[0] <= bottom[1][0]]
    assert len(left) == len(bottom) == 2
    return [left + bottom + [r, t] for r, t in product(right, top)]


def fixtures():
    seen_points = set()
    for transpose, x_flip, y_flip in product((False, True), repeat=3):
        points = [(Fraction(18 - x if x_flip else x, 18),
                   Fraction(18 - y if y_flip else y, 18)) for x, y in GOLDBERG]
        if transpose:
            points = [(y, x) for x, y in points]
        identity = frozenset(points)
        if identity in seen_points:
            continue
        seen_points.add(identity)
        areas = Counter(area(triple) for triple in combinations(points, 3))
        assert min(areas) == Fraction(1, 27) and areas[min(areas)] == 28
        for direction in (0, -1, 1):
            # Move only interior coordinates to adjacent dyadic grid points,
            # preserving contacts. Positive margin below Goldberg is exact.
            round_grid = floor if direction < 0 else ceil
            witness = [tuple(Fraction(round_grid(x * Q), Q) for x in p)
                       for p in points] if direction else points
            minimum = min(area(triple) for triple in combinations(witness, 3))
            assert minimum > Fraction(73, 2000)
            for support in normalized(witness):
                coordinates = [support[j][axis] for j, axis in enumerate((1, 1, 0, 0, 1, 0))]
                for pad in (0, 7):
                    limits = [(max(0, floor(x * Q) - pad), min(Q, ceil(x * Q) + pad))
                              for x in coordinates]
                    free = sorted(set(witness) - set(support))
                    for labels in product(*map(candidate_labels, free)):
                        assert len(set(labels)) == len(labels)
                        ordered = sorted(zip(labels, free))
                        yield limits, support, ordered


def contains_all(row, points):
    for x, y in points:
        a, b, c, d = (next(row) for _ in range(4))
        assert a <= x * Q <= b and c <= y * Q <= d


def strip_possible(family, values):
    """Necessary strip inequalities using ordinary rational rectangle dimensions."""
    bounds = dict(zip(AXES[family], (values[j:j+2] for j in range(0, len(values), 2))))
    for lower, upper in {4: (), 5: ("eb", "fd"), 6: ("ae", "eb", "cf", "fd")}[family]:
        low_left, high_left = bounds[lower]
        low_right, high_right = bounds[upper]
        bounds[lower] = low_left, min(high_left, high_right)
        bounds[upper] = max(low_left, low_right), high_right
    low = lambda name: bounds[name][0]
    high = lambda name: bounds[name][1]
    length = Fraction(high("b") - (low("a") if family == 6 else 0), Q)
    base = Fraction(1) if family == 4 else Fraction(high("d") - (low("c") if family == 6 else 0), Q)
    rho = Fraction(1, 12)
    if min(length, base) <= rho:
        return False
    width, height = 1 - rho / length, 1 - rho / base
    eight = Fraction(181, 2500)
    both = Fraction(7, 80) if family == 6 else eight
    if min(eight * width, eight * height, both * width * height) <= rho / 2:
        return False
    y = floor((1 - height) * Q)
    x = floor((1 - width) * Q)
    # Apply the required coordinates to the other support points, then
    # ensure the resulting rectangles remain nonempty.
    for name in {4: "b", 5: "be", 6: "abe"}[family]:
        bounds[name] = max(low(name), y), high(name)
    for name in {4: "f", 5: "df", 6: "cdf"}[family]:
        bounds[name] = max(low(name), x), high(name)
    return all(a <= b for a, b in bounds.values())


def check_strips(probe, leaves):
    cases = [(family, values) for (family, _), values in leaves.items()]
    # Stress both sides of the single-strip threshold and all three order patterns.
    rho = Fraction(1, 12)
    switch = floor(Q * rho / (1 - rho / (2 * Fraction(181, 2500))))
    for family, axes in AXES.items():
        for b, d in product((switch-1, switch, switch+1, 2*switch, Q), repeat=2):
            point = dict(a=0, b=b, c=0, d=d, e=b, f=d)
            cases.append((family, tuple(point[axis] for axis in axes for _ in range(2))))
    text = "".join(" ".join(map(str, (family, *values))) + "\n" for family, values in cases)
    run = subprocess.run([probe, "strips"], text=True, input=text,
                         capture_output=True, check=True, timeout=30)
    for (family, values), row in zip(cases, run.stdout.splitlines(), strict=True):
        assert int(row.split()[0]) == strip_possible(family, values), (family, values)
    print(f"Strip oracle: {len(cases)} exact decision checks in all three families.")


def check_witnesses(probe):
    cases = list(fixtures())
    text = "".join(" ".join(map(str, (6, 73, 1000, *(z for b in bounds for z in b),
                                    *(label for label, _ in ordered)))) + "\n"
                   for bounds, _, ordered in cases)
    run = subprocess.run([probe], text=True, input=text, capture_output=True, check=True, timeout=100)
    rows = run.stdout.splitlines()
    assert len(rows) == len(cases)
    unknowns = Counter()
    for (_, support, ordered), line in zip(cases, rows, strict=True):
        row = iter(map(int, line.split()))
        assert next(row) == 0
        free = [p for _, p in ordered]
        contains_all(row, support + free)
        for _ in range(20):  # ten pair edges and ten triple masks
            assert next(row) == 1
        for size in range(1, 6):
            assert next(row) == 1
            contains_all(row, support + free[:size])
        assert next(row) == 0 and next(row) == 1  # unresolved at local refinement
        assert next(row) == 0
        unknowns[next(row)] += 1
        assert next(row, None) is None
    print(f"Witness oracle: {len(cases)} exact support/cell assignments retained through all "
          f"prefixes, complete assignment and outer search; unresolved counts {dict(unknowns)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--probe", type=Path)
    mode.add_argument("--replay", nargs=2, type=Path)
    args = parser.parse_args()
    if args.probe:
        check_strips(args.probe, partition())
        check_witnesses(args.probe)
    else:
        compare_replay(*args.replay)


if __name__ == "__main__":
    main()
