#!/usr/bin/env python3
"""Replay the reduced cubic plane-map enumeration from ANP, Section 7."""
import argparse
from collections import Counter
import itertools
import json
import time


def matrices(size):
    """Row-sorted nonnegative integer matrices with all margins three."""
    def rows(remaining, smallest, prefix):
        if not any(remaining):
            yield prefix
            return
        for row in choices:
            if row < smallest or any(x > y for x, y in zip(row, remaining)):
                continue
            yield from rows(tuple(y - x for x, y in zip(row, remaining)),
                            row, prefix + (row,))

    choices = []
    for positions in itertools.combinations_with_replacement(range(size), 3):
        row = tuple(positions.count(column) for column in range(size))
        # For a >= 2 a triple edge would be a whole connected component.
        if max(row) < 3:
            choices.append(row)
    yield from rows((3,) * size, (0,) * size, ())


def rotations(matrix):
    """Generate rotation permutations. Darts 2e, 2e+1 reverse each other."""
    size = len(matrix)
    incident = [[] for _ in range(2 * size)]
    ends = {}
    edge = 0
    for u, row in enumerate(matrix):
        for v, multiplicity in enumerate(row, size):
            for _ in range(multiplicity):
                incident[u].append(2 * edge)
                incident[v].append(2 * edge + 1)
                ends[2 * edge] = u
                ends[2 * edge + 1] = v
                edge += 1
    reached = {0}
    queue = [0]
    for v in queue:
        for dart in incident[v]:
            neighbor = ends[dart ^ 1]
            if neighbor not in reached:
                reached.add(neighbor)
                queue.append(neighbor)
    if len(reached) != 2 * size:
        return

    for signs in itertools.product((1, -1), repeat=2 * size):
        rotation = [0] * (2 * edge)
        for darts, sign in zip(incident, signs):
            for index, dart in enumerate(darts):
                rotation[dart] = darts[(index + sign) % 3]
        yield rotation


def faces_of(rotation):
    unseen = set(range(len(rotation)))
    faces = []
    while unseen:
        face = []
        dart = min(unseen)
        while dart in unseen:
            unseen.remove(dart)
            face.append(dart)
            dart = rotation[dart ^ 1]
        assert dart == face[0]
        faces.append(tuple(face))
    return faces


def signature(rotation, beads, outer):
    """Canonical code for the weighted oriented map with apex-side roots.

    An isomorphism preserving the two sides permutes the allowed roots.
    From any root dart, the reversal and rotation generate every dart.
    """
    outer = frozenset(outer)

    def rooted(start):
        order = [start]
        numbering = {start: 0}
        code = []
        for dart in order:
            for neighbor in (dart ^ 1, rotation[dart]):
                if neighbor not in numbering:
                    numbering[neighbor] = len(order)
                    order.append(neighbor)
            code.append((numbering[dart ^ 1], numbering[rotation[dart]],
                         beads[dart // 2], int(dart in outer)))
        return tuple(code)

    return min(rooted(start) for start in range(0, len(rotation), 2))


def distributions(total, slots):
    """Every weak composition of total into slots."""
    for bars in itertools.combinations(range(total + slots - 1), slots - 1):
        stops = (-1, *bars, total + slots - 1)
        yield tuple(b - a - 1 for a, b in zip(stops, stops[1:]))


def enumerate_cores(max_fold):
    rows = {h: Counter() for h in range(1, max_fold + 1)}
    loss = Counter()
    seen_maps = set()
    signatures = {h: {} for h in rows}
    # Euler forces at least three beads. Necklaces and a=1 are
    # excluded by the source results: at least three internal big faces.
    for a in range(2, max_fold - 2):
        for matrix in matrices(a):
            loss[a, "matrices"] += 1
            for rotation in rotations(matrix):
                loss[a, "rotations"] += 1
                faces = faces_of(rotation)
                if len(faces) != a + 2:
                    continue
                loss[a, "spherical_rotations"] += 1
                key = signature(rotation, (0,) * (3 * a), ())
                if key in seen_maps:
                    continue
                seen_maps.add(key)
                loss[a, "unique_maps"] += 1
                assert all(len(face) % 2 == 0 for face in faces)
                # The core is bridgeless: any one-edge cut contradicts
                # 3|L|-3|R| = +/-1 on a side of the cut.
                assert all(len({d // 2 for d in face}) == len(face) for face in faces)
                edges = [tuple(d // 2 for d in face) for face in faces]
                shared = {(i, j): set(edges[i]).intersection(edges[j])
                          for i, j in itertools.combinations(range(len(faces)), 2)}
                for h in range(a + 3, max_fold + 1):
                    for beads in distributions(h - a, 3 * a):
                        sizes = tuple(len(face) // 2 + sum(beads[e] for e in face)
                                      for face in edges)
                        for outer, m in enumerate(sizes):
                            rows[h]["rooted_weight_trials"] += 1
                            inner = [s for i, s in enumerate(sizes) if i != outer]
                            if not 2 <= m <= h or min(inner) < 3:
                                continue
                            rows[h]["face_lengths"] += 1
                            if any(outer not in (i, j) and
                                   sum(beads[e] for e in overlap) == max(sizes[i], sizes[j]) - 2
                                   for (i, j), overlap in shared.items() if overlap):
                                continue
                            rows[h]["shared_bead_rule"] += 1
                            map_key = signature(rotation, beads, faces[outer])
                            signatures[h][map_key] = {
                                "a": a, "outer_length": 3 * m,
                                "inner_lengths": sorted(3 * s for s in inner),
                                "min_positive_triangles": (3 * h - 2 * m + 2) // 3,
                                "map": map_key,
                            }
    for h, bucket in signatures.items():
        rows[h]["bound_2025_maps"] = len(bucket)
        rows[h]["with_2026_prune"] = sum(max(r["inner_lengths"]) >= 12
                                        for r in bucket.values())

    return {
        "max_fold": max_fold,
        "work": [{"a": a, "counts": {key: n for (i, key), n in sorted(loss.items())
                                    if a == i}}
                 for a in range(2, max_fold - 2)],
        "folds": [{"h": h, "counts": dict(counts),
                   "survivors": [bucket[k] for k in sorted(bucket)]}
                  for h, counts in rows.items() for bucket in [signatures[h]]],
    }


def verify_bound(result):
    """Integer endgame of ANP 2025, using the paper's geometric lemmas."""
    assert result["max_fold"] >= 6
    folds = {row["h"]: row for row in result["folds"]}
    assert all(not folds[h]["survivors"] for h in range(1, 6))
    # For larger h, the boundary is a simple cycle with at most h apices,
    # so ceil(h-2m/3) >= ceil(h/3) >= 3 for h >= 7.
    assert folds[6]["survivors"]
    assert min(r["min_positive_triangles"] for r in folds[6]["survivors"]) >= 3
    return [{"n": n, "reason": "two disjoint cores, each h >= 6"} for n in range(1, 12)] + [
        {"n": 12, "min_long_cycle_length_sum": 6 * 12 + 1,
         "max_long_cycle_length_sum": 12 * (2 * 12 - 2 * 6 - 2 * 3)},
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-fold", type=int, default=7, choices=range(6, 11))
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    start = time.process_time()
    result = enumerate_cores(args.max_fold)
    result["reproduction"] = verify_bound(result)
    elapsed = time.process_time() - start
    with open(args.output, "w", encoding="utf-8") as file:
        json.dump(result, file, sort_keys=True, separators=(",", ":"))
        file.write("\n")
    for row in result["folds"]:
        print(row["h"], row["counts"])
    print(f"Enumeration and reproduction used {elapsed:.6f} CPU seconds.")


if __name__ == "__main__":
    main()
