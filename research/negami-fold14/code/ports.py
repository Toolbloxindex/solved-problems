#!/usr/bin/env python3
"""Count label- and face-compatible incidence patterns for small cores."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import itertools
import json
from math import factorial, prod
import time


def cycles(permutation):
    unseen = set(range(len(permutation)))
    result = []
    while unseen:
        cycle = []
        dart = min(unseen)
        while dart in unseen:
            unseen.remove(dart)
            cycle.append(dart)
            dart = permutation[dart]
        result.append(cycle)
    return result


def expansions(core):
    """Yield the H boundary lists with each legal coloring of Q.

    Q retains the negative triangles as single vertices and inserts one
    double edge for each bead. Each H vertex is an integer; its label is
    0 (apex) or -1, -2, -3 (a port of a negative triangle).
    """
    pairs, rotation, weights, exterior = zip(*core)
    vertices = cycles(rotation)
    origins = {dart: v for v, darts in enumerate(vertices) for dart in darts}
    sides = {origins[0]: 0}
    frontier = [origins[0]]
    for v in frontier:
        for dart in vertices[v]:
            neighbor = origins[pairs[dart]]
            if neighbor not in sides:
                sides[neighbor] = 1 - sides[v]
                frontier.append(neighbor)
            assert sides[neighbor] != sides[v]
    apex = {v for v, side in sides.items() if side == 0}

    color_masks = [0] * len(vertices)
    colors = {}
    incident_edges = [(i, j) for i, j in enumerate(pairs) if origins[i] in apex]
    first = set(vertices[origins[0]])
    incident_edges.sort(key=lambda edge: edge[0] not in first)
    first_colors = dict(zip(vertices[origins[0]], (1, 2, 3)))

    def core_colorings(index):
        if index == len(incident_edges):
            yield dict(colors)
            return
        i, j = incident_edges[index]
        u, v = origins[i], origins[j]
        occupied = color_masks[u] | color_masks[v]
        for c in (first_colors[i],) if i in first else (1, 2, 3):
            bit = 1 << c
            if occupied & bit:
                continue
            colors[i] = c
            color_masks[u] ^= bit
            color_masks[v] ^= bit
            yield from core_colorings(index + 1)
            color_masks[u] ^= bit
            color_masks[v] ^= bit

    def add_edge(edges, label):
        dart = 2 * len(edges)
        edges.append(label)
        return dart

    for coloring in core_colorings(0):
        for flips in itertools.product((False, True),
                                       repeat=sum(weights[i] for i, _ in incident_edges)):
            flip = iter(flips)
            edges = []
            replacements = {}
            new_apices = []
            new_triangles = []
            for i, j in incident_edges:
                c = coloring[i]
                previous = add_edge(edges, c)
                replacements[i] = previous
                for _ in range(weights[i]):
                    other = [k for k in (1, 2, 3) if k != c]
                    if next(flip):
                        other.reverse()
                    p, q = (add_edge(edges, k) for k in other)
                    following = add_edge(edges, c)
                    new_triangles.append([previous ^ 1, p, q])
                    new_apices.append([following, q ^ 1, p ^ 1])
                    previous = following
                replacements[j] = previous ^ 1
            q_vertices = [[replacements[d] for d in v] for v in vertices]
            q_apices = [q_vertices[i] for i in sorted(apex)] + new_apices
            q_triangles = [q_vertices[i] for i in range(len(vertices))
                           if i not in apex] + new_triangles
            q_rotation = [None] * (2 * len(edges))
            h_origin = [None] * len(q_rotation)
            h_labels = []
            for darts in q_apices:
                for index, dart in enumerate(darts):
                    q_rotation[dart] = darts[(index + 1) % 3]
                    h_origin[dart] = len(h_labels)
                h_labels.append(0)
            for darts in q_triangles:
                assert len({edges[d // 2] for d in darts}) == 3
                for index, dart in enumerate(darts):
                    q_rotation[dart] = darts[(index + 1) % 3]
                    h_origin[dart] = len(h_labels)
                    h_labels.append(-edges[dart // 2])

            q_outer = replacements[exterior.index(1)]
            boundaries = []
            for face in cycles([q_rotation[d ^ 1] for d in range(len(q_rotation))]):
                boundary = []
                for d in face:
                    boundary.append(h_origin[d])
                    if h_labels[h_origin[d]] == 0:
                        boundary.append(h_origin[d ^ 1])
                assert len(boundary) == len(set(boundary))
                if q_outer in face:
                    boundaries.insert(0, tuple(boundary))
                elif len(boundary) > 3:
                    boundaries.append(tuple(boundary))
            yield tuple(h_labels), tuple(boundaries)


@lru_cache(maxsize=16384)
def assignments(ports, required):
    """Count assignments of distinct boundary vertices to face indices."""
    if not ports:
        return int(not any(required))
    if sum(required) > len(ports):
        return 0
    count = 0
    for face in ports[0]:
        if face == 0:
            count += assignments(ports[1:], required)
        elif required[face - 1]:
            left = list(required)
            left[face - 1] -= 1
            count += assignments(ports[1:], tuple(left))
    return count


def feasible_vectors(row, total_limit, counts):
    h = row["a"] + sum(record[2] for record in row["map"]) // 2
    upper = total_limit - h
    assert row["min_positive_triangles"] <= upper
    for labels, bounds in expansions(row["map"]):
        assert len(labels) == 4 * h
        assert len(bounds[0]) == row["outer_length"]
        assert sorted(map(len, bounds[1:])) == row["inner_lengths"]
        counts["colored_expansions"] += 1
        incident = defaultdict(list)
        for v, label in enumerate(labels):
            faces = tuple(i for i, boundary in enumerate(bounds) if v in boundary)
            assert faces
            incident[label].append(faces)
        options = [range((2 * (len(boundary) // 3) - 1) // 3 + 1)
                   for boundary in bounds[1:]]
        for required in itertools.product(*options):
            total = sum(required)
            if not row["min_positive_triangles"] <= total <= upper:
                continue
            counts["triangle_count_vectors"] += 1
            counts_by_label = {label: assignments(tuple(sorted(ports)), required)
                               for label, ports in incident.items()}
            if not all(counts_by_label.values()):
                continue
            counts["vectors_with_ports"] += 1
            yield labels, bounds, required, counts_by_label


def count_port_patterns(row, total_limit):
    counts = Counter()
    face_occupancy = Counter()
    for _, _, required, counts_by_label in feasible_vectors(row, total_limit, counts):
        face_occupancy[",".join(map(str, sorted(required)))] += 1
        # 0 has three required positive neighbor labels; each negative
        # label has two. Match each group in each face to its t numbered
        # triangles. Numbering costs t! nine times; this is an overcount.
        counts["labeled_incidence_patterns"] += (
            counts_by_label[0] ** 3 *
            prod(counts_by_label[-i] ** 2 for i in (1, 2, 3)) *
            prod(factorial(t) ** 9 for t in required))
    return counts, face_occupancy


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cores")
    parser.add_argument("--total-limit", type=int, default=10)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    start = time.process_time()
    with open(args.cores, encoding="utf-8") as file:
        folds = json.load(file)["folds"]
    if not folds or folds[-1]["h"] < 3 * args.total_limit // 4:
        parser.error("core enumeration stops below the possible h for this score limit")
    results = []
    for fold in folds:
        for index, row in enumerate(fold["survivors"]):
            if max(row["inner_lengths"]) < 12:
                continue
            if fold["h"] + row["min_positive_triangles"] > args.total_limit:
                continue
            counts, face_occupancy = count_port_patterns(row, args.total_limit)
            results.append({"h": fold["h"], "index": index, "counts": dict(counts),
                            "face_occupancy": dict(face_occupancy)})
    with open(args.output, "w", encoding="utf-8") as file:
        json.dump({"total_limit": args.total_limit, "cases": results}, file,
                  indent=2, sort_keys=True)
        file.write("\n")
    for h in sorted({row["h"] for row in results}):
        rows = [r for r in results if r["h"] == h]
        print(h, len(rows), sum((Counter(r["counts"]) for r in rows), Counter()))
    print(f"Port enumeration used {time.process_time() - start:.6f} CPU seconds.")


if __name__ == "__main__":
    main()
