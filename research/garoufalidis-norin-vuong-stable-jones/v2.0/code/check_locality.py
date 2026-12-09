"""Exact degree-five census and independent root-free Nahm sum replay."""

import json
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

from graphs import FORMULAS, PATTERNS, blocks, edge_key, faces_of, induced_counts, pattern_index
from nahm import binomial_factor, euler, face_edges, multiply, poly_shift_add, reciprocal, tail


def connected(vertices, edges):
    seen = {next(iter(vertices))}
    while True:
        following = seen | {v for u, v in edges if u in seen and v in vertices}
        following |= {u for u, v in edges if v in seen and u in vertices}
        if following == seen:
            return seen == vertices
        seen = following


def irreducible(n, edges):
    vertices = set(range(n))
    return (connected(vertices, edges)
            and all(connected(vertices - {v}, edges) for v in vertices)
            and all(connected(vertices - {u, v}, edges) for u, v in edges))


def rotations(n, edges):
    adjacent = [sorted(v if u == i else u for u, v in edges if i in (u, v))
                for i in range(n)]
    for orders in product(*(permutations(a[1:]) for a in adjacent)):
        cyclic_orders = [(a[0], *order) for a, order in zip(adjacent, orders)]
        rotation = {(u, incoming): (u, order[i - 1])
                    for u, order in enumerate(cyclic_orders)
                    for i, incoming in enumerate(order)}
        remaining = set(rotation)
        faces = []
        while remaining:
            start = dart = min(remaining)
            face = []
            while dart in remaining:
                remaining.remove(dart)
                u, v = dart
                face.append(u)
                dart = rotation[v, u]
            assert dart == start
            faces.append(tuple(face))
        if n - len(edges) + len(faces) == 2:
            yield cyclic_orders, faces


def classify(index):
    rows = []
    for n in range(3, 7):
        universe = tuple(combinations(range(n), 2))
        classes = {}
        for size in range(n, 3 * n - 5):
            for edges in combinations(universe, size):
                if irreducible(n, edges):
                    classes.setdefault(edge_key(range(n), edges), edges)
        source = []
        excluded = []
        for key, edges in classes.items():
            if key in index:
                source.append(index[key])
            else:
                assert next(rotations(n, edges), None) is None, (n, edges)
                excluded.append(edges)
        assert set(source) == {s for s in PATTERNS if s.startswith(f"{n}.")}
        rows.append({"vertices": n, "planar_irreducible": sorted(source),
                     "nonplanar_representatives": excluded})
    return rows


def vectors(length, budget):
    if length == 0:
        yield ()
    else:
        for head in range(budget + 1):
            for suffix in vectors(length - 1, budget - head):
                yield (head, *suffix)


def heights(parent, costs, budget):
    """Nested nonempty layer subsets with total cost at most budget."""
    yield (), 0
    layer = parent
    while layer:
        cost = costs[layer]
        if cost <= budget:
            for suffix, spent in heights(layer, costs, budget - cost):
                yield (layer, *suffix), cost + spent
        layer = (layer - 1) & parent


def root_free(faces, cutoff, retained=None):
    """Normalized tail with the selected edges retained in a connected map."""
    n = 1 + max(max(face) for face in faces)
    incidence = defaultdict(list)
    for i, face in enumerate(faces):
        for edge in face_edges(face):
            incidence[tuple(sorted(edge))].append(i)
    assert all(len(sides) == 2 for sides in incidence.values())
    vertices = [set(face) for face in faces]
    full = (1 << len(faces)) - 1
    selected_edges = set(incidence) if retained is None else retained
    costs = [0] * full
    for mask in range(1, full):
        inside = [i for i in range(len(faces)) if mask & (1 << i)]
        outside = [i for i in range(len(faces)) if not mask & (1 << i)]
        covered = set().union(*(vertices[i] for i in inside))
        boundary = covered & set().union(*(vertices[i] for i in outside))
        edges = sum(any(mask & (1 << f) for f in sides) for sides in incidence.values())
        costs[mask] = len(boundary) - (len(covered) - edges + len(inside)) + 2 * (mask & 1)
        assert costs[mask] >= 1
    positive = {mask: costs[mask] for mask in range(2, full + 1, 2)}
    negative = {mask: costs[full ^ mask] for mask in positive}
    result = [0] * (cutoff + 1)
    count = 0
    for upper, plus in heights(full ^ 1, positive, cutoff):
        available = (full ^ 1) & ~(upper[0] if upper else 0)
        for lower, minus in heights(available, negative, cutoff - plus):
            a = [sum(bool(layer & (1 << i)) for layer in upper)
                 - sum(bool(layer & (1 << i)) for layer in lower) for i in range(len(faces))]
            if any(a[f] != a[g] for (u, v), (f, g) in incidence.items()
                   if (u, v) not in selected_edges):
                continue
            minimum = [min(a[i] for i, vs in enumerate(vertices) if v in vs) for v in range(n)]
            base_b = sum((len(face) - 2) * x for face, x in zip(faces, a))
            for surplus in vectors(n, cutoff - plus - minus):
                b = [s - m for s, m in zip(surplus, minimum)]
                linear = base_b + 2 * sum(b)
                corners = Counter()
                quadratic = 0
                for u, v in selected_edges:
                    for i in incidence[u, v]:
                        x, y = a[i] + b[u], a[i] + b[v]
                        corners.update((x, y))
                        quadratic += x * y
                doubled = linear + quadratic
                assert doubled >= 0 and not doubled % 2, (faces, selected_edges, a, b)
                if doubled > 2 * cutoff:
                    continue
                count += 1
                assert all(not c % 2 for c in corners.values())
                denom = tuple(sorted(x for x, c in corners.items() for _ in range(c // 2)))
                poly_shift_add(result, reciprocal(cutoff - doubled // 2, denom), doubled // 2,
                               (-1) ** (linear % 2))
    for degree in range(1, cutoff + 1):
        result = binomial_factor(result, degree, len(selected_edges))
    result = binomial_factor(result, 1, n - len(selected_edges))
    return result, count


def check_formula(index):
    for label, (points, edges) in PATTERNS.items():
        n = len(points)
        faces = faces_of(dict(enumerate(points)), edges)
        original, _ = tail(faces, 5)
        expected = binomial_factor(original, 1, n - len(edges) - 1)
        computed, states = root_free(faces, 5)
        assert computed == expected, (label, computed, expected)
        counts = induced_counts(n, edges, index)
        values = euler(computed)[3:5]
        formulas = [sum(counts[key] * coeff for key, coeff in FORMULAS[k].items())
                    for k in (4, 5)]
        assert values == formulas, (label, values, formulas)
        yield {"graph": label, "faces_outer_first": faces, "cutoff": 5,
               "rooted_tail": original, "root_free_normalized_tail": computed,
               "root_free_states": states, "C4_C5": values, "formula_C4_C5": formulas}


def check_bridge():
    # Two triangles, one inside the other, joined by a bridge on a bounded face.
    faces = [(0, 2, 1), (0, 1, 2, 0, 3, 5, 4, 3), (3, 4, 5)]
    edges = {tuple(sorted(e)) for f in faces for e in face_edges(f)}
    deleted = edges - {(0, 3)}
    first, count1 = root_free(faces, 5, edges)
    second, count2 = root_free(faces, 5, deleted)
    triangle, _ = root_free([(0, 2, 1), (0, 1, 2)], 5)
    expected = [sum(triangle[j] * triangle[i - j] for j in range(i + 1)) for i in range(6)]
    assert list(first) == list(second) == expected, (first, second, expected)
    return {"bridge_on_bounded_face": (0, 3), "faces_outer_first": faces,
            "all_edges": first, "bridge_deleted": second, "product": expected,
            "state_counts": [count1, count2]}


def check_edge_subsets():
    points, edges = PATTERNS["4.2"]
    edges = [tuple(sorted(e)) for e in edges]
    faces = faces_of(dict(enumerate(points)), edges)
    n = len(points)
    cutoff = 5
    values = []
    for mask in range(1 << len(edges)):
        selected = {e for i, e in enumerate(edges) if mask & (1 << i)}
        normalized = [1] + [0] * cutoff
        for vertices, block_edges in blocks(list(range(n)), list(selected)):
            if len(vertices) < 3:
                continue
            names = {v: i for i, v in enumerate(vertices)}
            subpoints = {names[v]: points[v] for v in vertices}
            subedges = [(names[u], names[v]) for u, v in block_edges]
            series, _ = tail(faces_of(subpoints, subedges), cutoff)
            series = binomial_factor(series, 1, len(vertices) - len(block_edges) - 1)
            normalized = multiply(normalized, series, cutoff)
        value, _ = root_free(faces, cutoff, selected)
        assert tuple(normalized) == value, (selected, value, normalized)
        values.append(value)

    residues = values.copy()
    for i in range(len(edges)):
        for mask in range(1 << len(edges)):
            if mask & (1 << i):
                residues[mask] = tuple(a - b for a, b in zip(residues[mask], residues[mask ^ (1 << i)]))
    for mask, residue in enumerate(residues):
        parts = [{v} for v in range(n)]
        for i, (u, v) in enumerate(edges):
            if mask & (1 << i):
                first = next(p for p in parts if u in p)
                second = next(p for p in parts if v in p)
                if first != second:
                    first.update(second)
                    parts.remove(second)
        assert not any(residue[:n - len(parts)]), (mask, residue, parts)
    return {"complete_graph_order_four": faces, "edge_mask_order": edges,
            "rooted_and_root_free_normalized_tails": values, "edge_residuals": residues}


def main():
    index = pattern_index()
    for row in classify(index):
        print(json.dumps(row, sort_keys=True), flush=True)
    for row in check_formula(index):
        print(json.dumps(row, sort_keys=True), flush=True)
    print(json.dumps(check_bridge(), sort_keys=True), flush=True)
    print(json.dumps(check_edge_subsets(), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
