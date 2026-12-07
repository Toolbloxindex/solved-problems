"""A 10-list control with a non-4-choosable core and two-protector wheel relations."""

import json
from collections import Counter
from itertools import product

from coloring import adjacency, color, direct_color, edge, face_edges
from coloring import plane_embedding, valid_coloring


def mirzakhani():
    """63-vertex construction in Mirzakhani (1996), final example."""
    # The four five-square patches from top to bottom. Row transcription
    # follows the redrawing in Jovanovic, Figure 2.2.5.
    rows = [
        ("1345 2345", "1345 1234 1245 2345", "1245 2345 1345 1234", "1245 1234", "1235"),
        ("1245 1234", "1245 2345 1235 1234", "1235 1234 1245 2345", "1235 2345", "1345"),
        ("1235 2345", "1235 1345 1234 2345", "1234 2345 1235 1345", "1234 1345", "1245"),
        ("1234 1345", "1234 1245 1235 1345", "1235 1345 1234 1245", "1235 1245", "2345"),
    ]
    lists, faces = {}, []
    for i, patch in enumerate(rows):
        for j, values in enumerate(patch[:4]):
            columns = (1, 2) if j in (0, 3) else range(4)
            for column, palette in zip(columns, values.split()):
                v = f"g{3*i+j}-{column}"
                assert v not in lists or lists[v] == set(palette)
                lists[v] = set(palette)
        for j, (row, column) in enumerate(((0, 1), (1, 0), (1, 1), (1, 2), (2, 1))):
            square = [f"g{3*i+r}-{c}" for r, c in
                      ((row, column), (row, column + 1), (row + 1, column + 1), (row + 1, column))]
            center = f"center{i}-{j}"
            lists[center] = set(patch[4])
            faces.extend((v, w, center) for v, w in zip(square, square[1:] + square[:1]))
    darts = {(v, face[(i+1) % 3]) for face in faces for i, v in enumerate(face)}
    outside = sorted((w, v, "apex") for v, w in darts if (w, v) not in darts)
    faces.extend(outside)
    lists["apex"] = set("1234")
    graph = adjacency(lists, face_edges(faces))
    assert len(lists) == 63 and all(len(values) == 4 for values in lists.values())
    plane_embedding(graph, faces)
    assert len(face_edges(faces)) == 3 * len(lists) - 6
    stats = [0]
    local_checks = []
    for i, apex_color in enumerate("4231"):
        names = {v for v in lists if v.startswith(f"center{i}-") or (
            v.startswith("g") and 3*i <= int(v.split("-")[0][1:]) <= 3*i+3)}
        local_graph = {v: graph[v] & names for v in names}
        residual = {v: lists[v] - {apex_color} if "apex" in graph[v] else lists[v]
                    for v in names}
        assert len(names) == 17 and not direct_color(local_graph, residual)
        assert color(local_graph, residual, stats=stats) is None
        local_checks.append(apex_color)
    return lists, set(faces), stats[0], local_checks


def stack(faces, face, new):
    faces.remove(face)
    a, b, c = face
    replacement = ((a, b, new), (b, c, new), (c, a, new))
    faces.update(replacement)
    return replacement


def add_wheel(faces, owner, tag):
    """Replace a triangle by a triangulated disk, leaving an induced 4-cycle."""
    face = min(face for face in faces if owner in face and not any(v.startswith("wheel-") for v in face))
    i = face.index(owner)
    p, x, y = face[i:] + face[:i]
    t, q, s, z = [f"{kind}-{tag}" for kind in ("t", "q", "s", "wheel")]
    faces.remove(face)
    faces.update(((p, x, t), (x, y, t), (y, q, t), (y, s, q), (y, p, s),
                  (p, t, z), (t, q, z), (q, s, z), (s, p, z)))
    return p, t, q, s, z


def matching(options):
    """Assign one distinct option to each item by augmenting paths."""
    owners = {}

    def visit(item, seen):
        for option in options[item]:
            if option in seen:
                continue
            seen.add(option)
            if option not in owners or visit(owners[option], seen):
                owners[option] = item
                return True
        return False

    for item in sorted(options, key=lambda x: (len(options[x]), x)):
        assert visit(item, set()), item
    return {item: option for option, item in owners.items()}


def weighted_greedy(core, lists, relations):
    """Ordinary edges cost 1, each distinct nonedge relation costs at most 3."""
    weights = {v: {w: 1 for w in core[v]} for v in core}
    relation_index = {v: {} for v in core}
    for (p, q), banned in relations.items():
        assert q not in weights[p]
        weights[p][q] = weights[q][p] = 3
        relation_index[p][q] = banned
        relation_index[q][p] = {(c, a) for a, c in banned}
    assert max(map(len, relation_index.values())) <= 2
    remaining = set(core)
    order = []
    max_cost = 0
    while remaining:
        v = min(remaining, key=lambda x: (sum(cost for w, cost in weights[x].items()
                                             if w in remaining), x))
        cost = sum(cost for w, cost in weights[v].items() if w in remaining)
        assert cost <= 9
        max_cost = max(max_cost, cost)
        order.append(v)
        remaining.remove(v)
    assignment = {}
    for v in reversed(order):
        available = lists[v] - {assignment[w] for w in core[v] if w in assignment}
        for w, banned in relation_index[v].items():
            if w in assignment:
                available -= {a for a, c in banned if c == assignment[w]}
        assignment[v] = min(available)
    return assignment, order, max_cost


def run():
    base, faces, base_nodes, local_checks = mirzakhani()
    original_faces = sorted(faces)
    lists = {v: values.copy() for v, values in base.items()}
    witness = {}
    wheels = {}
    deletions = {}
    for p in sorted(base):
        for i, retained in enumerate(sorted(base[p])[:2]):
            tag = f"{p}-{i}"
            p, t, q, s, z = add_wheel(faces, p, tag)
            added = {f"extra-{tag}-{j}" for j in range(3)}
            palette = added | {retained}
            lists[p].update(added)
            for v in (t, q, s):
                lists[v] = palette | {f"private-{v}-{j}" for j in range(6)}
                witness[v] = f"private-{v}-0"
            lists[z] = palette
            witness[z] = retained
            if i == 0:
                witness[p] = witness[q] = min(added)
            deletions[z] = {p: sorted(added), q: sorted(added)}
            wheels[z] = (p, t, q, s)

    high = set(lists) - wheels.keys()
    graph = adjacency(lists, face_edges(faces))
    candidates = sorted(face for face in faces if set(face) <= high)
    need = {v: 11 - len(graph[v]) for v in high if len(graph[v]) < 11}
    chosen = matching({v: [face for face in candidates if v in face] for v in need})
    pad_boundaries = {}
    for i, (v, face) in enumerate(sorted(chosen.items())):
        boundary = face
        pad = []
        keep = next(w for w in face if w != v)
        for j in range(max(4, need[v])):
            new = f"pad-{i}-{j}"
            replacement = stack(faces, face, new)
            pad.append(new)
            face = next(triangle for triangle in replacement if v in triangle and keep in triangle)
            keep = new
        pad_boundaries[tuple(pad)] = boundary
    graph = adjacency(set(lists) | {v for pad in pad_boundaries for v in pad}, face_edges(faces))
    for pad, boundary in pad_boundaries.items():
        assert {w for v in pad for w in graph[v] if w not in pad} == set(boundary)
        assert all(w in graph[v] for i, v in enumerate(pad[:4])
                   for j, w in enumerate(pad[:4]) if 0 < abs(i - j) <= 2)
        assert pad[3] not in graph[pad[0]]  # The first four vertices induce a diamond.
        for v in pad:
            lists[v] = {f"private-{v}-{j}" for j in range(len(graph[v]))}
            witness[v] = f"private-{v}-0"
    assert high == {v for v, adjacent in graph.items() if len(adjacent) >= 11}
    assert all(len(values) == min(10, len(graph[v])) for v, values in lists.items())
    plane_embedding(graph, sorted(faces))
    assert len(face_edges(faces)) == 3 * len(graph) - 6 and len(graph) > 4
    # A finite simple plane triangulation of order at least 4 is 3-connected.

    charged = Counter(v for costs in deletions.values() for v in costs)
    pad_protectors = matching({
        pad: [(v, slot) for v in sorted(boundary) for slot in range(2 - charged[v])]
        for pad, boundary in pad_boundaries.items()
    })
    for v, _ in pad_protectors.values():
        charged[v] += 1
    assert max(charged.values()) <= 2

    checked = 0
    relations = {}
    for z, (p, t, q, s) in sorted(wheels.items()):
        assert graph[z] == {p, t, q, s} and q not in graph[p] and s not in graph[t]
        banned = set()
        for a, b, c, d in product(*(sorted(lists[v]) for v in (p, t, q, s))):
            if a in (b, d) or c in (b, d):
                continue
            checked += 1
            if not lists[z] - {a, b, c, d}:
                banned.add((a, c))
                assert a in deletions[z][p] or c in deletions[z][q]
        assert banned == {(a, c) for a, c in product(lists[z], repeat=2) if a != c}
        assert (witness[p], witness[q]) not in banned
        relations[z] = sorted(banned)

    restricted = {v: lists[v].copy() for v in high}
    for costs in deletions.values():
        for v, values in costs.items():
            restricted[v].difference_update(values)
    assert all(restricted[v] == base[v] for v in base)
    assert valid_coloring(graph, lists, witness)

    # Delete the padding disks and wheel centers. Add one diagonal per wheel.
    # Check that the diagonal insertion produces a simple plane triangulation.
    low = set(graph) - high
    overlay_faces = {face for face in faces if not (set(face) & low)}
    overlay_faces.update(pad_boundaries.values())
    diagonal_relations = {}
    diagonals = set()
    for z, (p, t, q, s) in wheels.items():
        assert edge(p, q) not in diagonals
        diagonals.add(edge(p, q))
        diagonal_relations[p, q] = set(relations[z])
        overlay_faces.update(((p, t, q), (p, q, s)))
    overlay = adjacency(high, face_edges(overlay_faces))
    plane_embedding(overlay, sorted(overlay_faces))
    core = {v: graph[v] & high for v in sorted(high)}
    expected_overlay = {edge(v, w) for v in core for w in core[v]}
    expected_overlay.update(edge(p, q) for p, q in diagonal_relations)
    assert face_edges(overlay_faces) == expected_overlay
    coloring, order, cost = weighted_greedy(core, lists, diagonal_relations)
    for z, rim in wheels.items():
        coloring[z] = min(lists[z] - {coloring[v] for v in rim})
    for pad in pad_boundaries:
        for v in pad:
            coloring[v] = witness[v]
    assert valid_coloring(graph, lists, coloring)
    return {
        "base": {"lists": {v: sorted(values) for v, values in base.items()}, "faces": original_faces,
                 "search_nodes": base_nodes, "independent_apex_cases": local_checks},
        "graph": {"vertex_count": len(graph), "edge_count": len(face_edges(faces)), "faces": sorted(faces),
                  "high_vertices": sorted(high), "lists": {v: sorted(values) for v, values in lists.items()}},
        "wheels": wheels, "wheel_colorings_checked": checked, "fixed_deletions": deletions,
        "forbidden_relations": relations, "witness": witness, "greedy_coloring": coloring,
        "greedy_removal_order": order, "maximum_removal_cost": cost,
        "overlay_faces": sorted(overlay_faces),
        "padding": [{"vertices": pad, "boundary": boundary, "protector": pad_protectors[pad][0]}
                    for pad, boundary in sorted(pad_boundaries.items())],
    }


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, separators=(",", ":")))
