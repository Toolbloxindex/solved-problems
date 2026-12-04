"""Expand bead chains as explicit cubic graphs and trace their full embeddings."""

from collections import Counter
from itertools import permutations, product


def normalize(labels, faces):
    def origin(face):
        start = face.index(min(face))
        return tuple(face[start:]) + tuple(face[:start])
    return tuple(labels), origin(faces[0]), tuple(sorted(origin(f) for f in faces[1:]))


def base_vertices(core):
    reverse, rotate, _, _ = zip(*core)
    vertex_of = {}
    rings = {}
    for first in range(len(core)):
        if first not in vertex_of:
            ring = (first, rotate[first], rotate[rotate[first]])
            assert rotate[ring[-1]] == first
            rings[first] = ring
            vertex_of.update(dict.fromkeys(ring, first))
    colorside = {0: 0}
    wave = [0]
    while wave:
        vertex = wave.pop()
        for dart in rings[vertex]:
            adjacent = vertex_of[reverse[dart]]
            if adjacent not in colorside:
                colorside[adjacent] = 1 - colorside[vertex]
                wave.append(adjacent)
            assert colorside[adjacent] != colorside[vertex]
    apices = sorted(v for v in rings if colorside[v] == 0)
    triangles = sorted(v for v in rings if colorside[v] == 1)
    return vertex_of, rings, apices, triangles


def expanded_core(core, base, colors, flips):
    reverse, _, weights, exterior = zip(*core)
    vertex_of, base_rings, apices, triangles = base
    # An edge is named by its original apex-side dart, step, and whether it
    # is a bridge along the chain (-1) or one of the two links of a bead.
    edges = sorted(colors, key=lambda d: (vertex_of[d] != 0, d))
    rings = {}
    replacements = {}
    edge_colors = {}
    apex_order = [('base', v) for v in apices]
    triangle_order = [('base', v) for v in triangles]
    for dart in edges:
        color = colors[dart]
        count = weights[dart]
        bridges = [(dart, i, -1) for i in range(count + 1)]
        replacements[dart] = bridges[0]
        replacements[reverse[dart]] = bridges[-1]
        edge_colors.update(dict.fromkeys(bridges, color))
        for i in range(count):
            a = ('apex', dart, i)
            t = ('triangle', dart, i)
            apex_order.append(a)
            triangle_order.append(t)
            left, right = (dart, i, 0), (dart, i, 1)
            rings[a] = (bridges[i + 1], right, left)
            rings[t] = (bridges[i], left, right)
            remaining = sorted({1, 2, 3} - {color}, reverse=next(flips))
            edge_colors[left], edge_colors[right] = remaining
    for v, ring in base_rings.items():
        rings['base', v] = tuple(replacements[d] for d in ring)

    labels = []
    apex_ends = {}
    triangle_ends = {}
    rotation = {}
    for a in apex_order:
        index = len(labels)
        labels.append(0)
        for edge in rings[a]:
            apex_ends[edge] = index
    for t in triangle_order:
        ring = rings[t]
        triple = list(range(len(labels), len(labels) + 3))
        for i, edge in enumerate(ring):
            v = triple[i]
            triangle_ends[edge] = v
            labels.append(-edge_colors[edge])
            rotation[v] = (apex_ends[edge], triple[(i + 1) % 3], triple[(i - 1) % 3])
    for a in apex_order:
        ring = rings[a]
        rotation[apex_ends[ring[0]]] = tuple(triangle_ends[e] for e in ring)
    assert len(labels) == len(rotation)
    for v, ring in rotation.items():
        assert len(set(ring)) == 3
        assert {labels[w] for w in ring} == {0, -1, -2, -3} - {labels[v]}
        assert all(v in rotation[w] for w in ring)

    start_dart = exterior.index(1)
    start_edge = replacements[start_dart]
    outer = (apex_ends[start_edge], triangle_ends[start_edge])
    if vertex_of[start_dart] in triangles:
        outer = outer[::-1]
    unused = {(v, w) for v, ring in rotation.items() for w in ring}
    boundaries = []
    total_faces = 0
    while unused:
        start = min(unused)
        dart = start
        face = []
        outer_face = False
        while dart in unused:
            unused.remove(dart)
            outer_face |= dart == outer
            v, w = dart
            face.append(v)
            adjacent = rotation[w]
            dart = (w, adjacent[(adjacent.index(v) + 1) % 3])
        assert dart == start and len(set(face)) == len(face)
        total_faces += 1
        if outer_face:
            boundaries.insert(0, face)
        elif len(face) > 3:
            boundaries.append(face)
    assert total_faces == len(labels) // 2 + 2
    return normalize(labels, boundaries)


def verify_expansions(core, fold, records):
    """Check every labeled boundary structure, allowing cyclic start changes."""
    reverse, _, weights, _ = zip(*core)
    base = base_vertices(core)
    vertex_of, rings, apices, triangles = base
    triples = tuple(permutations((1, 2, 3)))
    bead_count = sum(weights) // 2
    assert len(apices) == len(triangles) == fold - bead_count
    independent = Counter()
    for choice in product(reversed(triples), repeat=len(apices) - 1):
        colors = {d: color for vertex, triple in zip(apices, ((1, 2, 3), *choice))
                  for d, color in zip(rings[vertex], triple)}
        if any(len({colors[reverse[d]] for d in rings[v]}) != 3 for v in triangles):
            continue
        for bits in product((True, False), repeat=bead_count):
            expanded = expanded_core(core, base, colors, iter(bits))
            independent[expanded] += 1
    primary = Counter(normalize(record['labels'], record['boundaries']) for record in records)
    assert independent == primary
    return sum(independent.values())
