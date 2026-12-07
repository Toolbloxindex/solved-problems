"""Replay the three-color face argument and check exact Gallai boundary tables."""

import json
from collections import Counter
from itertools import permutations
from random import Random

from boundary import bad_residual, gallai_blocks, peel_order
from coloring import adjacency, color, direct_color, edge, face_edges
from coloring import plane_embedding, valid_coloring
from core_control import matching, mirzakhani, stack


EMPTY = frozenset()
PATCHES = (
    (("012", "203", "204", "234"), (-1, 1, -1, 0), ((3, 4, 6), (4, 5))),
    (("012", "013", "023", "123"), (-1, 1, 1, 1), ((3, 4), (3, 5), (3, 6))),
)


def cycle_edges(cycle):
    return [(v, cycle[(i + 1) % len(cycle)]) for i, v in enumerate(cycle)]


def compatible(a, b, palette):
    return a != b and (a not in palette or b not in palette)


def solve_disk(faces, boundary, edge_palettes, lists, counts):
    """The simple-disk part of Lemma 3, with the fixed edge last."""
    graph = adjacency(lists, face_edges(faces))
    x, y = boundary[0], boundary[-1]
    assert len(lists[x]) == len(lists[y]) == 1
    assert compatible(min(lists[x]), min(lists[y]), edge_palettes.get(edge(x, y), EMPTY))
    for a, b in cycle_edges(boundary):
        if a not in (x, y):
            assert len(lists[a]) >= 7
            assert len(lists[a] & edge_palettes.get(edge(a, b), EMPTY)) <= 2
    assert all(len(lists[v]) >= 9 for v in graph.keys() - set(boundary))

    if len(graph) == 3:
        counts["triangle"] += 1
        face, palette = next(iter(faces.items()))
        v = boundary[1]
        a, b = min(lists[x]), min(lists[y])
        for c in sorted(lists[v]):
            if (compatible(a, c, edge_palettes.get(edge(x, v), EMPTY))
                    and compatible(c, b, edge_palettes.get(edge(v, y), EMPTY))
                    and not {a, b, c} <= palette):
                return {x: a, v: c, y: b}
        raise AssertionError((face, boundary, lists))

    outer_edges = {edge(*pair) for pair in cycle_edges(boundary)}
    chords = sorted(
        edge(a, b) for a in boundary for b in graph[a] & set(boundary)
        if a < b and edge(a, b) not in outer_edges
    )
    if chords:
        counts["chord"] += 1
        chord = chords[0]
        i, j = sorted(boundary.index(v) for v in chord)
        start, stop = boundary[i], boundary[j]
        first_boundary = boundary[:i + 1] + boundary[j:]
        second_boundary = boundary[i:j + 1]
        assert first_boundary[0] == x and first_boundary[-1] == y
        assert second_boundary[0] == start and second_boundary[-1] == stop
        dart_face = {dart: face for face in faces for dart in cycle_edges(face)}
        second_faces = {dart_face[start, stop]}
        todo = list(second_faces)
        while todo:
            for a, b in cycle_edges(todo.pop()):
                across = dart_face.get((b, a))
                if edge(a, b) != chord and across is not None and across not in second_faces:
                    second_faces.add(across)
                    todo.append(across)
        first = {f: p for f, p in faces.items() if f not in second_faces}
        second = {f: p for f, p in faces.items() if f in second_faces}
        first_vertices = set().union(*map(set, first))
        second_vertices = set().union(*map(set, second))
        assert first_vertices & second_vertices == set(chord)
        witness = solve_disk(first, first_boundary, edge_palettes,
                             {v: lists[v] for v in first_vertices}, counts)
        second_lists = {v: lists[v] for v in second_vertices}
        second_lists[start] = {witness[start]}
        second_lists[stop] = {witness[stop]}
        witness.update(solve_disk(second, second_boundary, edge_palettes, second_lists, counts))
        return witness

    counts["peel"] += 1
    v, w = boundary[1:3]
    successor_palette = edge_palettes.get(edge(v, w), EMPTY)
    available = {c for c in lists[v] if compatible(min(lists[x]), c, edge_palettes.get(edge(x, v), EMPTY))}
    outside = min(available - successor_palette)
    reserved = {outside, min(available - {outside})}
    fan = {}
    remaining_faces = {}
    for face, palette in faces.items():
        if v in face:
            i = face.index(v)
            fan[face[(i + 1) % 3]] = face[(i + 2) % 3], palette
        else:
            remaining_faces[face] = palette
    path = [x]
    new_edge_palettes = edge_palettes.copy()
    while path[-1] != w:
        a = path[-1]
        b, palette = fan[a]
        new_edge_palettes[edge(a, b)] = palette if palette & reserved else EMPTY
        path.append(b)
    assert len(path) >= 3 and len(fan) == len(path) - 1
    remaining_lists = {a: cs for a, cs in lists.items() if a != v}
    for a in path[1:-1]:
        remaining_lists[a] = lists[a] - reserved
    new_boundary = tuple(path[:-1]) + boundary[2:]
    witness = solve_disk(remaining_faces, new_boundary, new_edge_palettes, remaining_lists, counts)
    witness[v] = min(c for c in reserved if compatible(c, witness[w], successor_palette))
    return witness


def insert(faces, rim, names, steps):
    """Apply labeled stellar insertions to one oriented face."""
    vertices = {i: v for i, v in enumerate(rim)}
    for i, step in enumerate(steps, 3):
        triangle = {vertices[int(j)] for j in step}
        face = next(f for f in faces if set(f) == triangle)
        new = names[i - 3]
        stack(faces, face, new)
        vertices[i] = new
    return vertices


def planted_lists(graph, low, blocks, boundary_colors):
    palettes = {block: {20 + 4*i + j for j in range(len(block) - 1)}
                for i, block in enumerate(blocks)}
    return {v: {boundary_colors[w] for w in graph[v] if w in boundary_colors}
            | set().union(*(cs for block, cs in palettes.items() if v in block))
            for v in low}


def verify_patches():
    details = []
    for steps, weights, expected_blocks in PATCHES:
        faces = {(0, 1, 2)}
        insert(faces, (0, 1, 2), (3, 4, 5, 6), steps)
        graph = adjacency(range(7), face_edges(faces))
        plane_embedding(graph, sorted(faces) + [(2, 1, 0)])
        low = {v: graph[v] - {0, 1, 2} for v in range(3, 7)}
        blocks = gallai_blocks(low, face_edges(faces))
        assert blocks == list(expected_blocks)
        a = dict(zip(low, weights))
        assert all(sum(a[v] for v in block) == 0 for block in blocks)
        b = {w: sum(a[v] for v in graph[w] & low.keys()) for w in range(3)}
        assert all(b.values())
        order = peel_order(blocks, low)
        rng = Random(26062 + len(blocks))
        bad_rows = []
        for profile in range(9):
            original = planted_lists(graph, low, blocks, dict(enumerate((0, 1, 2))))
            if profile:
                original = {v: set(rng.sample(range(8), len(graph[v]))) for v in low}
            assert all(len(original[v]) == len(graph[v]) for v in low)
            left = Counter()
            for v in low:
                for c in original[v]:
                    left[c] += a[v]
            bad = []
            for chosen in permutations(range(8), 3):
                residual = {v: original[v] - {chosen[w] for w in graph[v] if w < 3}
                            for v in low}
                is_bad = not direct_color(low, residual)
                assert is_bad == (color(low, residual) is None)
                assert is_bad == bad_residual({v: sum(1 << c for c in cs)
                                               for v, cs in residual.items()}, order)
                if is_bad:
                    right = {chosen[w]: b[w] for w in range(3)}
                    assert right == {c: n for c, n in left.items() if n}
                    bad.append(chosen)
            if profile == 0:
                assert (0, 1, 2) in bad
            bad_rows.append(bad)
        details.append({"blocks": blocks, "weights": a, "boundary_weights": b,
                        "proper_rows": 9 * 8 * 7 * 6, "bad_rows_by_profile": bad_rows})
    return details


def local_rule_checks():
    # Check every palette triple on eight colors for three prescribed pairs.
    from itertools import combinations, product
    palettes = [set(c) for size in range(4) for c in combinations(range(8), size)]
    count = 0
    for incoming, outgoing, triangle in product(palettes, repeat=3):
        if len(outgoing & set(range(7))) > 2:
            continue
        for a, b in ((0, 1), (0, 7), (7, 0)):
            assert any(compatible(a, v, incoming) and compatible(v, b, outgoing)
                       and not {a, v, b} <= triangle for v in range(7))
            count += 1
    incoming, outgoing, triangle = (set("aefg"), set("bhij"), set("abcd"))
    assert not any(compatible("a", v, incoming) and compatible(v, "b", outgoing)
                   and not {"a", v, "b"} <= triangle for v in "abcdefghi")
    return count


def dense_control():
    base, core_faces, nodes, apex_cases = mirzakhani()
    core = adjacency(base, face_edges(core_faces))
    full_faces = core_faces.copy()
    low_degree = {v for v in core if len(core[v]) == 4}
    chosen = matching({v: [f for f in sorted(core_faces) if v in f] for v in low_degree})
    low_lists, face_palettes, components = {}, {}, []
    for i, (v, face) in enumerate(sorted(chosen.items())):
        previous = next(w for w in face if w != v)
        pad = []
        for j in range(4):
            new = f"pad-{i}-{j}"
            choices = stack(full_faces, face, new)
            face = next(f for f in choices if v in f and previous in f)
            previous = new
            pad.append(new)
        components.append((set(pad), None))
    unmatched = sorted(core_faces - set(chosen.values()))
    for i, (face, patch) in enumerate(zip(unmatched[:2], PATCHES)):
        steps, weights, expected_blocks = patch
        new = tuple(f"patch-{i}-{v}" for v in range(3, 7))
        names = insert(full_faces, face, new, steps)
        blocks = tuple(tuple(names[v] for v in block) for block in expected_blocks)
        components.append((set(new), blocks))
        face_palettes[face] = frozenset((0, 1, 2))
    for i, face in enumerate(unmatched[2:]):
        z = f"singleton-{i}"
        stack(full_faces, face, z)
        cs = frozenset((i % 8, (i + 1) % 8, (i + 3) % 8))
        low_lists[z] = set(cs)
        face_palettes[face] = cs
        components.append(({z}, None))

    graph = adjacency(set(core) | {v for q, _ in components for v in q}, face_edges(full_faces))
    plane_embedding(graph, sorted(full_faces))
    assert {v for v in graph if len(graph[v]) >= 10} == set(core)
    assert min(len(graph[v]) for v in core) >= 11
    for q, blocks in components:
        internal = {v: graph[v] & q for v in q}
        assert not any(w not in core and w not in q for v in q for w in graph[v])
        if blocks:
            rim = next(f for f in face_palettes if set(f) == set().union(*(graph[v] & core.keys() for v in q)))
            low_lists.update(planted_lists(graph, q, blocks, dict(zip(rim, (0, 1, 2)))))
        elif len(q) == 4:
            assert sorted(map(len, internal.values())) == [2, 2, 3, 3]
            low_lists.update({v: set(range(40, 40 + len(graph[v]))) for v in q})
    rng = Random(6910)
    counts = Counter()
    witnesses = []
    for trial in range(24):
        core_lists = {v: set(map(int, base[v])) | set(range(6, 11)) for v in core}
        if trial:
            core_lists = {v: set(rng.sample(range(12), 9)) for v in core}
        assert all(len(cs) == 9 for cs in core_lists.values())
        outer = sorted(core_faces)[trial % len(core_faces)]
        boundary = outer
        x, y = boundary[0], boundary[-1]
        fixed_x = min(core_lists[x] - face_palettes.get(outer, EMPTY))
        fixed_y = min(core_lists[y] - {fixed_x})
        work_lists = core_lists | {x: {fixed_x}, y: {fixed_y}}
        marked = {f: face_palettes.get(f, EMPTY) for f in core_faces if f != outer}
        partial = solve_disk(marked, boundary, {}, work_lists, counts)
        assert valid_coloring(core, core_lists, partial)
        assert all(not {partial[v] for v in f} <= cs for f, cs in face_palettes.items())
        witness = partial.copy()
        for q, _ in components:
            internal = {v: graph[v] & q for v in q}
            residual = {v: low_lists[v] - {partial[w] for w in graph[v] if w in core} for v in q}
            extending = color(internal, residual)
            assert extending is not None
            witness.update(extending)
        lists = core_lists | low_lists
        assert all(len(lists[v]) == min(9, len(graph[v])) for v in graph)
        assert valid_coloring(graph, lists, witness)
        if trial == 0:
            witnesses.append({"lists": {v: sorted(cs) for v, cs in lists.items()},
                              "coloring": witness})
    assert sum(counts.values()) and all(counts[case] for case in ("triangle", "chord", "peel"))
    return {"core_vertices": len(core), "singleton_components": len(unmatched) - 2,
            "vertices": len(graph), "edges": sum(map(len, graph.values())) // 2,
            "faces": sorted(full_faces), "core_bad_four_list_apex_cases": apex_cases,
            "core_bad_four_list_search_nodes": nodes, "assignments": 24,
            "simple_disk_branches": dict(counts), "first_certificate": witnesses[0]}


if __name__ == "__main__":
    print(json.dumps({"local_cases": local_rule_checks(), "patches": verify_patches(),
                      "control": dense_control()}, indent=2, sort_keys=True))
