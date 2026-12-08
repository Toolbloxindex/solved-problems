"""Replay the mixed-palette disk induction with signed edge identifiers."""

import json
from collections import Counter
from itertools import combinations
from random import Random

from coloring import adjacency, color, face_edges, plane_embedding, valid_coloring
from core_control import matching, mirzakhani, stack


EMPTY = frozenset()


def compatible(left, right, palette):
    return left != right and (left not in palette or right not in palette)


def rainbow(colors, palette):
    return len(set(colors)) == len(colors) and set(colors) <= palette


def rotate_last(cycle, last):
    index = cycle.index(last) + 1
    return cycle[index:] + cycle[:index]


def flood(start, incident, blocked):
    seen = {start}
    pending = [start]
    while pending:
        for dart in pending.pop():
            other = incident.get(-dart)
            if abs(dart) not in blocked and other is not None and other not in seen:
                seen.add(other)
                pending.append(other)
    return seen


class DiskReplay:
    def __init__(self, faces):
        self.edges = dict(enumerate(sorted(face_edges(faces)), 1))
        self.ids = {vertices: number for number, vertices in self.edges.items()}
        self.counts = Counter()

    def cycle(self, vertices):
        return tuple(self.ids[tuple(sorted((v, w)))] * (1 if v < w else -1)
                     for v, w in zip(vertices, vertices[1:] + vertices[:1]))

    def endpoints(self, dart):
        vertices = self.edges[abs(dart)]
        return vertices if dart > 0 else vertices[::-1]

    def boundary(self, faces, closing):
        darts = {d for face in faces for d in face}
        boundary = {self.endpoints(d)[0]: d for d in darts if -d not in darts}
        path = []
        ends = self.endpoints(closing)
        vertex = ends[1]
        while vertex in boundary:
            dart = boundary.pop(vertex)
            path.append(dart)
            vertex = self.endpoints(dart)[1]
        assert not boundary and vertex == ends[1] and path[-1] == closing
        return tuple(path)

    def restrict(self, faces, lists):
        return {self.endpoints(d)[0]: lists[self.endpoints(d)[0]] for f in faces for d in f}

    def solve(self, faces, outer, edge_palettes, lists):
        incident = {dart: face for face in faces for dart in face}
        assert len(incident) == sum(map(len, faces))
        assert self.boundary(faces, outer[-1]) == outer
        assert self.restrict(faces, lists).keys() == lists.keys()
        for face, palette in faces.items():
            ends = [self.endpoints(d) for d in face]
            assert len(ends) in (3, 4) and len({u for u, _ in ends}) == len(ends)
            assert all(ends[i - 1][1] == u for i, (u, _) in enumerate(ends))
            assert len(palette) <= len(face)
        vertex_path = [self.endpoints(d)[0] for d in outer]
        x, y = vertex_path[0], vertex_path[-1]
        assert len(lists[x]) == len(lists[y]) == 1
        cx, cy = min(lists[x]), min(lists[y])
        assert compatible(cx, cy, edge_palettes.get(abs(outer[-1]), EMPTY))
        if len(outer) == 2:
            assert compatible(cx, cy, edge_palettes.get(abs(outer[0]), EMPTY))
        assert all(len(lists[v]) >= (8 if v in vertex_path else 10)
                   for v in lists.keys() - {x, y})

        parallel = {}
        for number in sorted({abs(d) for d in incident}):
            parallel.setdefault(frozenset(self.edges[number]), []).append(number)
        outer_pair = {abs(d) for d in outer} if len(outer) == 2 else set()
        for group in parallel.values():
            pair = next((p for p in combinations(group, 2) if set(p) != outer_pair), None)
            if pair is None:
                continue
            self.counts["parallel split"] += 1
            keep, replace = pair
            old_boundary_edge = next((d for d in outer if abs(d) in pair), None)
            if old_boundary_edge is not None and abs(old_boundary_edge) != keep:
                keep, replace = replace, keep
            outside_start = next(d for d in outer if abs(d) not in pair)
            exterior = flood(incident[outside_start], incident, set(pair))
            outside = {}
            for f in exterior:
                changed = tuple(d if abs(d) != replace else keep * (
                    1 if self.edges[keep] == self.endpoints(d) else -1) for d in f)
                outside[changed] = faces[f]
            inside = {f: p for f, p in faces.items() if f not in exterior}
            assert inside and outside
            answer = self.solve(outside, outer, edge_palettes, self.restrict(outside, lists))
            work = self.restrict(inside, lists)
            work.update({v: {answer[v]} for v in self.edges[keep]})
            fixed = next(d for face in inside for d in face if abs(d) == keep)
            assert len(self.boundary(inside, fixed)) == 2
            answer.update(self.solve(inside, self.boundary(inside, fixed), {}, work))
            return answer

        if len(outer) == 2:
            opened = incident[outer[0]]
            mark = faces[opened]
            self.counts[f"outer digon with {len(opened)}-face"] += 1
            remaining = {f: p for f, p in faces.items() if f != opened}
            current_outer = self.boundary(remaining, outer[-1])
            marks = edge_palettes.copy()
            if {cx, cy} <= mark:
                outgoing = current_outer[1]
                marks[abs(outgoing)] = mark - ({cx} if len(opened) == 3 else {cx, cy})
                self.counts[f"transferred digon {len(opened)}-face mark"] += 1
            return self.solve(remaining, current_outer, marks, lists)

        if len(faces) == 1 and len(outer) == 3:
            self.counts["triangle base"] += 1
            v = vertex_path[1]
            for c in sorted(lists[v]):
                if (compatible(cx, c, edge_palettes.get(abs(outer[0]), EMPTY))
                        and compatible(c, cy, edge_palettes.get(abs(outer[1]), EMPTY))
                        and not rainbow([cx, c, cy], next(iter(faces.values())))):
                    return {x: cx, v: c, y: cy}
            raise AssertionError("triangle extension failed")

        outer_ids = {abs(d) for d in outer}
        for number in sorted({abs(d) for d in incident} - outer_ids):
            u, v = self.edges[number]
            if u not in vertex_path or v not in vertex_path:
                continue
            self.counts["chord split"] += 1
            inner_dart = -number if vertex_path.index(u) < vertex_path.index(v) else number
            inside_set = flood(incident[inner_dart], incident, {number})
            inside = {f: faces[f] for f in inside_set}
            outside = {f: p for f, p in faces.items() if f not in inside_set}
            answer = self.solve(outside, self.boundary(outside, outer[-1]), edge_palettes,
                                self.restrict(outside, lists))
            work = self.restrict(inside, lists)
            work.update({v: {answer[v]} for v in (u, v)})
            answer.update(self.solve(inside, self.boundary(inside, inner_dart), edge_palettes, work))
            return answer

        self.counts["peel"] += 1
        v, w = vertex_path[1:3]
        last_face = incident[outer[1]]
        last_mark = faces[last_face] if len(last_face) == 4 else EMPTY
        incoming = edge_palettes.get(abs(outer[0]), EMPTY)
        outgoing = edge_palettes.get(abs(outer[1]), EMPTY)
        available = sorted(c for c in lists[v] if compatible(cx, c, incoming))
        reserved = next(set(pair) for pair in combinations(available, 2)
                        if set(pair) - outgoing and set(pair) - last_mark)
        remaining = {}
        marks = edge_palettes.copy()
        newly_exposed = set()
        for face, palette in faces.items():
            starts = [self.endpoints(d)[0] for d in face]
            if v not in starts:
                remaining[face] = palette
                continue
            order = rotate_last(face, face[starts.index(v) - 1])
            _, right = self.endpoints(order[0])
            left, _ = self.endpoints(order[-1])
            newly_exposed.update({left, right} - {x, w})
            hits = reserved & palette
            if len(face) == 3:
                if hits:
                    marks[abs(order[1])] = palette
                continue
            diagonal = len(self.edges) + 1
            self.edges[diagonal] = (left, right)
            remaining[(diagonal,) + order[1:-1]] = palette - hits if len(hits) == 1 else EMPTY
            self.counts[f"quadrilateral peel with {len(hits)} hits"] += 1
            if len(hits) == 2:
                assert right != w
                marks[diagonal] = palette - reserved
        work = {u: candidates - reserved if u in newly_exposed else candidates
                for u, candidates in lists.items() if u != v}
        current_outer = self.boundary(remaining, outer[-1])
        answer = self.solve(remaining, current_outer, marks, work)
        answer[v] = min(c for c in reserved if compatible(c, answer[w], outgoing))
        for face, palette in faces.items():
            colors = [answer[self.endpoints(d)[0]] for d in face]
            assert all(colors[i - 1] != c for i, c in enumerate(colors))
            assert not rainbow(colors, palette)
        return answer


def pad(faces, face, owner, count, label):
    previous = next(v for v in face if v != owner)
    vertices = []
    for i in range(count):
        vertex = f"{label}-{i}"
        children = stack(faces, face, vertex)
        face = next(f for f in children if owner in f and previous in f)
        previous = vertex
        vertices.append(vertex)
    return vertices


def boundary_fixtures():
    counts = Counter()
    for middle in (("a",), ("a", "b")):
        opened = ("x", "y", *reversed(middle))
        path = ("x", *middle, "y")
        other_faces = [(a, b, "c") for a, b in zip(path, path[1:])]
        other_faces.append(("y", "x", "c"))
        replay = DiskReplay([opened, *other_faces])
        first = replay.cycle(opened)[0]
        closing = len(replay.edges) + 1
        replay.edges[closing] = ("y", "x")
        faces = {replay.cycle(f): EMPTY for f in other_faces[:-1]}
        faces[(closing, *replay.cycle(other_faces[-1])[1:])] = EMPTY
        mark = frozenset(range(len(opened)))
        faces[replay.cycle(opened)] = mark
        lists = {v: set(range(10)) for v in {*middle, "c"}} | {"x": {0}, "y": {1}}
        answer = replay.solve(faces, (first, closing), {first: {0, 7}, closing: {1, 8}}, lists)
        assert not rainbow([answer[v] for v in opened], mark)
        counts.update(replay.counts)

    boundary = ("x", "y", "z")
    lens_left, lens_right = ("x", "y", "a"), ("y", "x", "a")
    replay = DiskReplay([boundary, lens_left, lens_right])
    first, *rest = replay.cycle(boundary)
    inner = len(replay.edges) + 1
    replay.edges[inner] = ("x", "y")
    face_right = (-inner, *replay.cycle(lens_right)[1:])
    faces = {(inner, *rest): EMPTY, replay.cycle(lens_left): EMPTY, face_right: {0, 3, 4}}
    lists = {"x": {0}, "y": set(range(8)), "z": {9}, "a": set(range(10))}
    mark = {0, 1, 2}
    answer = replay.solve(faces, (first, *rest), {first: mark}, lists)
    assert compatible(answer["x"], answer["y"], mark)
    assert not rainbow([answer[v] for v in lens_right], faces[face_right])
    counts.update(replay.counts)
    assert counts["transferred digon 3-face mark"] and counts["transferred digon 4-face mark"]
    assert counts["parallel split"]
    return dict(counts)


def mixed_control():
    original_lists, original_faces, base_nodes, apex_cases = mirzakhani()
    graph = adjacency(original_lists, face_edges(original_faces))
    assert {len(neighbors) for neighbors in graph.values()}.isdisjoint({0, 1, 2, 3, 5})
    chosen = matching({v: [f for f in sorted(original_faces) if v in f]
                       for v in graph if len(graph[v]) == 4})
    full_faces = original_faces.copy()
    low = []
    for owner, face in sorted(chosen.items()):
        low.append(pad(full_faces, face, owner, 4, f"pad-{owner}"))
    wheel_face, *other_faces = sorted(original_faces - set(chosen.values()))
    a, b, c = wheel_face
    t, z = "extra-core", "wheel"
    quadrilateral = (a, t, b, c)
    full_faces.remove(wheel_face)
    full_faces.add((a, b, t))
    full_faces.update((v, quadrilateral[(i + 1) % 4], z) for i, v in enumerate(quadrilateral))
    low.append(pad(full_faces, (a, b, t), t, 8, "pad-extra"))
    low.append([z])
    for i, face in enumerate(other_faces):
        singleton = f"singleton-{i}"
        stack(full_faces, face, singleton)
        low.append([singleton])
    core = set(original_lists) | {t}
    faces = original_faces - {wheel_face} | {(a, b, t), quadrilateral}
    full_vertices = core | {v for component in low for v in component}
    graph = adjacency(full_vertices, face_edges(full_faces))
    plane_embedding(graph, full_faces)
    assert len(full_vertices) == 314 and len(full_faces) == 624
    assert {v for v in graph if len(graph[v]) >= 11} == core
    assert max(len(graph[v]) for v in full_vertices - core) <= 6
    assert graph[z] == set(quadrilateral)
    for component in low:
        internal = set(component)
        assert all(graph[v] - core <= internal for v in component)
        if len(component) == 1:
            assert len(graph[component[0]]) == (4 if component[0] == z else 3)
        else:
            first_four = set(component[:4])
            assert sorted(len(graph[v] & first_four) for v in first_four) == [2, 2, 3, 3]
            assert all(set(component[:i]) & graph[v] for i, v in enumerate(component) if i)
    core_graph = adjacency(core, face_edges(faces))
    assert core_graph == {v: graph[v] & core for v in core}
    plane_embedding(core_graph, faces)
    counts = Counter()
    witness_record = None
    rng = Random(741031)
    for trial in range(32):
        palette_size = 10 + trial % 7
        core_lists = {v: set(rng.sample(range(palette_size), 10)) for v in sorted(core)}
        if trial == 0:
            core_lists.update({v: set(map(int, cs)) | set(range(6, 12))
                               for v, cs in original_lists.items()})
        palettes = {f: frozenset(rng.sample(range(palette_size), 3)) for f in other_faces}
        palettes[quadrilateral] = frozenset(rng.sample(range(palette_size), 4))
        lists = core_lists | {z: set(palettes[quadrilateral])}
        lists.update({f"singleton-{i}": set(palettes[face]) for i, face in enumerate(other_faces)})
        for v in sorted(full_vertices - lists.keys()):
            lists[v] = set(rng.sample(range(palette_size), len(graph[v])))
        assert all(len(lists[v]) == min(10, len(graph[v])) for v in graph)
        outer = sorted(faces)[trial % len(faces)]
        boundary = outer[::-1]
        x, y = boundary[0], boundary[-1]
        cx = min(lists[x] - palettes.get(outer, EMPTY))
        cy = min(lists[y] - {cx})
        checker = DiskReplay(faces)
        partial = checker.solve({checker.cycle(f): palettes.get(f, EMPTY) for f in sorted(faces)
                                 if f != outer}, checker.cycle(boundary), {},
                                core_lists | {x: {cx}, y: {cy}})
        assert valid_coloring(core_graph, core_lists, partial)
        assert all(not rainbow([partial[v] for v in f], p) for f, p in palettes.items())
        answer = partial.copy()
        for component in low:
            internal = set(component)
            residual = {v: lists[v] - {partial[u] for u in graph[v] & core} for v in internal}
            extending = color({v: graph[v] & internal for v in internal}, residual)
            assert extending is not None
            answer.update(extending)
        assert valid_coloring(graph, lists, answer)
        counts.update(checker.counts)
        if trial == 0:
            witness_record = {"lists": {v: sorted(cs) for v, cs in lists.items()}, "colors": answer}
    return {"vertices": len(graph), "edges": len(face_edges(full_faces)), "faces": sorted(full_faces),
            "core": sorted(core), "degree_three_singletons": len(other_faces),
            "degree_four_singletons": [z], "assignments": 32, "disk_cases": dict(counts),
            "apex_cases": apex_cases, "base_search_nodes": base_nodes, "witness": witness_record}


if __name__ == "__main__":
    print(json.dumps({"boundary_fixtures": boundary_fixtures(), "mixed_example": mixed_control()},
                     indent=2, sort_keys=True))
