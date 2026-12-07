#!/usr/bin/env python3
"""Independent straight-line, theorem-hypothesis, and RUP checks."""
from collections import deque
from itertools import combinations, permutations
import json
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def between(a, b, p):
    return turn(a, b, p) == 0 and all(
        min(a[i], b[i]) <= p[i] <= max(a[i], b[i]) for i in (0, 1)
    )


def distances(start, adj):
    work = deque([start])
    distance = {start: 0}
    while work:
        v = work.popleft()
        for u in adj[v]:
            if u not in distance:
                distance[u] = distance[v] + 1
                work.append(u)
    return distance


def unit_conflict(clauses, assumptions):
    assigned = set(assumptions)
    while True:
        units = set()
        for clause in clauses:
            if assigned.intersection(clause):
                continue
            remaining = [lit for lit in clause if -lit not in assigned]
            if not remaining:
                return True
            if len(remaining) == 1:
                units.add(remaining[0])
        if not units - assigned:
            return False
        assigned.update(units)
        if any(-lit in assigned for lit in assigned):
            return True


def dimacs_rows(lines):
    for line in lines:
        tokens = [int(x) for x in line.split()]
        assert tokens[-1] == 0 and 0 not in tokens[:-1]
        yield tuple(tokens[:-1])


def main():
    g = json.loads((DATA / "instances.json").read_text())["boundary_obstruction"]
    pts, lists = g["positions"], g["lists"]
    vertices = set(pts)
    edges = [frozenset(pair) for pair in g["edges"]]
    assert set(lists) == vertices and len(set(tuple(p) for p in pts.values())) == len(pts)
    assert all(len(e) == 2 and e <= vertices for e in edges)
    assert len(set(edges)) == len(edges)
    adj = {v: {u for u in vertices if {u, v} in edges} for v in vertices}
    for edge in edges:
        u, v = edge
        assert not adj[u] & adj[v], ("triangle", edge)
        assert not any(between(pts[u], pts[v], pts[w]) for w in vertices - edge)
    for first, second in combinations(edges, 2):
        if first & second:
            continue
        a, b = [pts[v] for v in first]
        c, d = [pts[v] for v in second]
        assert not (turn(a, b, c) * turn(a, b, d) < 0
                    and turn(c, d, a) * turn(c, d, b) < 0)
    boundary, path = g["outer_face"], g["path"]
    outer = set(boundary)
    inner = vertices - outer
    assert len(outer) == len(boundary)
    for u, v in zip(boundary, boundary[1:] + boundary[:1]):
        assert {u, v} in edges
        assert all(turn(pts[u], pts[v], pts[w]) >= 0 for w in boundary)
        assert all(turn(pts[u], pts[v], pts[w]) > 0 for w in inner)
    assert 3 <= len(path) <= 5 and len(set(path)) == len(path)
    path_edges = {frozenset(e) for e in zip(path, path[1:])}
    assert all(e in edges for e in path_edges)
    assert path == boundary[:len(path)]
    assert set(distances(path[0], adj)) == vertices
    size = {v: len(set(lists[v])) for v in vertices}
    assert all(size[v] == len(lists[v]) for v in vertices)
    assert all(size[v] == 1 for v in path)
    assert all(3 <= size[v] <= 4 for v in inner)
    assert all(2 <= size[v] <= 4 for v in outer - set(path))
    assert all(lists[u] != lists[v] for u, v in edges
               if {u, v} <= set(path))
    short_interior = {v for v in inner if size[v] == 3}
    assert all(len(adj[v] & short_interior) <= 1 for v in short_interior)
    for u in short_interior:
        component = {u} | (adj[u] & short_interior)
        if len(component) == 2:
            d = distances(u, adj)
            assert all(d.get(v, float("inf")) >= 15 for v in short_interior - component)
    # Verify each forbidden configuration from Definition 6.
    for v in vertices:
        if len(path) == 5:
            assert len(adj[v] & set(path)) < size[v] - 1 or v in path
        elif size[v] == 2:
            assert not (adj[v] & {path[0], path[-1]})
    assert not any(size[u] == size[v] == 2 for u, v in edges)
    cycles4 = set()
    for w, x, y, z in permutations(vertices, 4):
        if x not in adj[w] or y not in adj[x] or z not in adj[y] or w not in adj[z]:
            continue
        cycles4.add(frozenset((frozenset((w, x)), frozenset((x, y)),
                               frozenset((y, z)), frozenset((z, w)))))
        if w in inner and {x, y, z} <= outer:
            assert (size[w], size[x], size[y], size[z]) != (3, 3, 2, 3)
        if w in inner and z in inner and {x, y} <= outer:
            assert (size[w], size[x], size[y], size[z]) not in {(3, 3, 3, 3), (3, 2, 3, 3)}

    remainder = set(vertices) - set(path)
    residual = {v: set(lists[v]) - {lists[u][0] for u in adj[v] if u in path}
                for v in remainder}
    assert set(map(frozenset, residual.values())) == {frozenset((1, 2))}
    assert all(len(adj[v] & remainder) == 2 for v in remainder)
    assert len(remainder) % 2 == 1 and len(distances(next(iter(remainder)),
               {v: adj[v] & remainder for v in remainder})) == len(remainder)

    # Rebuild the CNF independently, accounting for every exactly-one and conflict clause.
    occurrences = [(v, c) for v, colors in lists.items() for c in colors]
    var = dict(zip(occurrences, range(1, len(occurrences) + 1)))
    expected = []
    for v, colors in lists.items():
        expected.append(frozenset(var[v, c] for c in colors))
        expected.extend(frozenset((-var[v, a], -var[v, b])) for a, b in combinations(colors, 2))
    for u, v in edges:
        if {u, v} not in path_edges:
            expected.extend(frozenset((-var[u, c], -var[v, c]))
                            for c in set(lists[u]).intersection(lists[v]))
    header, *rows = (DATA / "boundary-obstruction.cnf").read_text().splitlines()
    clauses = list(dimacs_rows(rows))
    assert header == f"p cnf {len(var)} {len(clauses)}"
    assert sorted(map(sorted, expected)) == sorted(map(sorted, clauses))
    proof = list(dimacs_rows((DATA / "boundary-obstruction.rup").read_text().splitlines()))
    assert proof and proof[-1] == ()
    for clause in proof:
        assert unit_conflict(clauses, [-lit for lit in clause]), clause
        clauses.append(clause)
    print(f"Plane target valid, {len(cycles4)} four-cycles, interior short set "
          f"{sorted(short_interior)}, residual odd cycle of length {len(remainder)}.")
    print(f"Independent {len(var)}-variable DIMACS reconstruction and "
          f"{len(proof)} RUP additions verified.")


if __name__ == "__main__":
    main()
