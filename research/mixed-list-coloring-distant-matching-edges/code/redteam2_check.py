"""Independent checks of the list reduction and its finite examples."""

from collections import Counter
from itertools import combinations, product


def edge(a, b):
    return frozenset((a, b))


def rim(vertices):
    return {edge(a, b) for a, b in zip(vertices, vertices[1:] + vertices[:1])}


def distances(n, edges):
    matrix = [[0 if a == b else 1 if edge(a, b) in edges else n + 1
               for b in range(n)] for a in range(n)]
    for middle in range(n):
        for a in range(n):
            for b in range(n):
                matrix[a][b] = min(matrix[a][b], matrix[a][middle] + matrix[middle][b])
    return matrix


def opposite(edges, first):
    u, v = first
    return {second for second in edges if second.isdisjoint(first)
            for a, b in (tuple(second),)
            if {edge(u, a), edge(v, b)} <= edges or {edge(u, b), edge(v, a)} <= edges}


def exhaustive_reduction():
    n = 6
    vertices = set(range(n))
    possible = [edge(a, b) for a, b in combinations(vertices, 2)]
    subsets = [set(subset) for size in range(n + 1) for subset in combinations(vertices, size)]
    triangles = [rim(triple) for triple in combinations(vertices, 3)]
    graphs = cases = 0
    for mask in range(1 << len(possible)):
        edges = {e for i, e in enumerate(possible) if mask & (1 << i)}
        if any(triangle <= edges for triangle in triangles):
            continue
        graphs += 1
        dist = distances(n, edges)
        for x in subsets:
            pairs = [e for e in edges if e <= x]
            endpoints = set().union(*pairs)
            if len(endpoints) != 2 * len(pairs):
                continue
            components = pairs + [{v} for v in x - endpoints]
            for flags in product((False, True), repeat=len(pairs)):
                chosen = [p for p, flag in zip(pairs, flags) if flag]
                if any(min(dist[a][b] for a in p for b in q) < (4 if q in chosen else 3)
                       for p in chosen for q in components if p != q):
                    continue
                cases += 1
                s = set().union(*chosen)
                losses = {v: sum(edge(v, w) in edges for w in s) for v in vertices - s}
                assert all(losses[v] == 0 for v in x - s)
                assert max(losses.values(), default=0) <= 1
                marked = (x - s) | {v for v, loss in losses.items() if loss}
                residual = {e for e in edges if e.isdisjoint(s)}
                expected = {e for e in pairs if e in residual}
                expected.update(e for p in chosen for e in opposite(edges, p) if e in residual)
                assert {e for e in residual if e <= marked} == expected
    print(f'Reduction: {graphs} labeled triangle-free graphs, {cases} admissible choices of X and M')


def patched_graph():
    u, v, w = list(range(10)), list(range(10, 20)), list(range(20, 25))
    edges = rim(u) | rim(v[::2]) | rim(v[1::2]) | rim(w)
    edges |= {edge(a, b) for a, b in zip(u, v)} | {edge(a, b) for a, b in zip(v[::2], w)}
    faces = [(u[i], u[(i + 1) % 10], u[(i + 2) % 10], v[(i + 2) % 10], v[i]) for i in u]
    faces += [tuple(v[1::2]), tuple(w)]
    faces += [(v[2 * i], v[2 * ((i + 1) % 5)], w[(i + 1) % 5], w[i]) for i in range(5)]
    assert Counter(e for f in faces for e in rim(f)) == Counter({e: 2 for e in edges})
    first, second = edge(0, 1), edge(5, 6)
    assert not any(rim(t) <= edges for t in combinations(u + v + w, 3))
    assert not opposite(edges, first) and not opposite(edges, second)
    dist = distances(25, edges)
    assert min(dist[a][b] for a in first for b in second) == 4
    assert not any(first.intersection(f) and second.intersection(f) for f in faces)
    quads = [rim(f) for f in faces if len(f) == 4]
    assert sum(len(a & b) == 1 for a, b in combinations(quads, 2)) == 5
    print('Patched graph: specified edges {u0,u1} and {u5,u6} checked, 25/40/17 vertices/edges/faces')


def residual_tube_faces():
    for gap in (2, 3, 4, 15, 20):
        layers = [tuple(range(5 * i, 5 * (i + 1))) for i in range(gap + 1)]
        faces = [layers[0], layers[-1]]
        faces += [(a[j-1], a[j], b[j], b[j-1])
                  for a, b in zip(layers, layers[1:]) for j in range(5)]
        edges = set().union(*(rim(f) for f in faces))
        chosen = [edge(*layers[0][:2]), edge(*layers[-1][:2])]
        dist = distances(5 * (gap + 1), edges)
        assert min(dist[a][b] for a in chosen[0] for b in chosen[1]) == gap
        assert not any(all(p.intersection(f) for p in chosen) for f in faces)
        s = set().union(*chosen)
        d = {e for p in chosen for e in opposite(edges, p) if e.isdisjoint(s)}
        assert d == {edge(*layers[1][:2]), edge(*layers[-2][:2])}
        regions = [set(f) for f in faces]
        # Removing a vertex merges all regions incident to it.
        for v in sorted(s):
            merged = set().union(*(f for f in regions if v in f)) - {v}
            regions = [f for f in regions if v not in f] + [merged]
        served = any(all(e & region for e in d) for region in regions)
        assert served == (gap < 4)
        print(f'Tube: distance {gap}, common face meeting D in the residual = {served}')


def path_control():
    core = (5, 6, 7, 8, 9)
    edges = rim(core) | {edge(*uv) for uv in [(0, 5), (1, 6), (2, 7), (4, 8)]}
    lists = [(3,), (4,), (3,), (5,), (4,), (1, 2, 3), (1, 2, 4), (1, 2, 3), (1, 2, 4), (1, 2)]

    def count(palette):
        return sum(all(choice[a] != choice[b] for a, b in edges) for choice in product(*palette))

    assert count(lists) == 0
    assert count(lists[:-1] + [(1, 2, 6)]) == 2
    print('Five-vertex path: 0 colorings of G-E(P) from 162 selections, 2 with a fresh color at z')


if __name__ == '__main__':
    exhaustive_reduction()
    patched_graph()
    residual_tube_faces()
    path_control()
