"""Check the sharp square example and orientations on square interfaces."""

from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path


CODE = Path(__file__).parent
TOOLS = run_path(str(CODE / 'matching.py'))
CYLINDER = run_path(str(CODE / 'separators.py'))['cylindrical_faces']
distances = TOOLS['distances']


def check_embedding(walks):
    """Check a sphere rotation system, allowing cut vertices and bridges."""
    darts = Counter((u, v) for walk in walks for u, v in TOOLS['pairs'](walk))
    assert all(u != v and count == darts[v, u] == 1 for (u, v), count in darts.items())
    graph = {u: set() for u, _ in darts}
    for u, v in darts:
        graph[u].add(v)
    turns = {u: {} for u in graph}
    for walk in walks:
        for i, u in enumerate(walk):
            turns[u][walk[i - 1]] = walk[(i + 1) % len(walk)]
    for u, neighbors in graph.items():
        start = next(iter(neighbors))
        visited = set()
        current = start
        while current not in visited:
            visited.add(current)
            current = turns[u][current]
        assert current == start and visited == neighbors
    assert len(distances(graph, next(iter(graph)))) == len(graph)
    assert len(graph) - len(darts) // 2 + len(walks) == 2
    assert all(graph[u].isdisjoint(graph[v]) for u, v in darts)
    return graph


def check_bipartite(graph):
    start = next(iter(graph))
    layers = distances(graph, start)
    assert len(layers) == len(graph)
    assert all((layers[u] - layers[v]) % 2 for u in graph for v in graph[u])


def square_side(index):
    a, b, u, v, x, y = ((index, key) for key in 'abuvxy')
    square = (a, u, b, v)
    center = (0, 'z')
    faces = [square, (a, v, b, x), (center, x, b, y), (a, y, b, u)]
    join_face = (center, y, a, x)
    return square, (x, y), faces, join_face


def check_counterexample():
    left, first_pair, left_faces, first_join = square_side(1)
    right, second_pair, right_faces, second_join = square_side(2)
    graph = check_embedding([*left_faces, *right_faces, first_join + second_join])
    check_bipartite(graph)
    assert min(distances(graph, u)[v] for u in left for v in right) == 4
    small = first_pair + second_pair
    assert all(not graph[u].intersection(small) for u in small)
    assignment = {
        left[0]: {5}, left[2]: {6}, left[1]: {7}, left[3]: {7},
        right[0]: {8}, right[2]: {9}, right[1]: {10}, right[3]: {10},
        first_pair[0]: {1, 5, 6}, first_pair[1]: {2, 5, 6},
        second_pair[0]: {3, 8, 9}, second_pair[1]: {4, 8, 9},
        (0, 'z'): {1, 2, 3, 4},
    }
    edges = [(u, v) for u in graph for v in graph[u] if u < v]
    vertices = sorted(graph)
    attempts = colorings = 0
    for colors in product(*(sorted(assignment[v]) for v in vertices)):
        coloring = dict(zip(vertices, colors, strict=True))
        colorings += all(coloring[u] != coloring[v] for u, v in edges)
        attempts += 1
    assert (len(graph), len(edges), attempts, colorings) == (13, 20, 324, 0)
    print(f'Distance-four obstruction: {len(graph)} vertices, {len(edges)} edges, '
          f'{colorings} proper colorings in {attempts} list selections')


def check_orientation(graph, rings, small):
    check_bipartite(graph)
    assert all(not graph[u].intersection(small) for u in small)
    prescribed = set().union(*rings)
    remaining = set(graph) - prescribed
    assert small <= remaining
    slots = {
        u: tuple((u, i) for i in range((2 if u in small else 3) - len(graph[u] & prescribed)))
        for u in remaining
    }
    edges = [(u, v) for u in sorted(remaining) for v in sorted(graph[u] & remaining) if u < v]
    matched = {}

    def augment(edge, seen):
        for u in edge:
            for slot in slots[u]:
                if slot in seen:
                    continue
                seen.add(slot)
                if slot not in matched or augment(matched[slot], seen):
                    matched[slot] = edge
                    return True
        return False

    for edge in edges:
        assert augment(edge, set()), edge
    assert set(matched.values()) == set(edges)
    tails = {edge: slot[0] for slot, edge in matched.items()}
    for u in remaining:
        assert sum(t == u for t in tails.values()) + len(graph[u] & prescribed) <= (
            2 if u in small else 3)
    return len(edges)


def check_cylinders():
    for layers, indices in ((6, (0, 5)), (27, (0, 13, 26))):
        rings, faces = CYLINDER(4, layers)
        graph = check_embedding(faces)
        prescribed = [rings[i] for i in indices]
        small = {v for v in graph if v[0] not in indices and sum(v) % 2 == 0}
        span = min(distances(graph, u)[v] for first, last in zip(prescribed, prescribed[1:])
                   for u in first for v in last)
        directed = check_orientation(graph, prescribed, small)
        print(f'{len(indices)} square interfaces at distance {span}: {len(small)} three-lists, '
              f'{directed} interior edges assigned tails')


def check_caps():
    rings, faces = CYLINDER(4, 55)
    for layer, end in ((0, rings[0][::-1]), (54, rings[-1])):
        pentagon = tuple((layer, n) for n in range(4, 9))
        faces.remove(end)
        # Insert a pentagon joined by a bridge. Both darts of the bridge
        # occur in the same face walk, and its ring corner occurs twice.
        faces.extend([pentagon, (end[0], pentagon[0], *pentagon[:0:-1], pentagon[0], *end)])
    graph = check_embedding(faces)
    selected = (rings[0][:2], rings[-1][:2])
    small = {v for v in graph if 14 < v[0] < 39 and sum(v) % 2 == 0}
    chosen = set(small).union(*selected)
    assert all(not graph[u] & chosen for u in small)
    assert all(graph[u] & chosen == (set(edge) - {u}) for edge in selected for u in edge)
    assert min(distances(graph, u)[v] for edge in selected for u in edge for v in small) == 15
    assert all(TOOLS['in_square'](graph, edge) for edge in selected)
    assert not TOOLS['cofacial'](faces, *selected)
    assert any(len(face) == 5 for face in faces)
    middle = {u: {v for v in adj if 14 <= v[0] <= 39}
              for u, adj in graph.items() if 14 <= u[0] <= 39}
    assigned = check_orientation(middle, (rings[14], rings[39]), small)
    neighbors = set().union(*(graph[u] for u in small))
    overlap = sum(len(graph[u] & small) - 1 for u in neighbors)
    assert 4 * overlap >= 2 * len(small) + 95
    print(f'Nonbipartite host: {len(graph)} vertices, {len(small)} singletons, '
          f'gap 15 to the nearer matching edge, {assigned} interior tails')


if __name__ == '__main__':
    check_counterexample()
    check_cylinders()
    check_caps()
