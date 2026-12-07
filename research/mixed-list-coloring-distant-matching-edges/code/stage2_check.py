"""Check the finite embedding and distance examples in the note."""

from collections import Counter, deque
from itertools import combinations, product


def pairs(cycle):
    return zip(cycle, cycle[1:] + cycle[:1])


def edge(u, v):
    return tuple(sorted((u, v)))


def distances(graph, start):
    result = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in result:
                result[v] = result[u] + 1
                queue.append(v)
    return result


def check_embedding(faces):
    darts = Counter(dart for face in faces for dart in pairs(face))
    assert all(len(set(face)) == len(face) for face in faces)
    assert all(count == darts[v, u] == 1 for (u, v), count in darts.items())
    graph = {u: set() for u, _ in darts}
    for u, v in darts:
        graph[u].add(v)
    turns = {u: {} for u in graph}
    for face in faces:
        for i, u in enumerate(face):
            turns[u][face[i - 1]] = face[(i + 1) % len(face)]
    for u, neighbors in graph.items():
        start = next(iter(neighbors))
        current = turns[u][start]
        visited = {start}
        while current != start:
            assert current not in visited
            visited.add(current)
            current = turns[u][current]
        assert visited == neighbors
    assert len(distances(graph, next(iter(graph)))) == len(graph)
    assert len(graph) - len(darts) // 2 + len(faces) == 2
    assert all(graph[u].isdisjoint(graph[v]) for u, v in darts)
    return graph


def in_square(graph, uv):
    u, v = uv
    return any(b in graph[a] for a in graph[u] - {v} for b in graph[v] - {u})


def matched_distance(graph, first, second):
    return min(distances(graph, u)[v] for u in first for v in second)


def cofacial(faces, first, second):
    return any(set(face).intersection(first) and set(face).intersection(second) for face in faces)


def patched_dodecahedron():
    u = [f'u{i}' for i in range(10)]
    v = [f'v{i}' for i in range(10)]
    w = [f'w{i}' for i in range(5)]
    faces = []
    for i in range(10):
        j, k = (i + 1) % 10, (i + 2) % 10
        face = (u[i], u[j], u[k], v[k], v[i])
        faces.append(face if i % 2 == 0 else face[::-1])
    faces.append(tuple(v[1::2][::-1]))
    faces.append(tuple(w))
    for i in range(5):
        j = (i + 1) % 5
        faces.append((v[2 * i], v[2 * j], w[j], w[i]))
    return faces


def positive_example():
    faces = patched_dodecahedron()
    graph = check_embedding(faces)
    assert len(graph) == 25
    assert any(len(face) == 5 for face in faces)
    squares = [{edge(u, v) for u, v in pairs(face)} for face in faces if len(face) == 4]
    assert any(len(a & b) == 1 for a, b in combinations(squares, 2))
    eligible = sorted({edge(u, v) for u in graph for v in graph[u] if not in_square(graph, (u, v))})
    examples = []
    for first, second in combinations(eligible, 2):
        if set(first).isdisjoint(second) and matched_distance(graph, first, second) == 4:
            if not cofacial(faces, first, second):
                examples.append((first, second))
    assert examples
    print(f'Patched graph: {len(graph)} vertices, {sum(map(len, graph.values())) // 2} edges, {len(faces)} faces')
    print(f'Patched graph: {len(examples)} square-free edge pairs at distance 4 that are not cofacial')
    print(f'Positive example: {examples[0]}')


def tube(gap):
    rings = [tuple((i, j) for j in range(5)) for i in range(gap + 1)]
    faces = [rings[0][::-1], rings[-1]]
    for first, second in zip(rings, rings[1:]):
        for j in range(5):
            k = (j + 1) % 5
            faces.append((first[j], first[k], second[k], second[j]))
    return faces, (rings[0][0], rings[0][1]), (rings[-1][0], rings[-1][1])


def separated_squares():
    for gap in (4, 15, 20):
        faces, first, second = tube(gap)
        graph = check_embedding(faces)
        assert in_square(graph, first) and in_square(graph, second)
        assert matched_distance(graph, first, second) == gap
        assert not cofacial(faces, first, second)
        print(f'Tube: distance {gap}, both edges in squares, no face meeting both edges')


def five_vertex_path_control():
    path = ('p1', 'p2', 'p3', 'p4', 'p5')
    outer = path + ('d', 'z', 'a')
    faces = [outer[::-1], ('p1', 'p2', 'b', 'a'), ('p2', 'p3', 'c', 'b'),
             ('p3', 'p4', 'p5', 'd', 'c'), ('a', 'b', 'c', 'd', 'z')]
    graph = check_embedding(faces)
    colors = dict(zip(path, ((3,), (4,), (3,), (5,), (4,))))
    colors.update(a=(1, 2, 3), b=(1, 2, 4), c=(1, 2, 3), d=(1, 2, 4), z=(1, 2))
    path_edges = {edge(u, v) for u, v in zip(path, path[1:])}
    edges = {edge(u, v) for u in graph for v in graph[u]}
    residual_edges = edges - path_edges
    assert {e for e in edges if set(e) <= set(path)} == path_edges
    assert all(colors[u] != colors[v] for u, v in path_edges)
    assert {v for v in graph if v not in outer and len(colors[v]) == 3} == {'b', 'c'}
    assert 'b' in graph['c']
    assert all(len(graph[v].intersection(path)) < len(colors[v]) - 1 for v in graph if v not in path)
    assert {v for v in graph if len(colors[v]) == 2} == {'z'}
    squares = {frozenset((u, v, w, x)) for u, v in edges for w in graph[v] - {u}
               for x in graph[w].intersection(graph[u]) - {v}}
    assert len(squares) == 2 and all(len(cycle.intersection(path)) == 2 for cycle in squares)
    vertices = tuple(graph)
    proper = 0
    for choice in product(*(colors[v] for v in vertices)):
        candidate = dict(zip(vertices, choice))
        proper += all(candidate[u] != candidate[v] for u, v in residual_edges)
    assert proper == 0
    print('Five-vertex path audit: 10 vertices, 2 four-cycles, no coloring among 162 list selections')


if __name__ == '__main__':
    positive_example()
    separated_squares()
    five_vertex_path_control()
