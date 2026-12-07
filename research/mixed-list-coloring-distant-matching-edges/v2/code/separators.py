"""Replay finite checks for singleton packing and clean separators."""

from itertools import combinations
from pathlib import Path
from runpy import run_path


CODE = Path(__file__).parent
EMBEDDING = run_path(str(CODE / 'matching.py'))
check_embedding = EMBEDDING['check_embedding']
distances = EMBEDDING['distances']
compare_growth = run_path(str(CODE / 'growth.py'))['minimum_for_path']


def check_packing():
    controls = 0
    for order in range(6, 11):
        for ball_surplus in (0, 1):
            max_edges = 5 * (9 - ball_surplus) // 4 + 5 * ball_surplus
            for inner_surplus in range(ball_surplus + 1):
                inner_edge_cap = 2 * order - 4
                if inner_surplus == 0:
                    inner_edge_cap = min(inner_edge_cap, order - 1)
                elif order == 6:
                    inner_edge_cap = min(inner_edge_cap, 7)
                for inner_edges in range(order - 1, inner_edge_cap + 1):
                    assert 4 * order - inner_edges + inner_surplus - 2 > max_edges
                    controls += 1
    print(f'Ten-vertex ball: {controls} integer controls exclude surplus zero or one')

    for k in range(5, 41):
        radius = k - 3
        ball_order = min(compare_growth(radius, first_odd)
                         for first_odd in range(2, radius + 2))
        extra_order = ball_order - 10
        singleton_floor = (74 + 2 * ball_order + 6) // 7
        feasible = next(t for t in range(1, singleton_floor + 1)
                        if t + (t + 5) // 2 + extra_order <= 5 * t - 45)
        assert feasible == singleton_floor
        if k == 15:
            assert (ball_order, singleton_floor) == (83, 35)
            print('15-sparse packing: F_12 = 83 and a counterexample needs at least 35 original singletons')


def isometric(graph, walk, cycle=False):
    for i, u in enumerate(walk):
        actual = distances(graph, u)
        for j in range(i + 1, len(walk)):
            separation = j - i
            if cycle:
                separation = min(separation, len(walk) - separation)
            assert actual[walk[j]] == separation


def check_shortcuts():
    # Four quadrilaterals surround the square 1,2,4,5. The two paths
    # across its opposite pairs occupy opposite disks in this rotation.
    faces = [(1, 2, 4, 0), (1, 0, 4, 5), (2, 1, 5, 3), (2, 3, 5, 4)]
    graph = check_embedding(faces)
    isometric(graph, (0, 1, 2, 3))
    assert graph[4] == {0, 2, 5} and graph[5] == {1, 3, 4}
    assert all(not {0, 3} <= set(face) for face in faces)
    print('Geodesic control: adjacent double neighbors and an intervening separating square')

    cycle = tuple(range(8))
    faces = [cycle[::-1], (7, 0, 1, 8), (2, 3, 4, 9), (8, 1, 2, 9), (9, 4, 5, 6, 7, 8)]
    graph = check_embedding(faces)
    isometric(graph, cycle, cycle=True)
    assert graph[8] == {7, 1, 9} and graph[9] == {2, 4, 8}
    print('Eight-cycle control: an isometric cycle can have adjacent double neighbors')

    checked = 0
    for size in range(9, 41):
        for i, j in combinations(range(size), 2):
            left = {(i - 1) % size, (i + 1) % size}
            right = {(j - 1) % size, (j + 1) % size}
            if left & right:
                continue
            if any(min(abs(a - b), size - abs(a - b)) > 3 for a in left for b in right):
                continue
            labels = [a in left for a in sorted(left | right)]
            assert labels in ([True, False, True, False], [False, True, False, True])
            checked += 1
    print(f'Long cycles: {checked} admissible cross-distance patterns all have alternating endpoints')


def cylindrical_faces(width, height):
    rings = [tuple((row, col) for col in range(width)) for row in range(height)]
    faces = [rings[0][::-1], rings[-1]]
    for lower, upper in zip(rings, rings[1:]):
        for col in range(width):
            next_col = (col + 1) % width
            faces.append((lower[col], lower[next_col], upper[next_col], upper[col]))
    return rings, faces


def check_instance(graph, edges, singletons, spacing):
    chosen = set().union(*edges, singletons)
    assert all(graph[u] & chosen == (set(e) - {u}) for e in edges for u in e)
    assert all(not graph[u] & chosen for u in singletons)
    distance = {u: distances(graph, u) for e in edges for u in e}
    assert min(distance[u][v] for u in edges[0] for v in edges[1]) >= spacing
    assert min(distance[u][v] for e in edges for u in e for v in singletons) >= spacing


def check_cycle_example():
    width, height = 109, 17
    rings, faces = cylindrical_faces(width, height)
    cycle = rings[1]
    upper = rings[2]
    faces.remove((cycle[4], cycle[5], upper[5], upper[4]))
    faces.remove((cycle[5], cycle[6], upper[6], upper[5]))
    ear = (-1, 5)
    faces.extend([(cycle[4], cycle[5], cycle[6], ear),
                  (cycle[4], ear, cycle[6], upper[6], upper[5], upper[4])])
    graph = check_embedding(faces)
    edges = [set(cycle[:2]), set(cycle[16:18])]
    singletons = set(rings[-1][0:108:3])
    check_instance(graph, edges, singletons, 15)
    isometric(graph, cycle, cycle=True)
    for u in cycle:
        distance = distances(graph, u)
        assert all(distance[v] >= 3 for v in singletons)
    cycle_vertices = set(cycle)
    assert [v for v in graph if v not in cycle_vertices and len(graph[v] & cycle_vertices) > 1] == [ear]

    # For every subset of these singletons, the inherited neighborhood
    # edges are bounded by the number of edges in a path on that subset.
    neighborhoods = {v: graph[v] for v in singletons}
    owners = {u: v for v, neighbors in neighborhoods.items() for u in neighbors}
    assert len(owners) == sum(map(len, neighborhoods.values()))
    links = {frozenset((u, v)) for u in owners for v in graph[u] & owners.keys()}
    columns = sorted(singletons)
    assert len(links) == len(singletons) - 1
    assert {frozenset(owners[u] for u in link) for link in links} == {
        frozenset((a, b)) for a, b in zip(columns, columns[1:])
    }

    removed = set().union(*edges)
    opposing = []
    for uv in edges:
        u, v = uv
        opposing.extend({a, b} for a in graph[u] - removed for b in (graph[v] & graph[a]) - removed)
    sides = [set(face) for face in faces]
    for v in sorted(removed):
        merged = set().union(*(face for face in sides if v in face)) - {v}
        sides = [face for face in sides if v not in face] + [merged]
    assert len(opposing) == 4
    assert not any(all(side & e for e in opposing) for side in sides)

    # A proper illustrative precoloring of the cycle leaves the ear a two-list.
    cycle_colors = [col % 2 for col in range(width)]
    cycle_colors[6] = cycle_colors[-1] = 2
    coloring = {v: (cycle_colors[col] + row - 1) % 3
                for row, ring in enumerate(rings) for col, v in enumerate(ring)}
    coloring[ear] = 1
    assert {coloring[v] for v in graph[ear]} == {0, 2}
    assert all(coloring[u] != coloring[v] for u in graph for v in graph[u])
    print(f'Clean cycle: {len(graph)} vertices, {len(singletons)} singletons, four opposite edges with no common face')


def check_singleton_cut():
    k = 15
    rings, faces = cylindrical_faces(40, 2 * k + 2)
    patch = (rings[0][3], rings[0][4], rings[1][4], rings[1][3])
    a, b, c, d = patch
    u, v = (-1, 3), (-1, 4)
    faces.remove(patch)
    faces.extend([(a, b, c, v, u), (a, u, v, c, d)])
    graph = check_embedding(faces)
    edges = [set(rings[0][:2]), set(rings[-1][:2])]
    wall = {rings[k + col % 2][col] for col in range(len(rings[0]))}
    check_instance(graph, edges, wall, k)
    residual = {u: neighbors - wall for u, neighbors in graph.items() if u not in wall}
    reachable = distances(residual, next(iter(edges[0])))
    assert reachable.keys().isdisjoint(edges[1])
    largest_matching_distance = max(distances(graph, u)[v] for u in edges[0] for v in edges[1])
    assert largest_matching_distance == 2 * k + 2
    assert (a, b, c, v, u) in faces and len({a, b, c, v, u}) == 5
    print(f'Singleton separator: {len(wall)} independent vertices separate two matched edges in a nonbipartite 15-sparse host')


def main():
    check_packing()
    check_shortcuts()
    check_cycle_example()
    check_singleton_cut()


if __name__ == '__main__':
    main()
