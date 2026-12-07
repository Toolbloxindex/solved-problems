"""Independent finite checks for the pinned mixed-list edition (Python stdlib)."""

from collections import Counter, deque
from itertools import combinations, product
from random import Random


def edge(u, v):
    return tuple(sorted((u, v)))


def adjacency(edges):
    neighbors = {}
    for u, v in edges:
        neighbors.setdefault(u, set()).add(v)
        neighbors.setdefault(v, set()).add(u)
    return neighbors


def distances(neighbors, start):
    distance = dict.fromkeys(start, 0)
    queue = deque(start)
    while queue:
        u = queue.popleft()
        for v in neighbors[u] - distance.keys():
            distance[v] = distance[u] + 1
            queue.append(v)
    return distance


def max_excess(edges, rings, short):
    """Max over U of e(U) + e(U,R) - sum(b(v)), by weighted closure."""
    prescribed = set().union(*rings)
    free = sorted(set(adjacency(edges)) - prescribed)
    residual = [dict() for _ in range(2 + len(free) + len(edges))]
    numbers = {v: i for i, v in enumerate(free, start=2)}

    def arc(u, v, capacity):
        residual[u][v] = capacity
        residual[v][u] = 0

    for v in free:
        arc(numbers[v], 1, 2 if v in short else 3)
    profit = 0
    for node, endpoints in enumerate(sorted(edges), start=2 + len(free)):
        required = set(endpoints) - prescribed
        if required:
            profit += 1
            arc(0, node, 1)
            for v in required:
                arc(node, numbers[v], len(edges) + 1)
    flow = 0
    while True:
        parent = {0: None}
        queue = deque([0])
        while queue and 1 not in parent:
            u = queue.popleft()
            for v, capacity in residual[u].items():
                if capacity and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if 1 not in parent:
            return profit - flow
        v = 1
        while v != 0:
            u = parent[v]
            residual[u][v] -= 1
            residual[v][u] += 1
            v = u
        flow += 1


def direct_excess(edges, rings, short):
    prescribed = set().union(*rings)
    free = set(adjacency(edges)) - prescribed
    best = 0
    for count in range(len(free) + 1):
        for selected in combinations(free, count):
            inside = set(selected) | prescribed
            earned = sum(u in inside and v in inside and
                         (u not in prescribed or v not in prescribed) for u, v in edges)
            best = max(best, earned - 3 * count + len(short.intersection(selected)))
    return best


def color_count(edges, lists):
    order = sorted(lists)
    return sum(all(colors[u] != colors[v] for u, v in edges)
               for picked in product(*(lists[v] for v in order))
               for colors in [dict(zip(order, picked))])


def square_models():
    edges, rings, short, lists = set(), [], set(), {12: (3, 4, 5, 6)}
    for i, start in enumerate((0, 6)):
        a, u, b, v, x, y = range(start, start + 6)
        for middle in (u, v, x, y):
            edges.update((edge(a, middle), edge(b, middle)))
        edges.update((edge(x, 12), edge(y, 12)))
        rings.append({a, u, b, v})
        short.update((x, y))
        lists.update({a: (0,), u: (2,), b: (1,), v: (2,),
                      x: (0, 1, 3 + 2 * i), y: (0, 1, 4 + 2 * i)})
    assert min(distances(adjacency(edges), rings[0])[v] for v in rings[1]) == 4
    assert max_excess(edges, rings, short) == direct_excess(edges, rings, short) == 1
    assert color_count(edges, lists) == 0
    enlarged_lists = lists | {12: (3, 4, 5, 6, 7)}
    assert color_count(edges, enlarged_lists) == 1

    # Replace the cut vertex by two adjacent vertices carrying its former
    # neighbors on their respective sides. Each side can flip bipartition.
    repaired = {e for e in edges if e != (10, 12) and e != (11, 12)}
    repaired.update({(10, 13), (11, 13), (12, 13)})
    assert min(distances(adjacency(repaired), rings[0])[v] for v in rings[1]) == 5
    assert max_excess(repaired, rings, short) == direct_excess(repaired, rings, short) == 0
    assert color_count(repaired, lists | {13: lists[12]}) == 4
    print('Exact boundary: distance 4 excess 1 and zero colorings; enlarged-list control 1; distance 5 excess 0 and 4 colorings')


def grids():
    """Add two-edge paths between opposite corners inside grid faces."""
    rand = Random(6026)
    counts = Counter()
    for count, separation in ((1, 0), (2, 5), (3, 13)):
        for test in range(80):
            height = 3 + test % 3
            width = (count - 1) * (separation + 1) + 2
            points = {(r, c): r * width + c for r in range(height) for c in range(width)}
            edges = {edge(v, points[other]) for (r, c), v in points.items()
                     for other in ((r + 1, c), (r, c + 1)) if other in points}
            faces = [[points[r, c], points[r + 1, c], points[r + 1, c + 1], points[r, c + 1]]
                     for r in range(height - 1) for c in range(width - 1)]
            rings = [set(faces[i * (separation + 1)]) for i in range(count)]
            for v in range(len(points), len(points) + 2 * width):
                index = rand.randrange(len(faces))
                face = faces[index]
                if rand.randrange(2):
                    face = face[1:] + face[:1]
                a, b, c, d = face
                edges.update((edge(a, v), edge(c, v)))
                faces[index] = [a, b, c, v]
                faces.append([a, v, c, d])
            neighbors = adjacency(edges)
            for ring_a, ring_b in combinations(rings, 2):
                actual = min(distances(neighbors, ring_a)[v] for v in ring_b)
                assert actual >= separation
                assert actual == separation or count == 3
            free = set(neighbors) - set().union(*rings)
            if count == 1:
                short = free
            else:
                short = set()
                vertices = sorted(free)
                rand.shuffle(vertices)
                for v in vertices:
                    if not (neighbors[v] & short) and rand.randrange(5):
                        short.add(v)
            assert max_excess(edges, rings, short) == 0
            counts[count] += 1
    print('Zero maximum excess on planar grid augmentations by ring count:', sorted(counts.items()))


def separator_patterns():
    for cycle in (False, True):
        tested = found = 0
        for length in range(9 if cycle else 4, 41):
            metric = lambda a, b: min(abs(a - b), length - abs(a - b)) if cycle else abs(a - b)
            pairs = [p for p in combinations(range(length), 2) if metric(*p) == 2]
            assert not any(all(metric(a, b) == 2 for a, b in combinations(triple, 2))
                           for triple in combinations(range(length), 3))
            for p, q in combinations(pairs, 2):
                tested += 1
                if set(p).isdisjoint(q) and max(metric(a, b) for a, b in product(p, q)) <= 3:
                    found += 1
                    marks = [v in p for v in sorted(p + q)]
                    assert all(a != b for a, b in zip(marks, marks[1:]))

        print(('cycle' if cycle else 'path'), 'pair comparisons:', tested, 'admissible and alternating:', found)


if __name__ == '__main__':
    square_models()
    grids()
    separator_patterns()
