"""Small plane graphs, with GNV Figure 10 and 11 labels transcribed from v2."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import atan2, cos, pi, sin


def edges_from_words(words):
    return [tuple(ord(v) - ord("a") for v in edge) for edge in words.split()]


def polygon(n, scale=100_000):
    return [(round(scale * cos(2 * pi * i / n)), round(scale * sin(2 * pi * i / n)))
            for i in range(n)]


def cycle(n, offset=0):
    return [(i + offset, (i + 1) % n + offset) for i in range(n)]


def wheel(n):
    return polygon(n) + [(0, 0)], cycle(n) + [(i, n) for i in range(n)]


def prism(n):
    return (polygon(n) + polygon(n, 35_000),
            cycle(n) + cycle(n, n) + [(i, n + i) for i in range(n)])


def bipartite_2(n):
    return ([(0, 0), (2, 0)] + [(1, i) for i in range(n)],
            [(v, i + 2) for v in (0, 1) for i in range(n)])


def cycle_drawing(n):
    return polygon(n), cycle(n)


def drawing(points, words):
    return points, edges_from_words(words)


def faces_of(points, edges):
    """Trace left faces from a verified straight-line drawing."""
    neighbors = {v: [] for v in points}
    def orientation(u, v, w):
        x, y = points[u]
        return ((points[v][0] - x) * (points[w][1] - y)
                - (points[v][1] - y) * (points[w][0] - x))

    if len(set(points.values())) != len(points):
        raise ValueError("drawing vertices must be distinct")
    for u, v in edges:
        if u == v or v in neighbors[u]:
            raise ValueError("drawing must be simple")
        neighbors[u].append(v)
        neighbors[v].append(u)
        for w in points.keys() - {u, v}:
            if (orientation(u, v, w) == 0
                    and sum((points[w][i] - points[u][i]) * (points[w][i] - points[v][i])
                            for i in range(2)) <= 0):
                raise ValueError("a vertex lies on an edge")
    for (u, v), (s, t) in combinations(edges, 2):
        if len({u, v, s, t}) == 4:
            if (orientation(u, v, s)*orientation(u, v, t) < 0
                    and orientation(s, t, u)*orientation(s, t, v) < 0):
                raise ValueError("drawing has a crossing")

    for u, adjacent in neighbors.items():
        adjacent.sort(key=lambda v: atan2(points[v][1] - points[u][1],
                                         points[v][0] - points[u][0]))
    darts = {(u, v) for u, adjacent in neighbors.items() for v in adjacent}
    faces = []
    while darts:
        start = min(darts)
        u, v = start
        face = []
        while (u, v) in darts:
            face.append(u)
            darts.remove((u, v))
            adjacent = neighbors[v]
            u, v = v, adjacent[adjacent.index(u) - 1]
        assert (u, v) == start
        faces.append(tuple(face))
    def area(face):
        return sum(points[u][0] * points[v][1] - points[v][0] * points[u][1]
                   for u, v in zip(face, face[1:] + face[:1]))

    faces.sort(key=area)
    if not (area(faces[0]) < 0 and all(area(face) > 0 for face in faces[1:])):
        raise ValueError("expected one outer face and positively oriented inner faces")
    return faces


def square(inner, words):
    return drawing([(0, 0), (100, 0), (100, -100), (0, -100)] + inner,
                   "ab bc cd da " + words)


def pentagon(words):
    return drawing([(0, 0), (50, 26), (100, 0), (100, -50), (0, -50), (50, -25)],
                   "ab bc cd de ea " + words)


def triangle(inner, words):
    return drawing([(50, 100), (100, 0), (0, 0)] + inner, "ab bc ca " + words)


PATTERNS = {
    "3.1": cycle_drawing(3),
    "4.1": cycle_drawing(4),
    "4.2": wheel(3),
    "5.1": cycle_drawing(5),
    "5.2": bipartite_2(3),
    "5.3": drawing([(0, 5), (5, 0), (0, -5), (-5, 0), (0, 0)],
                   "ab bc cd da ae ce de"),
    "5.4": wheel(4),
    "5.5": triangle([(50, 42), (50, 20)], "ad bd cd be ce de"),
    "6.1": square([(23, -22), (50, -50)], "de eb df fb"),
    "6.2": pentagon("ef fc"),
    "6.3": square([(23, -22), (50, -50)], "de eb df fb ef"),
    "6.4": cycle_drawing(6),
    "6.5": pentagon("af df ef"),
    "6.6": pentagon("af cf df ef"),
    "6.7": square([(20, -54), (54, -54)], "ae de ef af df cf"),
    "6.8": pentagon("af bf cf df ef"),
    "6.9": square([(30, -70), (49, -50)], "ae af bf cf ce de"),
    "6.10": pentagon("bf df ef"),
    "6.11": square([(30, -70), (50, -50)], "ae de ef fb ec"),
    "6.12": square([(30, -70), (68, -34)], "ae af de ef ec fc"),
    "6.13": prism(3),
    "6.14": square([(30, -70), (67, -32)], "ae de ef fb ec af"),
    "6.15": square([(19, -51), (49, -50)], "ae de ef af bf cf df"),
    "6.16": square([(30, -70), (68, -34)], "ae af bf cf ce de ef"),
    "6.17": triangle([(50, 45), (71, 20), (29, 20)], "de ef fd ad ae af be bf cf"),
    "6.18": triangle([(50, 20), (66, 39), (34, 39)], "de ef fd ae af be bd cf cd"),
    "6.19": drawing([(0, 5), (5, 0), (0, -5), (-5, 0), (0, 0), (-2, 0)],
                    "ab bc cd da ae ce df fe"),
}

FORMULAS = {
    2: {"3.1": 1},
    3: {"3.1": 1, "4.1": -1, "4.2": 2},
    4: {"3.1": 1, "4.1": -1, "4.2": 5, "5.1": 1, "5.2": -1, "5.3": -2, "5.4": -3},
    5: {"3.1": 1, "4.1": -1, "4.2": 12, "5.1": 1, "5.3": -4, "5.4": -9,
        "6.1": -1, "6.2": 1, "6.3": -2, "6.4": -1, "6.5": 2, "6.6": 3,
        "6.8": 4, "6.9": -4, "6.10": 2, "6.11": 1, "6.12": -3, "6.13": 4,
        "6.14": 1, "6.16": -5, "6.18": -16, "6.19": 1},
}


def edge_key(vertices, edges):
    """Canonical edge array, only permuting among equal-degree vertices."""
    adjacency = {v: set() for v in vertices}
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    groups = {}
    for vertex in vertices:
        groups.setdefault(len(adjacency[vertex]), []).append(vertex)
    degree_sequence = tuple(d for d in sorted(groups) for _ in groups[d])
    indices = list(combinations(range(len(vertices)), 2))
    def encode(order):
        ordered = tuple(v for group in order for v in group)
        return sum(1 << i for i, (u, v) in enumerate(indices)
                   if ordered[v] in adjacency[ordered[u]])
    return degree_sequence, min(encode(order) for order in
                                product(*(permutations(groups[d]) for d in sorted(groups))))


def pattern_index():
    entries = {edge_key(range(len(points)), edges): label
               for label, (points, edges) in PATTERNS.items()}
    assert len(entries) == len(PATTERNS)
    return entries


def induced_counts(n, edges, index):
    counts = dict.fromkeys(PATTERNS, 0)
    degree_sequences = {key[0] for key in index}
    for size in range(3, min(n, 6) + 1):
        for subset in combinations(range(n), size):
            mask = set(subset)
            subedges = [(u, v) for u, v in edges if u in mask and v in mask]
            degrees = tuple(sorted(sum(v in e for e in subedges) for v in subset))
            if degrees in degree_sequences:
                label = index.get(edge_key(subset, subedges))
                if label:
                    counts[label] += 1
    return counts


def blocks(nodes, edges):
    """Return vertex blocks by recursively splitting at cut vertices."""
    if len(nodes) < 2:
        return
    neighbors = {v: set() for v in nodes}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)

    def components(vertices):
        unseen = set(vertices)
        while unseen:
            stack = [min(unseen)]
            unseen.remove(stack[0])
            component = set(stack)
            while stack:
                added = neighbors[stack.pop()] & unseen
                component.update(added)
                unseen.difference_update(added)
                stack.extend(added)
            yield component

    parts = list(components(nodes))
    if len(parts) == 1:
        for v in nodes:
            cut = list(components(set(nodes) - {v}))
            if len(cut) > 1:
                parts = [part | {v} for part in cut]
                break
        else:
            yield nodes, edges
            return
    for part in parts:
        yield from blocks(sorted(part), [(u, v) for u, v in edges if u in part and v in part])



def glue_at_triangle(base, insert):
    """Put the exterior triangular boundary of insert in a bounded face of base."""
    base_points, base_edges = base
    inset_points, inset_edges = insert
    target = next(f for f in faces_of(dict(enumerate(base_points)), base_edges)[1:]
                  if len(f) == 3)
    source = faces_of(dict(enumerate(inset_points)), inset_edges)[0]
    if len(source) != 3:
        raise ValueError("the insert needs a triangular outer face")
    p, q, r = (inset_points[v] for v in source)
    u, v, w = (base_points[i] for i in target)
    determinant = (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    points = list(base_points)
    labels = dict(zip(source, target))
    for i, (x, y) in enumerate(inset_points):
        if i not in labels:
            alpha = Fraction((x - p[0]) * (r[1] - p[1]) - (y - p[1]) * (r[0] - p[0]),
                             determinant)
            beta = Fraction((q[0] - p[0]) * (y - p[1]) - (q[1] - p[1]) * (x - p[0]),
                            determinant)
            if min(alpha, beta, 1 - alpha - beta) <= 0:
                raise ValueError("interior vertices must lie strictly inside the outer triangle")
            labels[i] = len(points)
            points.append(tuple(u[j] + alpha * (v[j] - u[j]) + beta * (w[j] - u[j])
                                for j in range(2)))
    edges = {tuple(sorted(edge)) for edge in base_edges}
    edges.update(tuple(sorted((labels[a], labels[b]))) for a, b in inset_edges)
    return points, sorted(edges)
