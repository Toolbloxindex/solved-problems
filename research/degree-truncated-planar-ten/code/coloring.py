"""Small exact list-coloring and plane-embedding checks (standard library)."""

from collections import Counter
from itertools import combinations


def adjacency(lists, edges):
    graph = {v: set() for v in lists}
    for v, w in edges:
        assert v != w and w not in graph[v]
        graph[v].add(w)
        graph[w].add(v)
    return graph


def color(graph, lists, forbidden=(), stats=None):
    """MRV branching with forward checking. Binary restrictions are (v,a,w,b)."""
    blocks = {}
    for v, a, w, b in forbidden:
        blocks.setdefault((v, a), []).append((w, b))
        blocks.setdefault((w, b), []).append((v, a))

    def search(domains):
        if stats is not None:
            stats[0] += 1
        if not domains:
            return {}
        v = min(domains, key=lambda x: (len(domains[x]), -len(graph[x]), x))
        for a in sorted(domains[v]):
            remaining = domains.copy()
            del remaining[v]
            for w in graph[v] & remaining.keys():
                remaining[w] = remaining[w] - {a}
            for w, b in blocks.get((v, a), ()):
                if w in remaining:
                    remaining[w] = remaining[w] - {b}
            if all(remaining.values()):
                witness = search(remaining)
                if witness is not None:
                    witness[v] = a
                    return witness
        return None

    return search({v: frozenset(values) for v, values in lists.items()})


def direct_color(graph, lists):
    """Independent fixed-order search, for small residual components."""
    order = sorted(graph, key=lambda v: (len(lists[v]), -len(graph[v]), v))
    assigned = {}

    def visit(i):
        if i == len(order):
            return True
        v = order[i]
        for a in sorted(lists[v]):
            if all(assigned.get(w) != a for w in graph[v]):
                assigned[v] = a
                if visit(i + 1):
                    return True
                del assigned[v]
        return False

    return visit(0)


def valid_coloring(graph, lists, witness):
    return (
        witness is not None
        and witness.keys() == lists.keys()
        and all(a in lists[v] for v, a in witness.items())
        and all(witness[v] != witness[w] for v in graph for w in graph[v])
    )


def connected(graph, removed=()):
    remaining = set(graph).difference(removed)
    if not remaining:
        return False
    stack = [remaining.pop()]
    while stack:
        neighbors = graph[stack.pop()] & remaining
        remaining.difference_update(neighbors)
        stack.extend(neighbors)
    return not remaining


def connectivity_checks(graph):
    assert len(graph) >= 4
    for size in range(3):
        for removed in combinations(graph, size):
            assert connected(graph, removed), removed
    n = len(graph)
    return 1 + n + n * (n - 1) // 2


def plane_embedding(graph, faces):
    """Oriented face gluing: exactly two opposite darts per edge and one link per vertex."""
    darts = Counter()
    links = {v: {} for v in graph}
    for face in faces:
        assert len(face) >= 3 and len(face) == len(set(face))
        for i, v in enumerate(face):
            previous, following = face[i - 1], face[(i + 1) % len(face)]
            darts[v, following] += 1
            assert previous not in links[v]
            links[v][previous] = following
    assert darts == Counter((v, w) for v in graph for w in graph[v])
    for v, neighbors in graph.items():
        start = next(iter(neighbors))
        seen = set()
        cursor = start
        while cursor not in seen:
            seen.add(cursor)
            cursor = links[v][cursor]
        assert cursor == start and seen == neighbors
    assert connected(graph) and len(graph) - len(darts) // 2 + len(faces) == 2


def edge(v, w):
    return tuple(sorted((v, w)))


def face_edges(faces):
    return {edge(v, face[i - 1]) for face in faces for i, v in enumerate(face)}
