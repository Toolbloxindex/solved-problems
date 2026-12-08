"""Independent coefficient spot checks for the two three-edge-cut cases."""

from collections import Counter
from itertools import combinations, product
from random import Random


def cut_size(edges, side):
    return sum((u in side) != (v in side) for u, v in edges)


def connected(edges, vertices):
    pending = set(vertices)
    reached = {pending.pop()}
    while pending:
        added = {v for u, v in edges if u in reached and v in pending}
        added.update(u for u, v in edges if v in reached and u in pending)
        if not added:
            return False
        reached.update(added)
        pending.difference_update(added)
    return True


def classify(edges, degrees):
    n = len(degrees)
    vertices = set(range(n))
    odds = {v for v in vertices if degrees[v] % 2}
    if len(odds) != 6 or not connected(edges, vertices):
        return ()
    split = False
    singleton_only = True
    for size in range(1, n // 2 + 1):
        for subset in combinations(range(n), size):
            side = set(subset)
            boundary = cut_size(edges, side)
            if boundary < 3 or (boundary == 3 and size > 1):
                singleton_only = False
            if boundary == 3 and len(side & odds) == 3:
                split |= connected(edges, side) and connected(edges, vertices - side)
    neighbor = any(
        degrees[u] == 3 and degrees[v] in (3, 4)
        or degrees[v] == 3 and degrees[u] in (3, 4)
        for u, v in edges
    )
    return tuple(case for case, applies in [(1, split), (2, singleton_only and neighbor)] if applies)


def signed_coefficients(edges, target):
    """Expand one factor at a time, keeping scores bounded by the target."""
    scores = {(0,) * len(target): 1}
    for u, v in edges:
        next_scores = Counter()
        for score, coefficient in scores.items():
            for vertex, sign in ((u, 1), (v, -1)):
                if score[vertex] < target[vertex]:
                    updated = score[:vertex] + (score[vertex] + 1,) + score[vertex + 1:]
                    next_scores[updated] += sign * coefficient
        scores = {score: value for score, value in next_scores.items() if value}
    return scores.get(target, 0)


def check_graph(edges, n, counts):
    degrees = [0] * n
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1
    cases = classify(edges, degrees)
    if not cases:
        return
    target = tuple((degree - 1) // 2 for degree in degrees)
    assert any(signed_coefficients(retained, target)
               for retained in combinations(edges, sum(target))), (edges, cases, target)
    counts[cases] += 1
    if min(degrees) < 3:
        counts["low degree"] += 1


def check_array_boundary():
    rows = list(product((-1, 0, 1), repeat=2))
    zero = (0, 0)
    count = 0
    for first in product([row for row in rows if row != zero], repeat=3):
        for second in product(rows, repeat=3):
            if second == (zero,) * 3:
                continue
            assert any(
                first[i][a] * second[j][b] + first[j][a] * second[i][b]
                for i, j in combinations(range(3), 2)
                for a, b in product(range(2), repeat=2)
            ), (first, second)
            count += 1
    return count


def main():
    counts = Counter()
    possible = tuple(combinations(range(6), 2))
    for mask in range(1 << len(possible)):
        edges = tuple(edge for i, edge in enumerate(possible) if mask & (1 << i))
        check_graph(edges, 6, counts)
    print("All labelled 6-vertex hosts:", dict(counts))
    counts = Counter()
    rng = Random(62306)
    for n in (7, 8):
        possible = tuple(combinations(range(n), 2))
        for _ in range(400):
            mask = rng.getrandbits(len(possible))
            edges = tuple(edge for i, edge in enumerate(possible) if mask & (1 << i))
            check_graph(edges, n, counts)
    print("Seeded 7–8 vertex hosts:", dict(counts))
    # A K4 and a triangle with all three cut edges incident to vertex 0.
    edges = (*combinations(range(4), 2), *combinations(range(4, 7), 2),
             (0, 4), (0, 5), (0, 6))
    counts = Counter()
    check_graph(edges, 7, counts)
    assert counts == {(1,): 1}, counts
    print("Repeated-endpoint control at minimum degree 3: passed")
    print("Two-coordinate integer array pairs:", check_array_boundary())


if __name__ == "__main__":
    main()
