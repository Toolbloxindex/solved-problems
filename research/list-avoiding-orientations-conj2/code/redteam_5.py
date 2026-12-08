"""Independent direct signed-Eulerian-subset checks for the Stage 5 review."""
from itertools import combinations, product


def signed_counts(n, arcs):
    size = 1 << len(arcs)
    counts = [0] * size
    for mask in range(size):
        balance = [0] * n
        for bit, (tail, head) in enumerate(arcs):
            if mask & (1 << bit):
                balance[tail] += 1
                balance[head] -= 1
        if not any(balance):
            counts[mask] = (-1) ** mask.bit_count()
    for bit in range(len(arcs)):
        for mask in range(size):
            if mask & (1 << bit):
                counts[mask] += counts[mask ^ (1 << bit)]
    full = size - 1
    minimum = min((full ^ remain).bit_count() for remain, c in enumerate(counts) if c)
    return [
        tuple(arc for bit, arc in enumerate(arcs) if not remain & (1 << bit))
        for remain, c in enumerate(counts)
        if c and (full ^ remain).bit_count() == minimum
    ]


def separates(n, forest, roots):
    labels = list(range(n))
    for u, v in forest:
        old, new = labels[u], labels[v]
        labels = [new if label == old else label for label in labels]
    return len({labels[v] for v in roots}) == len(roots)


def check_prism_and_matchings():
    triangles = ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3))
    matching = ((0, 3), (1, 4), (2, 5))
    checked = failures = 0
    for direction in product((False, True), repeat=9):
        arcs = tuple(edge[::-1] if flip else edge for edge, flip in zip(
            triangles + matching, direction
        ))
        out = [sum(tail == v for tail, _ in arcs) for v in range(6)]
        if any(degree not in (1, 2) for degree in out):
            continue
        low = {v for v in range(6) if out[v] == 1}
        high = set(range(6)) - low
        deletions = signed_counts(6, arcs)
        k = len(deletions[0])
        if k <= 2:
            checked += 1
            if any(separates(6, d, group) for d in deletions for group in (low, high)):
                continue
            assert k == 2
            expected = {
                frozenset((e, f))
                for e in arcs if set(e) <= low
                for f in arcs if set(f) <= high
            }
            assert len(expected) == 9
            assert {frozenset(d) for d in deletions} == expected
            failures += 1
    assert failures
    print(f"Prism balanced orientations at deletion size <=2: {checked}; "
          f"both triples fail in {failures}, each with exactly nine prescribed pairs")


def main():
    edges = tuple(combinations(range(5), 2))
    nonzero_minimum = 0
    for directions in product((0, 1, 2), repeat=len(edges)):
        arcs = tuple(e if d == 1 else e[::-1] for e, d in zip(edges, directions) if d)
        deletions = signed_counts(5, arcs)
        nonzero_minimum += bool(deletions[0])
        forests = [d for d in deletions if all(
            separates(5, d[:i], edge) for i, edge in enumerate(d)
        )]
        assert all(any(separates(5, d, roots) for d in forests) for roots in edges)
    print(f"Two-root lemma: {3**len(edges)} oriented hosts including isolated vertices; "
          f"{nonzero_minimum} required a deletion")
    check_prism_and_matchings()


if __name__ == "__main__":
    main()
