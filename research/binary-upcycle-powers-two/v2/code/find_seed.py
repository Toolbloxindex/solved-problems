#!/usr/bin/env python3
"""Find the order-8 seed by connected growth in contexts modulo complement."""
from collections import Counter, deque

from ccr_lift import complement, orbit_id, spanning_tree


N = 8
MASK = (1 << (N - 1)) - 1


def fold(context):
    return min(context, context ^ MASK)


def word(context):
    return format(context, "07b")


def colors(context):
    return frozenset(orbit_id(word(context) + bit, N) for bit in "01")


def signed_tree(vertices, neighbors):
    root = min(vertices)
    signs = {root: root}
    queue = deque([root])
    while queue:
        v = queue.popleft()
        for w, coordinate in neighbors[v]:
            if w in vertices and w not in signs:
                signs[w] = signs[v] ^ (1 << coordinate)
                queue.append(w)
    return {word(value) for value in signs.values()}


def main():
    pair = {v: colors(v) for v in range(1 << (N - 2))}
    pair = {v: c for v, c in pair.items() if len(c) == 2}
    neighbors = {}
    for v in pair:
        neighbors[v] = sorted(
            (fold(v ^ (1 << j)), j)
            for j in range(N - 1)
            if fold(v ^ (1 << j)) in pair
        )
    seen = set()
    sizes = Counter()
    complete = []

    def grow(vertices, covered):
        if vertices in seen:
            return
        seen.add(vertices)
        sizes[len(vertices)] += 1
        if len(vertices) == 8:
            complete.append(vertices)
            return
        for v in sorted(vertices):
            for w, _ in neighbors[v]:
                if not pair[w] & covered:
                    grow(vertices | {w}, covered | pair[w])

    for v, c in sorted(pair.items()):
        if "0" * N in c:
            grow(frozenset({v}), c)
    print(f"Connected disjoint selections by size {dict(sorted(sizes.items()))}")
    for vertices in sorted(complete, key=sorted):
        contexts = signed_tree(vertices, neighbors)
        if all(len({b[i] for b in contexts}) == 2 for i in range(N - 1)):
            assert all(complement(b) not in contexts for b in contexts)
            spanning_tree(contexts)
            print("Selected contexts", *sorted(contexts))
            return
    raise RuntimeError("no seed found")


if __name__ == "__main__":
    main()
