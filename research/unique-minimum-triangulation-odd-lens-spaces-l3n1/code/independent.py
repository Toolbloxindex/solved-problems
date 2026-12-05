#!/usr/bin/env python3
"""Independent finite checks of charge slack, octahedra and expanded trees."""

from collections import Counter
from itertools import combinations, permutations, product


def charge_checks():
    # Weight alone allows three type-2 corners at degree four. These cannot
    # occur on a cyclic link: each type-2 corner changes zero/nonzero status.
    weight_only = [(a, b, d) for a, b, d in product(range(5), repeat=3)
                   if a + b + d == 4 and 3 * a + 5 * b + 6 * d == 18]
    assert weight_only == [(1, 3, 0), (2, 0, 2)]
    print('Degree-four weight solutions (a,b,d), before link parity:', weight_only)

    # The table indexes the unordered pair of successive link values. The
    # integers are the weights in sixths, with both central endpoints zero.
    weights = {(0, 0): 4, (0, 1): 5, (0, 2): 5,
               (1, 1): 3, (1, 2): 6, (2, 2): 3}
    examined = Counter()
    for degree in range(4, 10):
        for link in product(range(3), repeat=degree):
            word = tuple(weights[tuple(sorted(pair))]
                         for pair in zip(link, link[1:] + link[:1]))
            assert word.count(5) % 2 == 0
            diagonals = degree == 4 and (link[::2][0] != link[::2][1]
                                          or link[1::2][0] != link[1::2][1])
            if 4 not in word and word.count(3) != degree and sum(word) == 18:
                assert degree == 4 and sorted(word) == [3, 3, 6, 6] and diagonals
                examined['outside exact, abstract'] += 1
            blocks = sum(left != 4 and right == 4
                         for left, right in zip(word, word[1:] + word[:1]))
            if blocks != 1 or 6 not in word:
                continue
            b = word.count(4)
            remainder = sum(word) - 4 * b - 10
            charge = {1: 6, 2: 3}.get(b, 0)
            assert remainder >= charge
            if remainder == charge:
                assert b == 1 and degree == 4
                assert diagonals and sum(link[i] != link[i + 2] for i in (0, 1)) == 2
                examined['inside exact with type 4, abstract'] += 1
            else:
                examined['inside strictly above charge with type 4'] += 1

    for multiplicity in range(2, 10):
        assert 18 * (multiplicity - 1) > 6 * multiplicity
    print('Local charge cases', dict(examined))

    # Any face gluing carrying one zero edge of a repeated type-1
    # tetrahedron to the other would have to swap the two colours.
    colours = (0, 0, 1, 1)
    maps = 0
    for left, right in product((0, 1), (2, 3)):
        a = tuple(i for i in range(4) if i != left)
        b = tuple(i for i in range(4) if i != right)
        for perm in permutations(b):
            if {perm[a.index(i)] for i in (2, 3)} != {0, 1}:
                continue
            assert len({(colours[j] - colours[i]) % 3 for i, j in zip(a, perm)}) > 1
            maps += 1
    assert maps == 8
    print('Forbidden adjacent repeated-tetrahedron face maps', maps)


def octahedron_check():
    axes = [(0, 1), (2, 3), (4, 5)]
    boundary = {tuple(sorted(face)) for face in product(*axes)}
    for i, axis in enumerate(axes):
        others = [pair for j, pair in enumerate(axes) if i != j]
        cells = [tuple(sorted(axis + corners)) for corners in product(*others)]
        faces = Counter(face for cell in cells for face in combinations(cell, 3))
        edges = {edge for cell in cells for edge in combinations(cell, 2)}
        assert {face for face, count in faces.items() if count == 1} == boundary
        assert edges - {edge for face in boundary for edge in combinations(face, 2)} == {axis}
        assert sum(count == 2 for count in faces.values()) == 4
    print('Three octahedral axes give the identical labeled boundary and one interior edge')


def tree_from_prufer(n, sequence):
    neighbors = [set() for _ in range(n)]
    degree = [1 + sequence.count(v) for v in range(n)]
    for v in sequence:
        leaf = degree.index(1)
        neighbors[leaf].add(v)
        neighbors[v].add(leaf)
        degree[leaf] -= 1
        degree[v] -= 1
    a, b = [v for v, d in enumerate(degree) if d == 1]
    neighbors[a].add(b)
    neighbors[b].add(a)
    return neighbors


def expanded_edges(neighbors, orders):
    edges = Counter()
    for v, ports in enumerate(orders):
        for x, y in zip(ports, ports[1:] + ports[:1]):
            edges[tuple(sorted(((v, x), (v, y))))] += 1
    for v, adjacent in enumerate(neighbors):
        for w in adjacent:
            connector = (-1 - min(v, w), -1 - max(v, w))
            edges[tuple(sorted(((v, w), connector)))] = 2
    return edges


def tree_check():
    paths = branches = orders_checked = 0
    for n in range(2, 8):
        for sequence in product(range(n), repeat=n - 2):
            neighbors = tree_from_prufer(n, sequence)
            order = [sorted(adjacent) for adjacent in neighbors]
            if all(len(adjacent) < 3 for adjacent in neighbors):
                paths += 1
                edges = expanded_edges(neighbors, order)
                loops = {x for (x, y), count in edges.items() if x == y and count == 1}
                assert len(loops) == 2
                assert all(count == 2 for (x, y), count in edges.items() if x != y)
                assert len(edges) - len(loops) == 3 * (n - 1) - 1
                continue

            branches += 1
            arms = {}
            for root, adjacent in enumerate(neighbors):
                if len(adjacent) < 3:
                    continue
                for neighbor in adjacent:
                    prev, node = root, neighbor
                    arm = [(root, neighbor)]
                    while len(neighbors[node]) == 2:
                        successor, = neighbors[node] - {prev}
                        arm.extend([(-1 - min(prev, node), -1 - max(prev, node)),
                                    (node, prev), (node, successor)])
                        prev, node = node, successor
                    if len(neighbors[node]) == 1:
                        arm.extend([(-1 - min(prev, node), -1 - max(prev, node)), (node, prev)])
                        arms[root, neighbor] = arm
            root = next(v for v, adjacent in enumerate(neighbors) if len(adjacent) >= 3
                        and sum((v, w) in arms for w in adjacent) >= len(adjacent) - 1)
            for rest in permutations(order[root][1:]):
                ports = order[root][:1] + list(rest)
                orders = order[:]
                orders[root] = ports
                left, right = next((x, y) for x, y in zip(ports, ports[1:] + ports[:1])
                                   if (root, x) in arms and (root, y) in arms)
                a, b = arms[root, left], arms[root, right]
                edges = expanded_edges(neighbors, orders)
                assert set(a).isdisjoint(b) and edges[tuple(sorted((a[0], b[0])))] == 1
                for arm in (a, b):
                    assert len(arm) == len(set(arm)) and edges[(arm[-1], arm[-1])] == 1
                    assert all(edges[tuple(sorted(pair))] == 2 for pair in zip(arm, arm[1:]))
                orders_checked += 1
    print('Labeled trees with 2–7 vertices:', paths, 'paths and', branches, 'branching')
    print('Outermost branch cyclic orders with Burton (iii) subgraph:', orders_checked)


if __name__ == '__main__':
    charge_checks()
    octahedron_check()
    tree_check()
