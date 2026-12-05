#!/usr/bin/env python3
"""Independent exact red-team checks for the Stage 9 theorems."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def extension_counts(order, edges):
    """Count total extensions and every directed pair in one ideal traversal."""
    predecessors = [0] * order
    for lower, upper in edges:
        predecessors[upper] |= 1 << lower
    full = (1 << order) - 1
    frontiers = [{0: 1}]
    transitions = []
    for _ in range(order):
        following = defaultdict(int)
        layer = {}
        for used, count in frontiers[-1].items():
            available = full ^ used
            choices = []
            while available:
                bit = available & -available
                available ^= bit
                vertex = bit.bit_length() - 1
                if predecessors[vertex] & ~used == 0:
                    choices.append((vertex, used | bit))
                    following[used | bit] += count
            layer[used] = choices
        transitions.append(layer)
        frontiers.append(following)
    pair = [[0] * order for _ in range(order)]
    suffix = {full: 1}
    for layer, forward in reversed(list(zip(transitions, frontiers))):
        preceding = {}
        for used, choices in layer.items():
            preceding[used] = sum(suffix[new_used] for _, new_used in choices)
            for vertex, new_used in choices:
                count = forward[used] * suffix[new_used]
                unplaced = full ^ new_used
                while unplaced:
                    bit = unplaced & -unplaced
                    unplaced ^= bit
                    pair[vertex][bit.bit_length() - 1] += count
        suffix = preceding
    total = frontiers[-1][full]
    assert suffix[0] == total
    assert all(pair[a][b] + pair[b][a] == total for a, b in combinations(range(order), 2))
    return total, pair


def chamber_rows(inward, outward):
    """Split outgoing leaves at the join and count the chambers below it."""
    n = len(inward)
    outward_ranks = [i for i, enabled in enumerate(outward) if enabled]
    degree = len(outward_ranks)
    skeleton = [(i, i + 1) for i in range(n - 1)]
    first_leaf = n + 1  # Vertex n is the independent uniform marker w/h.
    for i, enabled in enumerate(inward):
        if enabled:
            skeleton.append((first_leaf, i))
            first_leaf += 1
    rows = []
    for size in range(degree + 1):
        chamber_count = [0] * (n + 2)
        for early in combinations(outward_ranks, size):
            edges = skeleton + [(rank, first_leaf + j) for j, rank in enumerate(early)]
            total, pair = extension_counts(first_leaf + size, edges)
            chamber_count[-1] += total
            for rank in range(n):
                chamber_count[rank + 1] += pair[n][rank]
        # Late leaves are unconstrained above the join. Normalize h^size(1-h)^(d-size)
        # to a Bernstein basis term and divide the early cube into order chambers.
        divisor = comb(degree, size) * factorial(first_leaf + size)
        rows.append([Fraction(count, divisor) for count in chamber_count])
    return rows


def positive_separator(vectors):
    """Check alpha+beta=1 at endpoints, roots, and one sample per cell."""
    points = {Fraction(0), Fraction(1)}
    for left, right in vectors:
        if left != right:
            root = right / (right - left)
            if 0 < root < 1:
                points.add(root)
    ordered = sorted(points)
    points.update((a + b) / 2 for a, b in zip(ordered, ordered[1:]))
    for alpha in sorted(points):
        values = [alpha * left + (1 - alpha) * right for left, right in vectors]
        if min(values) >= 0 and max(values) > 0:
            return True
    return False


def check_short_stems():
    print('stem ranks,ordinary patterns,separators,exceptional patterns')
    for n in range(1, 6):
        ordinary = certificates = exceptional = 0
        for inward, outward in product(list(product((0, 1), repeat=n)), repeat=2):
            if not any(outward):
                continue
            if inward == (0, 1):
                # Explicit strict bounds for 1-E[z] with density 1 or 1-hz.
                for h in (Fraction(1, 1000), Fraction(1, 2), Fraction(999, 1000)):
                    mean = (Fraction(1, 2) - h * outward[0] / 3) / (1 - h * outward[0] / 2)
                    assert Fraction(1, 3) < 1 - mean < Fraction(2, 3)
                exceptional += 1
                continue
            ordinary += 1
            rows = chamber_rows(inward, outward)
            for rank in range(n + 1):
                vectors = [(3 * row[rank] - row[-1], 2 * row[-1] - 3 * row[rank + 1]) for row in rows]
                assert positive_separator(vectors), (inward, outward, rank)
                certificates += 1
        assert ordinary + exceptional == (2 ** n) * (2 ** n - 1)
        print(n, ordinary, certificates, exceptional, sep=',')


def compositions(total, slots):
    if slots == 1:
        yield (total,)
        return
    for head in range(total + 1):
        for tail in compositions(total - head, slots - 1):
            yield (head,) + tail


def tree_key(order, edges):
    neighbors = [[] for _ in range(order)]
    for a, b in edges:
        neighbors[a].append(('+', b))
        neighbors[b].append(('-', a))

    def rooted(vertex, parent):
        children = sorted(direction + rooted(child, vertex) for direction, child in neighbors[vertex]
                          if child != parent)
        return '(' + ''.join(children) + ')'

    return min(rooted(root, -1) for root in range(order))


def tree_types(order):
    representatives = {}
    for spine in range(1, order + 1):
        for leaves in compositions(order - spine, 2 * spine):
            edges = [(i, i + 1) for i in range(spine - 1)]
            leaf = spine
            for i, count in enumerate(leaves):
                for _ in range(count):
                    rank = i // 2
                    edges.append((leaf, rank) if i % 2 == 0 else (rank, leaf))
                    leaf += 1
            representatives.setdefault(tree_key(order, edges), edges)
    return representatives


def forest_components(types, order, start=0):
    if order == 0:
        yield ()
        return
    for i in range(start, len(types)):
        size = types[i][0]
        if size > order:
            break
        for rest in forest_components(types, order - size, i):
            yield (types[i],) + rest


def equality_keys(order):
    if order == 3:
        return {(tree_key(1, []), tree_key(2, [(0, 1)]))}
    if order < 4:
        return set()
    end = [(0, 1), (1, 3), (2, 3)]
    tail = end + [(i, i + 1) for i in range(3, order - 1)]
    keys = {(tree_key(order, tail),), (tree_key(order, [(b, a) for a, b in tail]),)}
    if order >= 7:
        two_ends = end + [(i, i + 1) for i in range(3, order - 4)]
        two_ends += [(order - 4, order - 3), (order - 4, order - 1), (order - 3, order - 2)]
        keys.add((tree_key(order, two_ends),))
    return keys


def check_forests(limit):
    types = []
    print('forest order,connected types,all forest types,chains,equalities,strict cases')
    for order in range(1, limit + 1):
        trees = tree_types(order)
        types.extend((order, key, edges) for key, edges in sorted(trees.items()))
        counts = defaultdict(int)
        expected = equality_keys(order)
        seen_equalities = set()
        for components in forest_components(types, order):
            edges = []
            offset = 0
            for size, _, component in components:
                edges.extend((a + offset, b + offset) for a, b in component)
                offset += size
            total, pairs = extension_counts(order, edges)
            minor = max((min(pairs[a][b], pairs[b][a]) for a, b in combinations(range(order), 2)), default=0)
            signature = tuple(key for _, key, _ in components)
            if total == 1:
                counts['chain'] += 1
            elif 3 * minor == total:
                counts['equal'] += 1
                seen_equalities.add(signature)
            else:
                assert 3 * minor > total, (order, edges, total, minor)
                counts['strict'] += 1
        assert seen_equalities == expected, (order, seen_equalities, expected)
        print(order, len(trees), sum(counts.values()), counts['chain'], counts['equal'], counts['strict'], sep=',')


def check_long_bound():
    c = [Fraction(1)]
    for i in range(1, 7):
        c.append(c[-1] * Fraction(2 * i, 2 * i + 1))
    bounds = [1 / (1 / c[j] + 1 / c[6 - j] - 1) for j in range(1, 6)]
    assert c[6] == Fraction(1024, 3003)
    assert max(bounds) == Fraction(256, 821)
    assert (1 - max(bounds)) / 2 == Fraction(565, 1642) > Fraction(1, 3)
    print('n=6 conditional gap bounds:', ', '.join(map(str, bounds)))


def shuffle_atoms(m, k, rank):
    return [comb(rank + s, rank) * comb(m + k - 1 - rank - s, m - 1 - rank)
            for s in range(k + 1)]


def block_rank_weights(size, start=0):
    """Use integer weights with denominator three for every label."""
    if size == 0:
        yield ()
        return
    for suffix in block_rank_weights(size - 1, start + 1):
        yield (((start, 3),),) + suffix
    if size >= 3:
        triple = (((start, 2), (start + 1, 1)),
                  ((start, 1), (start + 1, 1), (start + 2, 1)),
                  ((start + 1, 1), (start + 2, 2)))
        for suffix in block_rank_weights(size - 3, start + 3):
            yield triple + suffix


def check_parallel_repair():
    """Finite arithmetic for the weaker strictness bound in the source repair."""
    finite_pairs = 0
    thresholds = (5, 9, 13, 7, 8, 9, 8, 9)
    for m in range(1, 81):
        k = thresholds[m - 1] if m <= len(thresholds) else m
        center = (m - 1) // 2
        ranks = (0,) if m <= 2 else (1, 2) if m <= 4 else range(center - 1, center + 2)
        total_shuffles = comb(m + k, m)
        for rank in ranks:
            atoms = shuffle_atoms(m, k, rank)
            assert sum(atoms) == total_shuffles and 5 * max(atoms) < total_shuffles
        for small_k in range(m, k):
            if (m, small_k) == (1, 2):
                continue  # Exactly T.
            denominator = 9 * comb(m + small_k, m)
            cumulative = []
            for rank in range(m):
                running = 0
                row = []
                for atom in shuffle_atoms(m, small_k, rank):
                    running += atom
                    row.append(running)
                cumulative.append(row)
            for left, right in product(block_rank_weights(m), block_rank_weights(small_k)):
                def numerator(a, b):
                    return sum(i * j * cumulative[r][s] for r, i in a for s, j in b)

                assert any(denominator < 3 * numerator(a, b) < 2 * denominator
                           for a, b in product(left, right)), (m, small_k, left, right)
                finite_pairs += 1
    print('series-parallel dependency repair: 80 atom cutoffs,', finite_pairs, 'exact composition pairs')


def stem_fixture(n, inward, outward, exterior):
    join, w = n, n + 1
    edges = [(i, i + 1) for i in range(n)] + [(w, join)]
    incoming, outgoing = {}, {}
    order = n + 2
    for rank in range(n):
        if rank in inward:
            incoming[rank] = order
            edges.append((order, rank))
            order += 1
        if rank in outward:
            outgoing[rank] = order
            edges.append((rank, order))
            order += 1
    labels = [join] + list(range(order, order + max((max(edge) for edge in exterior), default=0)))
    edges.extend((labels[a], labels[b]) for a, b in exterior)
    return max(labels[-1] + 1, order), edges, incoming, outgoing


def check_large_fixtures():
    total, pairs = extension_counts(4, [(0, 1), (1, 2), (3, 2)])
    assert 3 * max(min(pairs[a][b], pairs[b][a]) for a, b in combinations(range(4), 2)) == total
    print('negative control without any outgoing leaf: order 4, balance 1/3')
    specs = [
        (5, {0, 2, 4}, {0, 1, 3, 4}, [(1, 0), (0, 2), (3, 2)], (87382440, 3, 47369232)),
        (6, set(), set(range(6)), [(0, 1), (0, 2), (1, 3), (2, 3)], (12651030, 4, 6038550)),
        (7, {0, 1, 5, 6}, {0, 2, 5, 6}, [], (3266328, 4, 1731244)),
        (10, {2, 5, 8}, {0, 3, 6, 9}, [], (8550498, 5, 3980064)),
    ]
    for n, inward, outward, exterior, expected in specs:
        order, edges, incoming, outgoing = stem_fixture(n, inward, outward, exterior)
        total, pairs = extension_counts(order, edges)
        w = n + 1
        rank = min(range(n), key=lambda r: abs(2 * pairs[w][r] - total))
        result = total, rank + 1, pairs[w][rank]
        assert result == expected and total < 3 * pairs[w][rank] < 2 * total
        if n >= 6:
            assert 1642 * min(pairs[w][rank], pairs[rank][w]) >= 565 * total
        print('fixture order, extensions, witness rank, witness count:', order, *result)
    splits = {a for a in range(order) if sum(u == a for u, _ in edges) > 1}
    joins = {b for b in range(order) if sum(v == b for _, v in edges) > 1}
    assert sum(a != b and pairs[a][b] == total for a, b in product(splits, joins)) == 10
    assert all(0 < pairs[a][b] < total for a, b in combinations(outgoing.values(), 2))
    six = {0, outgoing[0], incoming[2], outgoing[3], n, w}
    for size in range(2, 6):
        for block in combinations(six, size):
            assert any(len({(pairs[a][b] == total, pairs[b][a] == total) for b in block}) > 1
                       for a in six.difference(block))
    print('order-19 fixture: 10 strict split-join pairs, antichain of size 4, prime six-label restriction')


if __name__ == '__main__':
    check_long_bound()
    check_short_stems()
    check_forests(8)
    check_large_fixtures()
    check_parallel_repair()
