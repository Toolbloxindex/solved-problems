#!/usr/bin/env python3
"""Independent Stage 5 spot tests by reverse topological enumeration."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def edges(spec):
    return tuple(tuple(edge) for edge in spec.split())


def orders(covers):
    successors = {vertex: set() for edge in covers for vertex in edge}
    for lower, upper in covers:
        successors[lower].add(upper)

    def descend(unplaced, reversed_order):
        if not unplaced:
            yield reversed_order[::-1]
        for vertex in sorted(unplaced):
            if successors[vertex].isdisjoint(unplaced):
                yield from descend(unplaced - {vertex}, reversed_order + (vertex,))

    return descend(successors.keys(), ())


def measure(covers, ratios=()):
    pair_counts = Counter()
    rank_counts = [Counter() for _ in ratios]
    total = 0
    for order in orders(covers):
        total += 1
        pair_counts.update(combinations(order, 2))
        if ratios:
            ranks = {vertex: rank for rank, vertex in enumerate(order, 1)}
            for (lower, upper), counts in zip(ratios, rank_counts):
                counts[ranks[lower], ranks[upper]] += 1
    balance = Fraction(max(min(count, pair_counts[y, x])
                           for (x, y), count in pair_counts.items()), total)
    moments = [sum(Fraction(i * count, j * total) for (i, j), count in counts.items())
               for counts in rank_counts]
    return total, balance, pair_counts, moments


def terminal():
    # Two distinct terminal joins J,K. Their respective feeding minima a,b
    # have a two-rank prefix, followed by terminal T blocks on both sides.
    covers = edges('aJ bK sJ sK Ju Jv uw Kx Ky xz')
    total, balance, counts, _ = measure(covers)
    assert balance > Fraction(1, 3) and counts['a', 'b'] * 2 == total
    profiles = {}
    for order in orders(covers):
        own_order = tuple(vertex for vertex in order if vertex in 'uwv')
        slot = sum(order.index(vertex) < order.index('b') for vertex in 'aJuwv')
        profiles.setdefault(own_order, Counter())[slot] += 1
    assert len(profiles) == 3
    profile = next(iter(profiles.values()))
    assert all(other == profile for other in profiles.values())
    assert profile[0] > profile[1] >= profile[2] >= profile[3] >= profile[4] >= profile[5]
    assert 3 * profile[0] == counts['b', 'a']
    assert counts['b', 'u'] == 3 * (profile[0] + profile[1] + profile[2]) + profile[3]
    assert counts['b', 'w'] == 3 * sum(profile[i] for i in range(4)) + 2 * profile[4]
    print('fed joins, both terminal T: total, balance, per-order slots',
          total, balance, [profile[i] for i in range(6)])


def serial():
    cases = (
        ('one-edge distances', 'st tz lt wz su', ('tz', 'st')),
        ('two-edge last distance', 'st ti iz lt wz su', ('tz', 'st')),
        ('three-edge last distance', 'st ti ij jz lt wz su', ('tz', 'st')),
        ('one interior before first join', 'si it tz lt wz su', ('tz', 'iz', 'st')),
        ('one incoming point at split', 'as st tz lt wz su', ('tz', 'st')),
        ('inward T at first join', 'st tz lt wz su hk kt', ('kz', 'tz')),
        ('inward T at last join', 'st tz lt wz su hk kz', ()),
        ('three serial joins', 'st ti iz lt mi wz su', ('tz', 'iz', 'st')),
        ('initial T at split and terminal T at side', 'as bs ca st tz lt wz su ux uv xy', ('tz', 'st', 'as')),
    )
    # Inward T consists of c<a and b isolated, all below s via a or b.
    for name, spec, comparisons in cases:
        covers = edges(spec)
        ratios = tuple(tuple(pair) for pair in comparisons)
        total, balance, pairs, moments = measure(covers, ratios)
        assert balance > Fraction(1, 3)
        for (lower, upper), moment in zip(ratios, moments):
            free_leaf = {'z': 'w', 't': 'l', 's': None}[upper]
            if free_leaf is not None:
                assert moment == Fraction(pairs[free_leaf, lower], total)
        if name == 'one-edge distances':
            assert moments[0] > Fraction(2, 3)
        if name in {'two-edge last distance', 'three-edge last distance'}:
            distance = 2 if name.startswith('two') else 3
            assert moments[0] < Fraction(3, 3 + distance)
        if name == 'one interior before first join':
            assert moments[0] / 2 < moments[1] < moments[0]
        if name == 'one incoming point at split':
            assert moments[1] < Fraction(2, 3)
        if name == 'inward T at first join':
            assert moments[0] == Fraction(2, 3) * moments[1]
        if name == 'three serial joins':
            assert moments[0] < moments[1]
        print(name, '|', total, balance, 'moments', ','.join(map(str, moments)))


def inherited():
    # Stage 4 certificate inputs, independently assembled from named vertices.
    rows = (
        ((0, 1, 1, 0), (1, 3), 11, 7), ((0, 1, 1, 1), (2, 3), 14, 6),
        ((0, 1, 4, 0), (0, 4), 255, 129), ((0, 1, 4, 1), (3, 7), 300, 150),
        ((0, 1, 4, 2), (0, 4), 345, 167), ((0, 4, 1, 0), (2, 5), 255, 126),
        ((0, 4, 4, 0), (3, 9), 16641, 8907), ((1, 1, 1, 0), (0, 5), 14, 8),
        ((1, 1, 1, 1), (0, 5), 18, 10), ((1, 4, 1, 0), (4, 8), 300, 150),
        ((2, 4, 1, 0), (2, 7), 345, 178),
    )
    for (a, u, l, d), pair, expected_total, expected_count in rows:
        start = 3 + a
        finish = start + u
        gutter = finish + l
        covers = [(0, 1), (1, 2), (0, start)]
        if u == 4:
            covers.extend(((start, start + 1), (start, start + 3), (start + 1, start + 2)))
        if l == 1:
            covers.append((finish, 2))
        else:
            covers.extend(((finish, finish + 1), (finish + 1, finish + 3),
                           (finish + 2, finish + 3), (finish + 3, 2)))
        lower_chain = [*range(3, start), 0]
        upper_chain = [2, *range(gutter, gutter + d)]
        covers.extend(zip(lower_chain, lower_chain[1:]))
        covers.extend(zip(upper_chain, upper_chain[1:]))
        total, balance, counts, _ = measure(covers)
        assert (total, counts[pair]) == (expected_total, expected_count)
        assert total < 3 * counts[pair] < 2 * total
    print('Stage 4 inherited residuals independently reproduced:', len(rows))


if __name__ == '__main__':
    terminal()
    serial()
    inherited()
