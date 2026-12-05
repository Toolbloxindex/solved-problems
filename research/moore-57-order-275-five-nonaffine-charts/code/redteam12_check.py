#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent checks of the stage-12 derivative, chart and orbit reductions."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path


def histogram(word):
    return tuple(word.count(a) for a in range(5))


def check_central():
    profiles = defaultdict(set)
    for chart in product(range(5), repeat=5):
        if chart[0]:
            continue
        first = tuple((chart[(s + 1) % 5] - chart[s]) % 5 for s in range(5))
        if len(set(first)) == 1:
            continue
        scaled_second = tuple(3 * (chart[(s + 2) % 5] - chart[s]) % 5 for s in range(5))
        profiles[histogram(first), histogram(scaled_second)].add(
            min(first[s:] + first[:s] for s in range(5))
        )
    assert len(profiles) == 71
    stored = [json.loads(line) for line in Path('data/stage12/center.jsonl').read_text().splitlines()]
    expected = {
        (tuple(sorted(tuple(p) for p in row['pairs'])), tuple(row['affine_slope_multiplicities']))
        for row in stored if 'pairs' in row
    }
    for count in range(1, 5):
        accepted = set()
        for selection in combinations_with_replacement(sorted(profiles), count):
            left = tuple(map(sum, zip(*(a for a, _ in selection))))
            if any(value not in (0, 5, 10) for value in left):
                continue
            right = tuple(map(sum, zip(*(b for _, b in selection))))
            if left != right:
                continue
            pairs = tuple(a + b for a, b in selection)
            affine = tuple((10 - value) // 5 for value in left)
            assert tuple(sorted(affine)) == (1, 1, 1, 1, 2)
            assert all(len(profiles[profile]) == 1 for profile in selection)
            accepted.add((pairs, affine))
        assert accepted == (expected if count == 4 else set())
        print(f'{count} nonaffine charts: {len(accepted)} central profiles')


def check_charts():
    universe = frozenset(range(1, 11))
    types = ((2, 1), (2, -1), (3, 1), (3, -1), (4, 1), (4, -1))
    expected = {
        ((2, -1), (2, 1)), ((2, -1), (3, -1)), ((2, 1), (3, 1)),
        ((3, -1), (3, 1)), ((4, -1), (4, 1)),
    }
    for mu in (3, 4, 5, 9):
        def sets(chart):
            return tuple(frozenset(pow(mu, -s, 11) * (chart[(s + d) % 5] - chart[s]) % 11
                                    for s in range(5)) for d in (1, 2))

        hist = defaultdict(set)
        for increments in product(range(11), repeat=4):
            values = [0]
            for increment in increments:
                values.append((values[-1] + increment) % 11)
            key = sets(values)
            if all(len(side) == 5 and side <= universe for side in key):
                hist[key].add(tuple(values))
        viable = set()
        ordered = 0
        for key, values in hist.items():
            other = hist.get(tuple(universe - side for side in key), ())
            if other:
                viable.update(values)
                ordered += len(values) * len(other)
        assert viable == {
            tuple(coefficient * (pow(mu, e*s, 11) - 1) % 11 for s in range(5))
            for e in (2, 3, 4) for coefficient in universe
        }
        reduced = {(e, sign): sets([sign * pow(mu, e*s, 11) for s in range(5)])
                   for e, sign in types}
        assert {tuple(sorted((a, b))) for a, b in combinations(types, 2)
                if all(x | y == universe for x, y in zip(reduced[a], reduced[b]))} == expected
        for e, sign in types:
            allowed = []
            for u in range(11):
                hits = {pow(mu, -s, 11) * (u + sign * pow(mu, e*s, 11)) % 11 for s in range(5)}
                if len(hits) == 5 and 0 not in hits:
                    allowed.append(u)
            assert allowed == [0]
        assert (len(hist), len(viable), ordered) == (54, 30, 250)
        print(f'mu={mu}: 54 K difference keys, 30 viable charts, 250 ordered pairs, own-slope u=0')


def check_moments():
    directions = [(0,) * i + (1,) + tail for i in range(4)
                  for tail in product(range(11), repeat=3-i)]

    @cache
    def zero_mask(row):
        return sum(1 << i for i, vector in enumerate(directions)
                   if sum(a*b for a, b in zip(row, vector)) % 11 == 0)

    expected = {tuple(map(int, row.split()[:3])) + (row.split()[3],) +
                tuple(map(int, row.split()[4:]))
                for row in Path('data/stage12/moments.txt').read_text().splitlines()}
    actual = set()
    for matching in range(3):
        matrices = Path(f'data/stage10/compressed-{matching}.txt').read_text().splitlines()
        for index, record in enumerate(matrices):
            key = record.split()[1]
            v = [tuple(map(int, key[10*i:10*i+10])) for i in range(4)]
            domains = [list(combinations([b for b, value in enumerate(row) if not value], 2))
                       for row in v]
            for pairing in product(*domains):
                selected = tuple(b for pair in pairing for b in pair)
                if len(set(selected)) != 8:
                    continue
                columns = tuple(b for b in range(10) if b not in selected) + selected
                for mu in (3, 4, 5, 9):
                    diagonal = (3 + pow(mu, 2, 11) + pow(mu, -2, 11)) * pow(5, -1, 11)
                    masks = []
                    for row in range(4):
                        partner = row ^ 1 if row // 2 < matching else -1
                        eq = tuple((v[row][a] + v[row][b] + (col == row) * diagonal +
                                    (col == partner)) % 11 for col, (a, b) in enumerate(pairing))
                        masks.append(zero_mask(eq))
                    live = masks[0] & masks[1] & masks[2] & masks[3]
                    assert live.bit_count() in (0, 1, 12)
                    while live:
                        bit = live & -live
                        vector = directions[bit.bit_length() - 1]
                        actual.add((mu, matching, index, key) + columns + vector)
                        live ^= bit
    assert len(actual) == len(expected) == 1230
    assert actual == expected
    print('All exact moment rows regenerated without elimination:',
          dict(sorted(Counter((row[0], row[1]) for row in actual).items())))


def check_paths():
    # A vertex is (kind, phase or stabilized index, K coordinate, Z coordinate).
    def translate(vertex, x, y):
        kind, phase, u, v = vertex
        return kind, phase, (u + x) % 11, (v + y) % 5

    def rotate(vertex):
        kind, phase, u, v = vertex
        if kind == 'row':
            return kind, phase, mu*u % 11, (v - phase) % 5
        return kind, (phase + 1) % 5, mu*u % 11, v

    def close_edges(left, right):
        edges = defaultdict(set)
        for _ in range(5):
            for x, y in product(range(11), range(5)):
                p, q = translate(left, x, y), translate(right, x, y)
                edges[p].add(q)
                edges[q].add(p)
            left, right = rotate(left), rotate(right)
        return edges

    squares = {x*x % 11 for x in range(1, 11)}
    for mu in (3, 4, 5, 9):
        leaf_edges = close_edges(('leaf', 0, 0, 0), ('leaf', 2, 0, 0))
        for i in range(1, 5):
            p = ('row', i, 0, 0)
            k = 1 + i
            row_leaf = close_edges(p, ('leaf', 0, k, 0))
            internal = close_edges(p, ('row', i, 0, i))
            ends = set(row_leaf[p])
            ends.update(r for q in internal[p] for r in row_leaf[q])
            ends.update(r for q in row_leaf[p] for r in leaf_edges[q])
            assert {r[2:] for r in ends if r[1] == 0} == {
                (k * (pow(mu, s, 11) if abs(s) == 2 else 1) % 11, i*s % 5)
                for s in range(-2, 3)
            }
            for a, (e, sign) in product(range(5), product((2, 3, 4), (-1, 1))):
                anchor = 4 if a else 0
                moving_leaf = {}
                for s in range(5):
                    bundle = close_edges(('move', 0, 0, 0), ('leaf', s,
                        (pow(mu, s, 11)*anchor + sign*pow(mu, e*s, 11)) % 11, a*s % 5))
                    for vertex, neighbors in bundle.items():
                        moving_leaf.setdefault(vertex, set()).update(neighbors)
                first = close_edges(p, ('move', 0, 7, 3))
                second = close_edges(p, ('move', 0, 1, 2))
                leaf_ends = [r[2:] for q in first[p] for r in moving_leaf[q] if r[1] == 0]
                assert Counter(leaf_ends) == Counter(
                    ((pow(mu, r, 11)*7 + sign*pow(mu, (1-e)*r, 11) + anchor) % 11,
                     (3 + (i-a)*r) % 5) for r in range(5))
                back = {r[2:] for q in first[p] for r in second[q]}
                back |= {r[2:] for q in second[p] for r in first[q]}
                central = 1 if 6 in squares else 4
                assert back == {(x, central if x in squares else -central % 5) for x in range(1, 11)}
            for j, b in product((j for j in range(1, 5) if j not in (i, 5-i)), (1, -1)):
                partner_edges = close_edges(p, ('row', j, b % 11, 2))
                partner_leaf = close_edges(('row', j, 0, 0), ('leaf', 0, 10, 0))
                assert {r[2:] for q in partner_edges[p] for r in partner_leaf[q] if r[1] == 0} == {
                    ((10 + b*pow(mu, s, 11)) % 11, (2 + (i-j)*s) % 5) for s in range(5)}
                paths = Counter(r[2:] for q in partner_edges[p] for r in partner_edges[q] if r != p)
                bins = {v for (u, v) in paths if u in squares}
                assert len(bins) == 2
                assert paths == Counter((x, v if x in squares else -v % 5)
                                        for v in bins for x in range(1, 11))
    print('Explicit orbit-edge paths: corrected fixed terms, mixed transversals, and reflected diagonal bins')


if __name__ == '__main__':
    check_central()
    check_charts()
    check_moments()
    check_paths()
