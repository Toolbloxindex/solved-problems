#!/usr/bin/env python3
"""Check P1S2 against crossing paths and revisit the two all-nine cores."""

from itertools import combinations, permutations, product
import json
from pathlib import Path
import runpy


CAMPAIGN = Path(__file__).resolve().parents[1]
PORT_TYPES = tuple((p, s) for p in (1, 2, 3) for s in (0, -1, -2, -3) if p != -s)


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def crossed(first, second):
    a, b = first
    c, d = second
    shared = set(first) & set(second)
    if shared:
        origin, = shared
        u, = set(first) - shared
        v, = set(second) - shared
        return turn(origin, u, v) == 0 and sum(
            (x - z) * (y - z) for x, y, z in zip(u, v, origin)
        ) > 0
    return (all(max(min(x, y), min(z, w)) <= min(max(x, y), max(z, w))
                for x, y, z, w in zip(a, b, c, d))
            and turn(a, b, c) * turn(a, b, d) <= 0
            and turn(c, d, a) * turn(c, d, b) <= 0)


def fixture():
    """Two straight-line facial triangles, sharing top and bottom apex sites."""
    boundary = ((0, -10), (2, -10), (4, -10), (10, -10), (10, -4), (10, 0),
                (10, 4), (10, 10), (4, 10), (2, 10), (0, 10), (-2, 10),
                (-4, 10), (-10, 10), (-10, 4), (-10, 0), (-10, -4), (-10, -10),
                (-4, -10), (-2, -10))
    left = {1: ((-3, -4), ((0, -10), (-2, -10), (-4, -10))),
            2: ((-7, 0), ((-10, 0), (-10, -4), (-10, 4))),
            3: ((-3, 4), ((0, 10), (-2, 10), (-4, 10)))}
    right = {p % 3 + 1: ((-v[0], v[1]), tuple((-x, y) for x, y in sites))
             for p, (v, sites) in left.items()}
    edges = list(zip(boundary, boundary[1:] + boundary[:1]))
    ends = []
    source_labels = {}
    for component in (left, right):
        edges.extend(combinations((v for v, _ in component.values()), 2))
        endpoints = {}
        for p, (vertex, sites) in component.items():
            sources = [s for q, s in PORT_TYPES if q == p]
            for source, site in zip(sources, sites, strict=True):
                edges.append((vertex, site))
                assert source_labels.setdefault(site, source) == source
                endpoints[p, source] = boundary.index(site)
        ends.append(endpoints)
    assert all(not crossed(a, b) for a, b in combinations(edges, 2))
    options = tuple(((ends[0][port], ends[1][port]), (ends[1][port], ends[0][port]))
                    for port in PORT_TYPES)
    assert all(a != b for ((a, b), _) in options)
    return {'boundary': tuple(range(len(boundary))), 'triangles': 2, 'options': options}


def planar_by_crossing_paths(boundary, ports):
    """Try every split of shared sites and look for alternating disjoint paths."""
    leaves = {v: [] for v in boundary}
    for (branch, _), pair in zip(PORT_TYPES, ports, strict=True):
        for component, v in enumerate(pair):
            leaves[v].append(3 * component + branch - 1)
    for groups in product(*(permutations(leaves[v]) for v in boundary)):
        word = sum(groups, ())
        # A path between leaves in the same component uses their branch
        # vertices and, when distinct, the edge joining those vertices.
        paths = {(i, j): (1 << a) | (1 << b)
                 for i, a in enumerate(word) for j in range(i + 1, len(word))
                 if (b := word[j]) // 3 == a // 3}
        if not any(paths.get((i, k), 0) and paths.get((j, l), 0)
                   and not paths[i, k] & paths[j, l]
                   for i, j, k, l in combinations(range(len(word)), 4)):
            return True
    return False


def disk_test(search, checker):
    face = fixture()
    for order in (face['boundary'], face['boundary'][::-1],
                  face['boundary'][10:] + face['boundary'][:10]):
        trial = dict(face, boundary=order)
        independent = {i for i, ports in enumerate(product(*trial['options']))
                       if planar_by_crossing_paths(order, ports)}
        forward = {i for i, value in enumerate(search['decisions'](trial, lambda: None))
                   if value == 0}
        inverse = set(checker['inverse_layouts'](trial))
        assert independent == {0, 63, 127, 255, 256, 384, 448, 511}
        assert independent == forward == inverse, (independent, forward, inverse)
        print(f'width={len(order)} start={order[0]} next={order[1]} '
              f'accepted={sorted(independent)} of 512')


def all_nine_test(search, checker):
    folds = json.loads((CAMPAIGN / 'p1s2/cert/cores.json').read_text())['folds']
    visited = []
    for fold in folds:
        for index, row in enumerate(fold['survivors']):
            if max(row['inner_lengths']) != 9:
                continue
            h = fold['h']
            assert (h, row['min_positive_triangles'], row['inner_lengths']) == (7, 3, [9] * 3)
            # Score and the upper bound of one per 9-face force (1,1,1).
            count = 0
            for labels, boundaries in search['PORTS']['expansions'](row['map']):
                count += 1
                assert not all(checker['allocations'](labels, boundaries, (1, 1, 1), label)
                               for label in (0, -1, -2, -3))
            assert count == 64
            visited.append((h, index))
            print(f'h={h} core={index} all-nine colored expansions={count} with feasible quotas=0')
    assert visited == [(7, 13), (7, 91)]


def main():
    search = runpy.run_path(str(CAMPAIGN / 'p1s2/search.py'))
    checker = runpy.run_path(str(CAMPAIGN / 'p1s2/check_disks.py'))
    disk_test(search, checker)
    all_nine_test(search, checker)


if __name__ == '__main__':
    main()
