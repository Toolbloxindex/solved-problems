#!/usr/bin/env python3
"""Independent audit, from campaign root; no solver or submitted code imported."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


Z = frozenset()
A = frozenset(range(4))
B = frozenset((0, 1, 4, 5))


def weight_layer(n, k):
    return [frozenset(t) for t in combinations(range(n), k)]


def encode(s):
    return sum(2**i for i in s)


def no_duplicate_objects(pairs):
    out = dict(pairs)
    assert len(out) == len(pairs)
    return out


def verify_coloring(domain, records):
    by_id = {encode(v): v for v in domain}
    assert isinstance(records, list)
    assert all(isinstance(r, list) and len(r) == 2 and
               all(type(x) is int for x in r) and 0 <= r[1] < 12 for r in records)
    colors = dict(records)
    assert len(records) == len(colors) and colors.keys() == by_id.keys()
    coloring = {by_id[key]: value for key, value in colors.items()}
    for x, y in combinations(domain, 2):
        if coloring[x] == coloring[y]:
            assert len(x) + len(y) - 2 * len(x & y) != 4, (x, y)
    return coloring


def verify_formula(path, domain, anchors, exclusions, misses):
    # Rebuild the clause multiset independently from support intersections.
    var = {s: i for i, s in enumerate(sorted(domain, key=encode), 1)}
    wanted = Counter(frozenset([var[s]]) for s in anchors)
    wanted.update(frozenset([-var[x], -var[y]]) for x, y in exclusions)
    wanted.update(frozenset(var[s] for s in domain - cover) for cover in misses)
    with path.open() as f:
        assert f.readline().split() == ['p', 'cnf', str(len(var)), str(wanted.total())]
        actual = Counter()
        for line in f:
            *clause, terminator = map(int, line.split())
            assert terminator == 0 and all(1 <= abs(l) <= len(var) for l in clause)
            assert len(set(clause)) == len(clause)
            actual[frozenset(clause)] += 1
    assert actual == wanted


def maximal_families(candidates, anchors, threshold):
    # Bron–Kerbosch with pivot. P: untried viable extensions; X: tried ones.
    # A maximal extension excluding the pivot must contain a nonneighbor of it.
    pool = [v for v in candidates if v not in anchors and
            all(len(a & v) >= threshold for a in anchors)]
    adj = [{j for j, y in enumerate(pool) if i != j and len(x & y) >= threshold}
           for i, x in enumerate(pool)]

    def go(chosen, p, x):
        if not (p or x):
            yield anchors + tuple(pool[i] for i in chosen)
            return
        u = max(p | x, key=lambda i: (len(p & adj[i]), -i))
        for v in sorted(p - adj[u]):
            yield from go(chosen + (v,), p & adj[v], x & adj[v])
            p.remove(v)
            x.add(v)

    yield from go((), set(range(len(pool))), set())


def audit(n):
    source = Path(f'data/n{n}-k4')
    vertices2 = set(v for v in weight_layer(n, 2) if v & A)
    vertices4 = set(v for v in weight_layer(n, 4) if len(v & A) >= 2)
    small = {Z} | vertices2
    U = small | vertices4
    triangle = {Z} | {v for v in vertices2 if v & B} | {
        v for v in vertices4 if len(v & B) >= 2}
    layers_star = {frozenset(R): {v for v in vertices4 if frozenset(R) <= v}
                   for R in combinations(range(4), 3)}
    layers_top = {j: {v for v in vertices4 if v <= A | {j}} for j in range(4, n)}
    stars = {R: small | layer for R, layer in layers_star.items()}
    tops = {j: small | layer for j, layer in layers_top.items()}
    covers = {'triangle': triangle, 'star': stars[frozenset((1, 2, 3))], 'top': tops[4]}
    supplied = json.loads((source / 'colors.json').read_text(), object_pairs_hook=no_duplicate_objects)
    assert covers.keys() == supplied.keys()
    coloring = {name: verify_coloring(domain, supplied[name]) for name, domain in covers.items()}

    # Negative control: select two known adjacent anchors and force a common color.
    corrupted = [[x, c] for x, c in supplied['triangle']]
    for row in corrupted:
        if row[0] == encode(A):
            row[1] = coloring['triangle'][Z]
    try:
        verify_coloring(triangle, corrupted)
    except AssertionError:
        pass
    else:
        raise AssertionError('monochromatic 0–A was not rejected')

    far = [(u, v) for u in vertices2 for v in vertices4 if not (u & v)]
    far += [(u, v) for u, v in combinations(vertices4, 2) if len(u & v) < 2]
    at_zero = [(u, v) for u, v in combinations(vertices4, 2) if len(u & v) == 2]
    verify_formula(source / 'triangle.cnf', U, (Z, A, B), far, [triangle])
    verify_formula(source / 'no-triangle.cnf', U, (Z, A), far + at_zero,
                   [*stars.values(), *tops.values()])

    # An inclusion-maximal 4-support family here lifts to all its compatible
    # 2-supports, since two 2-supports never conflict at distances > 4.
    def lift(family):
        return set(family) | {Z} | {p for p in vertices2 if all(p & q for q in family)}

    triangle_count = 0
    largest_triangle = 0
    for family in maximal_families(sorted(vertices4, key=encode), (A, B), 2):
        lifted = lift(family)
        assert lifted <= coloring['triangle'].keys()
        triangle_count += 1
        largest_triangle = max(largest_triangle, len(lifted))

    classes = Counter()
    largest_no_at_zero = 0
    for family in maximal_families(sorted(vertices4, key=encode), (A,), 3):
        lifted = lift(family)
        fit_stars = [r for r, cover in stars.items() if lifted <= cover]
        fit_tops = [j for j, cover in tops.items() if lifted <= cover]
        assert fit_stars or fit_tops
        classes[(bool(fit_stars), bool(fit_tops))] += 1
        largest_no_at_zero = max(largest_no_at_zero, len(lifted))
        # Explicitly pull back the coloring by a coordinate swap fixing A setwise.
        if fit_stars:
            i, j = next(iter(A - fit_stars[0])), 0
            name = 'star'
        else:
            i, j = fit_tops[0], 4
            name = 'top'
        swap = {i: j, j: i}
        pulled = {v: coloring[name][frozenset(swap.get(k, k) for k in v)] for v in lifted}
        assert all(pulled[x] != pulled[y] or len(x ^ y) != 4
                   for x, y in combinations(lifted, 2))
    assert classes[(True, False)] and classes[(False, True)]
    print(f'n={n}: independent domain + coloring counts '
          f'{[(len(v), len(set(v.values()))) for v in coloring.values()]}; both CNFs exact')
    print(f'n={n}: maximal 4-layers with anchored triangle {triangle_count} '
          f'(largest lifted {largest_triangle}); anchored-edge/no triangle at 0 '
          f'{sum(classes.values())}, star-only {classes[(True, False)]}, '
          f'top-only {classes[(False, True)]}, both {classes[(True, True)]} '
          f'(largest lifted {largest_no_at_zero})')


if __name__ == '__main__':
    for n in (11, 12):
        audit(n)
