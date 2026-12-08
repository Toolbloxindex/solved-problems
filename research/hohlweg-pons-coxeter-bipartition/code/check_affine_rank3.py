#!/usr/bin/env python3
"""Replay the affine check by sampling chamber types, walls and bounded witnesses."""
from fractions import Fraction
from itertools import combinations, product
import json


SYSTEMS = {
    "aA2": [(1, 0), (0, 1), (1, 1)],
    "aB2": [(1, 0), (0, 1), (1, 1), (1, 2)],
    "aG2": [(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)],
}


def prototypes(forms):
    # The unit square is tiled by congruent triangles of area 1/(2*A*B),
    # where (A,B) is the highest root. Exhibit all that many floor vectors.
    points = set()
    for x, y in product(range(1, 37), repeat=2):
        values = [a * x + b * y for a, b in forms]
        if all(n % 37 for n in values):
            points.add(tuple(n // 37 for n in values))
    a, b = forms[-1]
    assert len(points) == 2 * a * b
    return sorted(points)


def walls_of(forms, floors):
    # Intersect the boundary lines of the closed floor inequalities.
    edges = [(i, s, a, b, k + int(s > 0))
             for i, ((a, b), k) in enumerate(zip(forms, floors)) for s in (-1, 1)]
    vertices = set()
    for (_, _, a, b, c), (_, _, u, v, w) in combinations(edges, 2):
        det = a * v - b * u
        if not det:
            continue
        x, y = Fraction(c * v - b * w, det), Fraction(a * w - c * u, det)
        if all(k <= p * x + q * y <= k + 1 for (p, q), k in zip(forms, floors)):
            vertices.add((x, y))
    assert len(vertices) == 3
    walls = [(i, -s) for i, s, a, b, c in edges
             if sum(a * x + b * y == c for x, y in vertices) == 2]
    assert len(walls) == 3
    return walls


def sign_patterns(forms, floors):
    # Every feasible sign pattern has a witness in this box. The proof
    # follows by eliminating y after writing x = 2*t+r. See RESULT-1.md.
    signs = set()
    for x, y in product(range(-33, 34), range(-104, 105)):
        values = [k + a * x + b * y for (a, b), k in zip(forms, floors)]
        if any(values):
            signs.add(tuple((v > 0) - (v < 0) for v in values))
    return signs


def verify(forms):
    types = prototypes(forms)
    walls = {p: walls_of(forms, p) for p in types}
    signs = {p: sign_patterns(forms, p) for p in types}

    def descents(p, s):
        return sum(s[i] == d for i, d in walls[p])

    pairs = violations = 0
    for p, q in product(types, repeat=2):
        top = tuple(x + y for x, y in zip(p, q))
        if top not in walls:
            continue
        for u, v in product(signs[p], signs[q]):
            if any(x and y for x, y in zip(u, v)):
                continue
            pairs += 1
            top_signs = tuple(x or y for x, y in zip(u, v))
            violations += descents(top, top_signs) != descents(p, u) + descents(q, v)
    assert violations == 0
    return dict(chamber_types=len(types), nonidentity_type_sign_patterns=sum(map(len, signs.values())),
                ordered_compatible_pattern_pairs=pairs, violations=violations)


if __name__ == "__main__":
    for system, forms in SYSTEMS.items():
        print(json.dumps({"system": system, **verify(forms)}))
