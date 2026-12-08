#!/usr/bin/env python3
"""Exhaust all alcove translation sign patterns for the rank-three affine cases."""
from fractions import Fraction
from itertools import product
from math import lcm
import json


ROOT_FORMS = {
    "aA2": ((1, 0), (0, 1), (1, 1)),
    "aB2": ((1, 0), (0, 1), (1, 1), (1, 2)),
    "aG2": ((1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)),
}


def strict_feasible(forms, floors):
    # For B>0 express k < A*x+B*y < k+1 as two strict bounds on y.
    y_lower = []
    y_upper = []
    x_lower, x_upper = Fraction(0), Fraction(1)
    for (a, b), k in zip(forms, floors):
        if b:
            y_lower.append((Fraction(-a, b), Fraction(k, b)))
            y_upper.append((Fraction(-a, b), Fraction(k + 1, b)))
        else:
            assert (a, k) == (1, 0)
    for (p, q), (r, s) in product(y_lower, y_upper):
        slope = p - r
        bound = s - q
        if slope > 0:
            x_upper = min(x_upper, bound / slope)
        elif slope < 0:
            x_lower = max(x_lower, bound / slope)
        elif bound <= 0:
            return False
    return x_lower < x_upper


def chamber_types(forms):
    choices = (range(a + b) for a, b in forms)
    return {p for p in product(*choices) if strict_feasible(forms, p)}


def normalize(forms, floors):
    x, y = floors[:2]
    return tuple(k - a * x - b * y for (a, b), k in zip(forms, floors))


def wall_sides(forms, p, types):
    sides = []
    for i in range(len(forms)):
        for step in (-1, 1):
            neighbor = list(p)
            neighbor[i] += step
            if normalize(forms, neighbor) in types:
                sides.append((i, -step))
    assert len(sides) == 3
    return tuple(sides)


def integer_interval(inequalities):
    """Solve finitely many inequalities slope*t <= bound over integer t."""
    lower = upper = None
    for slope, bound in inequalities:
        if slope > 0:
            limit = bound // slope
            upper = limit if upper is None else min(upper, limit)
        elif slope < 0:
            limit = -(bound // -slope)
            lower = limit if lower is None else max(lower, limit)
        elif bound < 0:
            return None
    if lower is not None and upper is not None and lower > upper:
        return None
    return lower if lower is not None else min(0, upper) if upper is not None else 0


def translation_witness(forms, p, signs):
    """Find integers x,y realizing the signs, by eliminating y on x residues."""
    period = lcm(*(b for _, b in forms if b))
    for residue in range(period):
        x_bounds = []
        lower = []
        upper = []
        for (a, b), k, sign in zip(forms, p, signs):
            offset = k + a * residue
            if not b:
                if sign >= 0:
                    x_bounds.append((-a * period, offset - sign))
                if sign <= 0:
                    x_bounds.append((a * period, sign - offset))
                continue
            assert a * period % b == 0
            slope = -(a * period // b)
            if sign >= 0:
                lower.append((slope, -((offset - sign) // b)))
            if sign <= 0:
                upper.append((slope, (sign - offset) // b))
        x_bounds.extend((a - c, d - b) for (a, b), (c, d) in product(lower, upper))
        quotient = integer_interval(x_bounds)
        if quotient is None:
            continue
        x = period * quotient + residue
        lo = max((a * quotient + b for a, b in lower), default=None)
        hi = min((a * quotient + b for a, b in upper), default=None)
        y = lo if lo is not None else min(0, hi) if hi is not None else 0
        actual = [a * x + b * y + k for (a, b), k in zip(forms, p)]
        assert tuple((n > 0) - (n < 0) for n in actual) == signs
        return x, y
    return None


def patterns(forms, p, sides):
    feasible = []
    for signs in product((-1, 0, 1), repeat=len(forms)):
        witness = translation_witness(forms, p, signs)
        if witness is not None and any(signs):
            mask = sum(1 << i for i, sign in enumerate(signs) if sign)
            feasible.append((mask, signs, descents(signs, sides), witness))
    return feasible


def descents(signs, sides):
    return sum(signs[i] == direction for i, direction in sides)


def verify(forms):
    types = chamber_types(forms)
    walls = {p: wall_sides(forms, p, types) for p in types}
    translated = {p: patterns(forms, p, walls[p]) for p in types}
    count = violations = 0
    for p, q in product(sorted(types), repeat=2):
        top = tuple(a + b for a, b in zip(p, q))
        if top not in types:
            continue
        for u, v in product(translated[p], translated[q]):
            if u[0] & v[0]:
                continue
            count += 1
            top_signs = tuple(a + b for a, b in zip(u[1], v[1]))
            if descents(top_signs, walls[top]) != u[2] + v[2]:
                violations += 1
                print("Counterexample pattern", p, q, u, v)
    return {
        "chamber_types": len(types),
        "nonidentity_type_sign_patterns": sum(map(len, translated.values())),
        "ordered_compatible_pattern_pairs": count,
        "violations": violations,
    }


if __name__ == "__main__":
    for name, forms in ROOT_FORMS.items():
        result = verify(forms)
        print(json.dumps({"system": name, **result}))
        assert result["violations"] == 0
