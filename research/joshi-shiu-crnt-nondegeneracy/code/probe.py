"""Exact controls and a labeled census for three species and three reactions."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb, prod
from random import Random
from time import process_time


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y*w - z*v, z*u - x*w, x*v - y*u)


def sign(x):
    return (x > 0) - (x < 0)


def rank_two_category(a, b, c, u, v, w):
    """Sources a,b,c and reaction vectors u,v,w in reaction order."""
    normal = cross(u, v)
    if normal == (0, 0, 0):
        if any(cross(u, w)) or any(cross(v, w)):
            return "rank2_no_positive_flux"
        return "rank_lt2"
    if dot(normal, w) != 0:
        return "rank3"
    pivot = next(i for i, value in enumerate(normal) if value)
    if cross(v, w)[pivot] * normal[pivot] <= 0 or cross(w, u)[pivot] * normal[pivot] <= 0:
        return "rank2_no_positive_flux"
    exponent = cross(sub(b, a), sub(c, a))
    if exponent == (0, 0, 0):
        return "infinite_source_rank"
    signs = {0: {-1, 1}}
    for degree, coefficient in zip(exponent, normal, strict=True):
        if coefficient and degree:
            signs.setdefault(degree, set()).add(sign(coefficient))
    if all(len(group) == 2 for group in signs.values()):
        return "infinite_constant_class"
    # Best variation ending at each possible sign of the preceding coefficient.
    best = {0: 0}
    for _, group in sorted(signs.items()):
        best = {s: max(k + int(t != s and t != 0) for t, k in best.items()) for s in group}
    return f"finite_cap_{max(best.values())}"


def census(bound):
    complexes = [a for a in product(range(bound + 1), repeat=3) if sum(a) <= bound]
    directed = [(a, sub(b, a)) for a in complexes for b in complexes if a != b]
    counts = Counter()
    start = process_time()
    for (a, u), (b, v), (c, w) in combinations(directed, 3):
        counts[rank_two_category(a, b, c, u, v, w)] += 1
    elapsed = process_time() - start
    assert sum(counts.values()) == comb(len(directed), 3)
    return {
        "molecularity_bound": bound,
        "complexes": len(complexes),
        "directed_reactions": len(directed),
        "labeled_triples": sum(counts.values()),
        "cpu_seconds": round(elapsed, 6),
        "counts": dict(counts),
    }


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return trim(out)


def derivative(poly):
    return [i * poly[i] for i in range(1, len(poly))]


def value(poly, x):
    result = 0
    for coefficient in reversed(poly):
        result = result * x + coefficient
    return result


def remainder(poly, divisor):
    poly = list(map(Fraction, poly))
    while poly and len(poly) >= len(divisor):
        shift = len(poly) - len(divisor)
        ratio = poly[-1] / divisor[-1]
        for j, coefficient in enumerate(divisor):
            poly[shift+j] -= ratio * coefficient
        trim(poly)
    return poly


def sturm(poly):
    sequence = [trim(list(map(Fraction, poly)))]
    assert sequence[0]
    next_poly = derivative(sequence[0])
    while next_poly:
        sequence.append(next_poly)
        next_poly = [-x for x in remainder(sequence[-2], sequence[-1])]
    return sequence


def variation(signs):
    nonzero = [s for s in signs if s]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))


def roots(poly, lo=0, hi=None):
    """Count distinct positive roots in (lo, hi), with endpoints not roots."""
    sequence = sturm(poly)
    if lo == 0:
        # Positive-side limit, including when a sequence member vanishes at 0.
        lower = [sign(next(c for c in p if c)) for p in sequence]
    else:
        assert value(poly, lo)
        lower = [sign(value(p, lo)) for p in sequence]
    if hi is None:
        upper = [sign(p[-1]) for p in sequence]
    else:
        assert value(poly, hi)
        upper = [sign(value(p, hi)) for p in sequence]
    return variation(lower) - variation(upper)


def rational_determinant(matrix):
    matrix = [list(map(Fraction, row)) for row in matrix]
    size = len(matrix)
    result = Fraction(1)
    for i in range(size):
        pivot = next((j for j in range(i, size) if matrix[j][i]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != i:
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            result = -result
        diagonal = matrix[i][i]
        result *= diagonal
        for row in matrix[i+1:]:
            scale = row[i] / diagonal
            for j in range(i + 1, size):
                row[j] -= scale * matrix[i][j]
    return result


def resultant(poly, other):
    """Sylvester determinant over Q."""
    m, n = len(poly) - 1, len(other) - 1
    size = m + n
    matrix = []
    for coefficients, rows in ((poly, n), (other, m)):
        for i in range(rows):
            row = [0] * i + list(reversed(coefficients))
            matrix.append(row + [0] * (size - len(row)))
    return rational_determinant(matrix)


def discriminant(poly):
    degree = len(poly) - 1
    return ((-1) ** (degree * (degree - 1) // 2)
            * resultant(poly, derivative(poly)) / poly[-1])


def field(reactions, rates, x):
    fluxes = [k * prod(xi**j for xi, j in zip(x, a, strict=True))
              for (a, _), k in zip(reactions, rates, strict=True)]
    directions = [sub(b, a) for a, b in reactions]
    dx = [dot(row, fluxes) for row in zip(*directions, strict=True)]
    jac = [[sum(v[i] * a[j] * flux / x[j]
                for ((a, _), v, flux) in zip(reactions, directions, fluxes, strict=True))
            for j in range(len(x))] for i in range(len(x))]
    return dx, jac


def control_rows():
    # 0 <- A -> 2A.
    cancelling = [((1,), (0,)), ((1,), (2,))]
    assert field(cancelling, (1, 1), (Fraction(7),)) == ([0], [[0]])
    assert field(cancelling, (1, 2), (Fraction(7),))[0] == [7]
    # Schlögl: 0 <-> A, 2A <-> 3A.
    schlogl = [((0,), (1,)), ((1,), (0,)), ((2,), (3,)), ((3,), (2,))]
    cubic = [6, -11, 6, -1]
    slopes = []
    for x in (1, 2, 3):
        dx, jac = field(schlogl, (6, 11, 6, 1), (Fraction(x),))
        assert dx == [0] and jac[0][0] == value(derivative(cubic), x) != 0
        slopes.append(int(jac[0][0]))
    assert roots(cubic) == 3 and discriminant(cubic) == 4
    # Banaji--Feliu Remark 4.23, class X+Y=3, rates (1,2).
    pair = [((1, 2), (0, 3)), ((0, 1), (1, 0))]
    quadratic = [2, -3, 1]
    reduced = []
    for y in (1, 2):
        dx, jac = field(pair, (1, 2), (Fraction(3-y), Fraction(y)))
        assert dx == [0, 0] and jac[1][1] - jac[1][0] != 0
        reduced.append(int(jac[1][1] - jac[1][0]))
    assert roots(quadratic, hi=3) == 2 and discriminant(quadratic) == 1
    # An equal-value local maximum and local minimum. Either side keeps count 3.
    folds = multiply(multiply([1, -2, 1], [-2, 1]), [9, -6, 1])
    assert roots(folds) == 3 and discriminant(folds) == 0
    for delta in (-Fraction(1, 100), Fraction(1, 100)):
        perturbed = [folds[0] + delta, *folds[1:]]
        assert roots(perturbed) == 3 and discriminant(perturbed) != 0
    return {
        "example_2_4": ["infinity", 0],
        "schlogl": {"capacities": [3, 3], "roots": [1, 2, 3], "reduced_jacobians": slopes},
        "two_species": {"capacities": [2, 2], "Y_roots": [1, 2], "reduced_jacobians": reduced},
        "opposite_folds": {"distinct_counts": [3, 3, 3], "singular_at_middle_level": True},
    }


def sharpness(n):
    assert n >= 2
    poly = [1]
    for i in range(1, n + 1):
        poly = multiply(poly, [-i, 1])
    a = tuple(abs(c) for c in poly[1:])
    normal = tuple(map(sign, poly[1:]))
    basis = [tuple(int(j == i) - normal[0] * normal[i] * int(j == 0)
                   for j in range(n)) for i in range(1, n)]
    v = [*basis, tuple(-sum(column) for column in zip(*basis, strict=True))]
    h = (1,) * (n - 1) + (2,)
    sources = [h]
    for i in range(1, n):
        sources.append(tuple(h[j] + (i+1) * int(j == 0) - int(j == i)
                             for j in range(n)))
    reactions = [(s, tuple(sj + dj for sj, dj in zip(s, d, strict=True)))
                 for s, d in zip(sources, v, strict=True)]
    assert all(min(*a, *b) >= 0 for a, b in reactions)
    rates = tuple(Fraction(1, prod(x**e for x, e in zip(a, s, strict=True))) for s in sources)
    assert roots(poly) == n
    for z in range(1, n + 1):
        x = tuple(Fraction(ai*z**i) for i, ai in enumerate(a, 1))
        assert dot(x, normal) == -poly[0]
        dx, jac = field(reactions, rates, x)
        assert not any(dx)
        assert rational_determinant([*jac[1:], normal]) != 0
    return {"species": n, "positive_nondegenerate_roots": list(range(1, n+1)),
            "max_source_molecularity": max(map(sum, sources))}


def two_toric_curves():
    u, v = (1, 1, 0), (0, 1, 1)
    d, e = (2, -1, 0), (3, 0, -1)
    h = (1, 3, 2)
    add = lambda a, b: tuple(x + y for x, y in zip(a, b, strict=True))
    sources = [h, add(h, add(d, e)), add(h, d), add(h, e)]
    directions = [u, u, sub(v, u), sub((0, 0, 0), v)]
    reactions = [(a, add(a, direction)) for a, direction in zip(sources, directions, strict=True)]
    base_rates = (1, 1, 1, Fraction(16, 3))
    dilation = tuple(Fraction(1, 32**(i*i)) for i in (1, 2, 3))
    rates = [k / prod(x**i for x, i in zip(dilation, a, strict=True))
             for k, a in zip(base_rates, sources, strict=True)]
    signs = []
    flux_polynomial = [Fraction(-3, 16), 1, -1]
    assert roots(flux_polynomial, hi=1) == 2
    assert discriminant(flux_polynomial) == Fraction(1, 4)
    for t in (Fraction(1, 4), Fraction(3, 4)):
        assert t*(1-t) == Fraction(3, 16) and 1-2*t != 0
        a = tuple(x*y for x, y in zip(dilation, (1, t, 16*t/3), strict=True))
        test_signs = [sign(value([-1, a[0], -a[1], a[2]], 32**(2*i))) for i in range(4)]
        assert test_signs == [-1, 1, -1, 1]
        assert roots([-1, a[0], -a[1], a[2]]) == 3
        assert discriminant([-1, a[0], -a[1], a[2]]) != 0
        for z in (1, 2):
            x = tuple(ai*z**i for i, ai in enumerate(a, 1))
            dx, jac = field(reactions, rates, x)
            assert not any(dx)
            assert cross(jac[0], jac[2]) != (0, 0, 0)
        signs.append(test_signs)
    return {"flux_parameters": ["1/4", "3/4"], "level": 1,
            "capacities": [6, 6], "signs_at_test_points": signs}


def rank_two_positive_flux(vectors):
    normal = next((w for vector in vectors[1:]
                   if any(w := cross(vectors[0], vector))), None)
    if normal is None or any(dot(normal, vector) for vector in vectors):
        return False
    axis = next(i for i, x in enumerate(normal) if x)
    supported = set()
    for i, j in combinations(range(len(vectors)), 2):
        u, v = vectors[i], vectors[j]
        if not any(cross(u, v)) and dot(u, v) < 0:
            supported.update((i, j))
    for i, j, k in combinations(range(len(vectors)), 3):
        u, v, w = vectors[i], vectors[j], vectors[k]
        signs = [sign(cross(a, b)[axis]) for a, b in ((u, v), (v, w), (w, u))]
        if signs[0] == signs[1] == signs[2] != 0:
            supported.update((i, j, k))
    return len(supported) == len(vectors)


def screen(bound, samples=100_000):
    """Uniform sample from unordered reaction sets with five distinct sources."""
    complexes = [a for a in product(range(bound + 1), repeat=3) if sum(a) <= bound]
    directed = [[sub(b, a) for b in complexes if a != b] for a in complexes]
    rng = Random(20261209)
    assert rank_two_positive_flux([(1, 0, 0), (0, 1, 0), (-1, -1, 0)])
    assert not rank_two_positive_flux([(1, 0, 0), (0, 1, 0), (1, 1, 0)])
    start = process_time()
    count = 0
    for _ in range(samples):
        vectors = [rng.choice(directed[i]) for i in rng.sample(range(len(complexes)), 5)]
        count += rank_two_positive_flux(vectors)
    cpu = process_time() - start
    population = comb(len(complexes), 5) * (len(complexes) - 1)**5
    return {"molecularity_bound": bound, "samples_with_replacement": samples,
            "rank2_positive_flux_samples": count, "cpu_seconds": round(cpu, 6),
            "candidate_population": population, "linear_extrapolated_cpu_seconds": round(cpu * population / samples)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--census", nargs="+", type=int)
    group.add_argument("--screen", nargs="+", type=int)
    args = parser.parse_args()
    if args.census:
        data = [census(bound) for bound in args.census]
    elif args.screen:
        data = [screen(bound) for bound in args.screen]
    else:
        data = {"controls": control_rows(), "sharpness": [sharpness(n) for n in range(2, 9)],
                "two_toric_curves": two_toric_curves()}
    print(json.dumps(data, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
