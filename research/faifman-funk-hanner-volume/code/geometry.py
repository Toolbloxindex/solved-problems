"""Exact rational hulls, cone triangulations and Cartesian moments."""
from collections import defaultdict
from functools import cache
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod


def det(rows):
    if not rows:
        return 1
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * x * det([row[:i] + row[i+1:] for row in rows[1:]])
               for i, x in enumerate(rows[0]) if x)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def negative(point):
    return tuple(-x for x in point)


def symmetric(points):
    return sorted(set(points) | {negative(point) for point in points})


def polar_vertices(points):
    """Enumerate extreme polar points by active constraints in full rank."""
    n = len(points[0])
    representatives = [point for point in points if point > negative(point)]
    assert len(representatives)*2 == len(points)
    result = set()
    for basis in combinations(representatives, n):
        divisor = det(basis)
        if not divisor:
            continue
        adjugate = [
            [(-1)**(i+j) * det([row[:i] + row[i+1:]
                               for k, row in enumerate(basis) if j != k])
             for j in range(n)]
            for i in range(n)
        ]
        for signs in product((1, -1), repeat=n-1):
            rhs = (1,) + signs
            numerator = tuple(dot(row, rhs) for row in adjugate)
            if all(abs(dot(p, numerator)) <= abs(divisor) for p in representatives):
                vertex = tuple(Q(x, divisor) for x in numerator)
                result.add(vertex)
                result.add(negative(vertex))
    return sorted(result)


def facets(points, dual):
    return tuple(frozenset(i for i, point in enumerate(points) if dot(point, normal) == 1)
                 for normal in dual)


def cones(points, dual):
    """Pull boundary facets recursively and cone each simplex to 0."""
    boundary = facets(points, dual)

    @cache
    def pull(face, dimension):
        if len(face) == dimension + 1:
            return [tuple(sorted(face))]
        apex = min(face)
        cuts = {face & facet for facet in boundary if apex not in facet and face & facet}
        maximal = [cut for cut in cuts if not any(cut < other for other in cuts)]
        return [(apex,) + simplex for cut in sorted(maximal, key=lambda x: tuple(sorted(x)))
                for simplex in pull(cut, dimension-1)]

    n = len(points[0])
    simplex_vertices = [tuple(points[i] for i in simplex)
                        for facet in boundary for simplex in pull(facet, n-1)]
    weights = [abs(det(simplex)) for simplex in simplex_vertices]
    assert all(weights)
    return list(zip(simplex_vertices, weights))


def volume(triangulation):
    return sum(weight for _, weight in triangulation) / Q(factorial(len(triangulation[0][0])))


def moments(triangulation, max_degree):
    """Return integrals of x^alpha for all multi-indices up to max_degree."""
    n = len(triangulation[0][0])
    total = defaultdict(Q)
    for simplex, weight in triangulation:
        homogeneous = [{(0,)*n: 1}] + [defaultdict(Q) for _ in range(max_degree)]
        # Multiplication by (1 - dot(vertex,z))**(-1), truncated by degree.
        for vertex in simplex:
            for degree in range(1, max_degree + 1):
                for alpha, coef in homogeneous[degree-1].items():
                    for i, coordinate in enumerate(vertex):
                        if coordinate:
                            beta = alpha[:i] + (alpha[i]+1,) + alpha[i+1:]
                            homogeneous[degree][beta] += coef*coordinate
        for degree in range(0, max_degree+1, 2):
            for alpha, coef in homogeneous[degree].items():
                total[alpha] += weight*coef*prod(map(factorial, alpha)) / Q(factorial(n+degree))
    return total


def pairing_moments(first, second, max_degree):
    left, right = moments(first, max_degree), moments(second, max_degree)
    totals = [Q(0) for _ in range(max_degree//2+1)]
    for alpha, value in left.items():
        degree = sum(alpha)
        totals[degree//2] += value*right[alpha]*factorial(degree)/prod(map(factorial, alpha))
    return totals


def cube(n):
    return list(product((-1, 1), repeat=n))


def cross(n):
    return symmetric([tuple(int(i == j) for j in range(n)) for i in range(n)])


def hansen(n, edges):
    stable = [bits for bits in product((0, 1), repeat=n)
              if all(not(bits[i] and bits[j]) for i, j in edges)]
    return symmetric([(1,) + bits for bits in stable])


def examples():
    yield "square", cube(2)
    yield "hexagon", symmetric([(1, 0), (0, 1), (2, 2)])
    yield "cube3", cube(3)
    yield "cross3", cross(3)
    yield "rhombic_dodecahedron", symmetric(cube(3) + [tuple(2*x for x in p) for p in cross(3)])
    yield "truncated_octahedron", sorted({tuple(s*x for s, x in zip(sign, p))
                                         for p in permutations((0, 1, 2))
                                         for sign in product((-1, 1), repeat=3)})
    yield "cube4", cube(4)
    yield "cube5", cube(5)
    yield "cross4", cross(4)
    yield "hansen_P4", hansen(4, [(0, 1), (1, 2), (2, 3)])
    yield "hansen_2K2", hansen(4, [(0, 1), (2, 3)])
    yield "hansen_C4", hansen(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    yield "24_cell", sorted({tuple(s*x for s, x in zip(sign, p))
                             for p in permutations((1, 1, 0, 0))
                             for sign in product((-1, 1), repeat=4)})
    for n in (3, 4):
        for strength in (1, 8, 24):
            scale = 64
            vertices = [tuple(scale*x for x in p) for p in cross(n)]
            tail = tuple(scale//n-i for i in range(1, n))
            extras = (scale+strength-sum(tail),) + tail
            yield f"cross{n}_added_{strength}", symmetric(vertices + [extras])
            if n == 3 and strength == 8:
                for shift in (-4, 4):
                    moved = (extras[0]+shift, extras[1]-shift, extras[2])
                    yield f"cross3_slide_{shift:+d}", symmetric(vertices + [moved])
            vertices = [tuple(scale*x for x in p) for p in cube(n) if len(set(p)) > 1]
            extras = (scale,) * (n-1) + (scale+strength,)
            yield f"cube{n}_shadow_{strength}", symmetric(vertices + [extras])
