"""Exact checks for Betea–Wheeler–Zinn-Justin, Eq. (66), using Python 3."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, prod
import json
from time import process_time


def pochhammer(u, t, count):
    return prod(1 - u * t**i for i in range(count))


def vandermonde(values):
    return prod(a - b for a, b in combinations(values, 2))


def signed_permutations(n):
    for p in permutations(range(n)):
        inversions = sum(a > b for a, b in combinations(p, 2))
        yield (-1)**inversions, p


def determinant(matrix):
    return sum(sign * prod(matrix[i][j] for i, j in enumerate(p))
               for sign, p in signed_permutations(len(matrix)))


def rhs(x, y, t, u, boundary):
    z = tuple(v + 1 / v for v in y)
    matrix = [[(1 - u + (u - t) * a * b + (t*t - u) * a*a)
               / ((1 - a*b + a*a) * (1 - t*a*b + (t*a)**2))
               for b in z] for a in x]
    prefactor = prod(prod(1 - a*r for r in boundary) / (1 - t*a*a)
                     for a in x)
    prefactor *= prod(1 - t*a*b + (t*a)**2 for a in x for b in z)
    divisor = vandermonde(x) * vandermonde(z)
    divisor *= prod(1 - t*a*b for a, b in combinations(x, 2))
    return prefactor * determinant(matrix) / divisor


def unrefined_product(x, y, t, boundary):
    return (
        prod(prod(1 - a*r for r in boundary) / (1 - t*a*a) for a in x)
        * prod((1 - a*b) / (1 - t*a*b) for a, b in combinations(x, 2))
        * prod((1 - t*a*b) * (1 - t*a/b) / ((1 - a*b) * (1 - a/b))
               for a in x for b in y)
    )


def multiply(left, right, order):
    result = [F(0)] * (min(order, len(left) + len(right) - 2) + 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right[:len(result) - i]):
            result[i+j] += a*b
    return result


def entry_series(t, u, y, order):
    # Multiply the four denominators as written in Eq. (66).
    denominator = [F(1)]
    for rate in (y, 1/y, t*y, t/y):
        denominator = multiply(denominator, [F(1), -rate], 4)
    numerator = (1 - u, (u - t) * (y + 1/y), t*t - u)
    result = []
    for k in range(order + 1):
        forcing = numerator[k] if k < len(numerator) else 0
        result.append(forcing - sum(denominator[i] * result[k-i]
                                    for i in range(1, min(4, k) + 1)))
    return result


def rhs_on_ray(x, y, t, u, boundary):
    """Constant and linear coefficients with x replaced by s*x."""
    n = len(x)
    vanishing_order = n * (n - 1) // 2
    order = vanishing_order + 1
    series = [entry_series(t, u, b, order) for b in y]
    powers = [[a**k for k in range(order + 1)] for a in x]
    rows = [[[coefficient * power for coefficient, power in zip(column, row)]
             for column in series] for row in powers]
    det = [F(0)] * (order + 1)
    for sign, p in signed_permutations(n):
        term = [F(sign)]
        for i, j in enumerate(p):
            term = multiply(term, rows[i][j], order)
        for k, coefficient in enumerate(term):
            det[k] += coefficient
    assert all(value == 0 for value in det[:vanishing_order])
    z = tuple(b + 1/b for b in y)
    divisor = vandermonde(x) * vandermonde(z)
    constant = det[vanishing_order] / divisor
    prefactor_linear = -(sum(boundary) + t * sum(z)) * sum(x)
    return constant, det[order] / divisor + prefactor_linear * constant


def lifted_one_box(y, t, T, boundary):
    """Generic q=0 evaluation of the empty and one-box lifted polynomials."""
    a, b, c, d = boundary
    E1 = sum(boundary)
    E3 = sum(prod(triple) for triple in combinations(boundary, 3))
    E4 = a*b*c*d
    r = T/t
    z = sum(v + 1/v for v in y)
    return F(1), z + (1 - T) * (r*E3 - E1) / ((1 - t) * (1 - r*r*E4))


def lhs_on_ray(x, y, t, u, boundary):
    n = len(x)
    empty, box = lifted_one_box(y, t, u*t**(n-1), boundary)
    return (pochhammer(u, t, n) * empty,
            pochhammer(u, t, n-1) * (1 - t) * sum(x) * box)


def predicted_gap_on_ray(x, t, u, boundary):
    n = len(x)
    r = u*t**(n-1)/t
    E1 = sum(boundary)
    E3 = sum(prod(triple) for triple in combinations(boundary, 3))
    E4 = prod(boundary)
    return (sum(x) * pochhammer(u, t, n) * (r*E3 - r*r*E4*E1)
            / (1 - r*r*E4))


def bc_amplitude(z, t, boundary, zeros, ones):
    """Venkateswaran Eq. (5) with auxiliary a=b=0, prior to symmetrizing."""
    n = len(z)
    positive = n - zeros
    vertex = prod(
        (prod(1 - r/v for r in boundary) if i < positive else 1)
        / (1 - 1/(v*v)) for i, v in enumerate(z)
    )
    pairs = prod((1 - t*b/a) * (1 - t/(a*b))
                 / ((1 - b/a) * (1 - 1/(a*b)))
                 for a, b in combinations(z, 2))
    return vertex * pairs / pochhammer(prod(boundary)*t**(2*zeros), t, ones)


def bc_ordinary(partition, y, t, boundary):
    """At u=t, specialize the lift and symmetrize the ordinary polynomial."""
    zeros = partition.count(0)
    ones = partition.count(1)
    normalization = prod(
        pochhammer(t, t, m) / (1 - t)**m for m in Counter(partition).values()
    )
    return sum(bc_amplitude(z, t, boundary, zeros, ones)
               * prod(v**k for v, k in zip(z, partition))
               for z in signed_tuples(y)) / normalization


def signed_tuples(y):
    for p in permutations(y):
        for exponents in product((-1, 1), repeat=len(y)):
            yield tuple(v**power for v, power in zip(p, exponents))


def ordinary_rank_two_cauchy(x, y, t, boundary):
    """Sum the full series at u=t by grouping rank-two partitions.

    The seven groups are empty, (1,0), (k,0), (1,1), (k,k),
    (k,1), and (k,l) with k>l. In groups with k alone, k>=2.
    In the last group l>=2. Each infinite group sums geometrically.
    """
    assert len(x) == len(y) == 2
    total = F(0)
    for a, b in permutations(x):
        hl_amplitude = (a - t*b)/(a - b)
        for z in signed_tuples(y):
            p, q = a*z[0], b*z[1]
            assert abs(p) < 1 and abs(p*q) < 1
            g = p*p/(1-p)
            h = (p*q)**2/(1-p*q)
            shape_classes = (
                (2, 0, (2,), 1),
                (1, 1, (1, 1), p),
                (1, 0, (1, 1), g),
                (0, 2, (2,), p*q),
                (0, 0, (2,), h),
                (0, 1, (1, 1), q*g),
                (0, 0, (1, 1), p*h/(1-p)),
            )
            for zeros, ones, multiplicities, geometric in shape_classes:
                normalization = prod(pochhammer(t, t, m)/(1-t)**m
                                     for m in multiplicities)
                total += (hl_amplitude * (1-t)**2 * geometric
                          * bc_amplitude(z, t, boundary, zeros, ones)
                          / normalization)
    return total


def rank_one_control(x, y, t):
    # Closed sum of (1-t) times the Weyl characters, including the empty one.
    a, b = x[0], y[0]
    return (1-t) * (b/(1-a*b) - (1/b)/(1-a/b)) / (b - 1/b)


def paired_values(left, right):
    with localcontext() as context:
        context.prec = 25
        decimal = Decimal(left.numerator) / Decimal(left.denominator)
    return {"lhs": str(left), "rhs": str(right), "lhs_minus_rhs": str(left-right),
            "lhs_decimal": str(decimal)}


def main():
    empty = (F(0),) * 4
    boundary = (F(1, 2), F(1, 3), F(1, 4), F(1, 5))
    t = F(1, 2)
    x = (F(1, 12), F(1, 15))
    y = (F(2), F(3))
    controls = {
        "Sp4_t_u_0": paired_values(unrefined_product(x, y, 0, empty),
                                   rhs(x, y, 0, 0, empty)),
        "BC1_t_u_0.31_zero_boundary": paired_values(
            rank_one_control((F(1, 8),), (F(3, 2),), F(31, 100)),
            rhs((F(1, 8),), (F(3, 2),), F(31, 100), F(31, 100), empty)),
        "rank2_u_0_four_boundaries": paired_values(unrefined_product(x, y, t, boundary),
                                                   rhs(x, y, t, 0, boundary)),
        "rank2_u_t_zero_boundary": paired_values(
            ordinary_rank_two_cauchy(x, y, t, empty), rhs(x, y, t, t, empty)),
    }
    assert all(case["lhs_minus_rhs"] == "0" for case in controls.values())
    direct = paired_values(ordinary_rank_two_cauchy(x, y, t, boundary),
                           rhs(x, y, t, t, boundary))
    assert F(direct["lhs_minus_rhs"]) != 0

    y_pool = (F(2), F(3), F(5), F(7), F(11), F(13))
    x_pool = tuple(F(1, 20+i) for i in range(6))
    generic = {}
    bench = []
    for n in range(1, 7):
        a, b = x_pool[:n], y_pool[:n]
        u = F(3, 7)
        start = process_time()
        right = rhs_on_ray(a, b, t, u, boundary)
        elapsed = process_time() - start
        bench.append({"rank": n, "permutations": factorial(n), "cpu_seconds": elapsed})
        left = lhs_on_ray(a, b, t, u, boundary)
        assert left[0] == right[0]
        assert left[1] - right[1] == predicted_gap_on_ray(a, t, u, boundary) != 0
        assert lifted_one_box(b, t, t**n, boundary)[1] == bc_ordinary(
            (1,) + (0,) * (n-1), b, t, boundary)
        if n in (2, 3):
            generic[str(n)] = {"x_direction": list(map(str, a)), "y": list(map(str, b)),
                               "constant": str(left[0]),
                               "linear": paired_values(left[1], right[1])}

    print(json.dumps({
        "common_rank_two_x": list(map(str, x)), "common_rank_two_y": list(map(str, y)),
        "t_except_BC1": str(t), "nonzero_boundary": list(map(str, boundary)),
        "controls": controls, "rank2_nonzero_x_u_t_counterexample": direct,
        "generic_u": str(F(3, 7)), "generic_ray_coefficients": generic,
        "raw_determinant_benchmarks": bench,
    }, indent=2))


if __name__ == "__main__":
    main()
