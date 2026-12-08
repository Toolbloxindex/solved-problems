"""Exact controls and a seeded check of rational tensor pencils.

The Macaulay quotient is evaluated only where its denominator is nonzero.
Interpolation uses the known degree bound on the resultant, over Q.
"""

import argparse
from fractions import Fraction
from itertools import product
from math import prod
import json
import random
from statistics import median
import time


def monomials(n, degree):
    if n == 1:
        yield (degree,)
        return
    for first in range(degree, -1, -1):
        for rest in monomials(n - 1, degree - first):
            yield (first, *rest)


def det(rows):
    matrix = [list(row) for row in rows]
    size = len(matrix)
    if size == 0:
        return 1
    sign, previous = 1, 1
    for k in range(size - 1):
        pivot_row = next((i for i in range(k, size) if matrix[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            matrix[k], matrix[pivot_row] = matrix[pivot_row], matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k + 1, size):
            row = matrix[i]
            for j in range(k + 1, size):
                value = pivot * row[j] - row[k] * matrix[k][j]
                row[j], remainder = divmod(value, previous)
                assert remainder == 0
            row[k] = 0
        previous = pivot
    return sign * matrix[-1][-1]


def sylvester(first, second):
    # Descending powers, with degrees fixed by list lengths.
    m, n = len(first) - 1, len(second) - 1
    rows = []
    for coefficients, shifts in ((first, n), (second, m)):
        for i in range(shifts):
            rows.append([0] * i + list(coefficients) + [0] * (shifts - 1 - i))
    return det(rows)


def interpolate(samples):
    coefficients = [Fraction(samples[0][1])]
    basis = [1]
    for i, (x, y) in enumerate(samples[1:], 1):
        previous_x = samples[i - 1][0]
        basis = [-previous_x * basis[0]] + [
            left - previous_x * right for left, right in zip(basis, basis[1:])
        ] + [basis[-1]]
        value = sum(c * x**j for j, c in enumerate(coefficients))
        term = (y - value) / sum(c * x**j for j, c in enumerate(basis))
        coefficients.append(Fraction(0))
        coefficients = [c + term * b for c, b in zip(coefficients, basis)]
    assert all(c.denominator == 1 for c in coefficients)
    return [int(c) for c in coefficients]


class Macaulay:
    def __init__(self, n, d, reverse_priority=False):
        self.degree = n * d ** (n - 1)
        columns = list(monomials(n, n * (d - 1) + 1))
        index = {alpha: i for i, alpha in enumerate(columns)}
        self.rows, self.extraneous = [], []
        for j, alpha in enumerate(columns):
            eligible = [i for i, exponent in enumerate(alpha) if exponent >= d]
            if len(eligible) > 1:
                self.extraneous.append(j)
            i = eligible[-1] if reverse_priority else eligible[0]
            beta = list(alpha)
            beta[i] -= d
            locations = [
                index[tuple(a + b for a, b in zip(beta, gamma))]
                for gamma in monomials(n, d)
            ]
            self.rows.append((i, locations))

    def value(self, forms):
        matrix = [[0] * len(self.rows) for _ in self.rows]
        for row, (i, locations) in zip(matrix, self.rows):
            for j, coefficient in zip(locations, forms[i], strict=True):
                row[j] = coefficient
        extra = self.extraneous
        denominator = det([[matrix[i][j] for j in extra] for i in extra])
        if denominator == 0:
            return None
        result, remainder = divmod(det(matrix), denominator)
        assert remainder == 0
        return result

    def pencil(self, f, g):
        samples = []
        # A nonzero denominator has at most len(extraneous) zeros.
        for x in range(self.degree + 2 + len(self.extraneous)):
            forms = [[a - x * b for a, b in zip(p, q, strict=True)]
                     for p, q in zip(f, g, strict=True)]
            value = self.value(forms)
            if value is not None:
                samples.append((x, value))
                if len(samples) == self.degree + 2:
                    break
        if len(samples) <= self.degree + 1:
            raise ValueError("the Macaulay denominator vanishes along this pencil")
        coefficients = interpolate(samples[:-1])
        x, extra_value = samples[-1]
        assert sum(c * x**i for i, c in enumerate(coefficients)) == extra_value
        return coefficients


def forms(n, d, *expressions):
    # Each expression maps sorted variable-index strings to coefficients.
    indices = ["".join(str(i) * e for i, e in enumerate(alpha))
               for alpha in monomials(n, d)]
    assert all(set(expression) <= set(indices) for expression in expressions)
    return [[expression.get(word, 0) for word in indices] for expression in expressions]


def coordinate_powers(n, d):
    return forms(n, d, *({str(i) * d: 1} for i in range(n)))


def order(coeffs):
    return next(i for i, coefficient in enumerate(coeffs) if coefficient)


def controls():
    g1, g2 = [1, -7, 14, -8], [1, 6, -25, -150]
    m1, m2 = [1, 1, -2], [1, 0, -1]
    h_m1, h_m2 = [1, 4, 1, -6], [1, 3, -1, -3]
    assert sylvester(g1, g2) == prod((x + 5) * (x - 5) * (x + 6) for x in (1, 2, 4))
    assert sylvester(g2, m2) == (25 - 1) ** 2 * (36 - 1)
    assert sylvester(m1, m2) == 0  # common factor x-y (see the displayed factors).
    cubic = interpolate([
        (x, sylvester([a - x * b for a, b in zip(h_m1, g1)],
                      [a - x * b for a, b in zip(h_m2, g2)]))
        for x in range(7)
    ])
    assert cubic == [0, 0, -116928, -3046176, -39145680, 44848944, -2540160]
    f, g = forms(3, 2, {"02": 2}, {}, {"01": 1}), coordinate_powers(3, 2)
    quadratic = Macaulay(3, 2).pencil(f, g)
    assert quadratic == Macaulay(3, 2, reverse_priority=True).pencil(f, g)
    assert quadratic == [0] * 12 + [1]
    return {"example_4_2": {"res_g2_m2": sylvester(g2, m2), "phi_1_plus_s": cubic,
                            "order": order(cubic), "gcd_degree": 2},
            "example_2_9": {"phi_lambda": quadratic, "order": order(quadratic)}}


def families(n):
    if n == 3:
        return [
            ("smooth_conic", ({"02": 1, "11": -1}, {}, {}), 3, 8),
            ("line_and_point", ({"01": 1}, {"02": 1}, {}), 3, 5),
            ("line_with_embedded_point", ({"00": 1}, {"01": 1}, {}), 3, 4),
            ("fat_point", ({"00": 1}, {"01": 1}, {"11": 1}), 3, 3),
            ("unsaturated_line", ({"00": 1}, {"01": 1}, {"02": 1}), 2, 4),
        ]
    return [
        ("line_with_embedded_point", ({"02": 1}, {"03": 1}, {"22": 1}, {"33": 1}), 4, 4),
        ("fat_point", ({"00": 1}, {"11": 1}, {"22": 1}, {}), 4, 8),
    ]


def mix(rows, rng):
    result = [p[:] for p in rows]
    for i, j in product(range(len(rows)), repeat=2):
        if i != j:
            scalar = rng.randrange(-2, 3)
            result[i] = [a + scalar * b for a, b in zip(result[i], result[j])]
    return result


def scan(n, samples):
    rng = random.Random(471290 + n)
    d = 2
    macaulay = Macaulay(n, d)
    g = coordinate_powers(n, d)
    assert macaulay.value(g) == 1
    for name, ideal, span, bound in families(n):
        seed_forms = forms(n, d, *ideal)
        records, times = [], []
        for _ in range(samples):
            f = mix(seed_forms, rng)
            start = time.process_time()
            coeffs = macaulay.pencil(f, g)
            times.append(time.process_time() - start)
            assert coeffs[-1] == (-1) ** macaulay.degree
            value = order(coeffs)
            assert value >= max(span, bound), (n, name, f, g, coeffs)
            records.append({"f": f, "coefficients": coeffs, "order": value})
        yield {"n": n, "d": d, "family": name, "span": span,
               "component_bound": bound, "size": len(macaulay.rows),
               "extra_size": len(macaulay.extraneous), "degree": macaulay.degree,
               "cases": records}, {"n": n, "family": name,
                                   "samples": samples, "median_cpu_s": median(times)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=24)
    parser.add_argument("--timings", action="store_true")
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("--samples must be positive")
    result = {"controls": controls(), "seed_base": 471290, "scan": []}
    timings = []
    for n in (3, 4):
        for family, timing in scan(n, args.samples):
            result["scan"].append(family)
            timings.append(timing)
    if args.timings:
        result["timings"] = timings
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
