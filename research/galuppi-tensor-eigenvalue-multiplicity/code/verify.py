"""Recheck both controls and one stored pencil per ideal with rational elimination."""

from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
import json
from math import comb


def determinant(rows):
    a = [[Fraction(x) for x in row] for row in rows]
    scale = Fraction(1)
    for i, row in enumerate(a):
        if not row[i]:
            for j in range(i + 1, len(a)):
                if a[j][i]:
                    a[i], a[j] = a[j], a[i]
                    row = a[i]
                    scale = -scale
                    break
            else:
                return Fraction(0)
        pivot = row[i]
        scale *= pivot
        for lower in a[i + 1:]:
            if lower[i]:
                ratio = lower[i] / pivot
                lower[i:] = [x - ratio * y for x, y in zip(lower[i:], row[i:])]
    return scale


def evaluate(coefficients, point):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * point + coefficient
    return value


def check_quadrics(n, f, coefficients):
    monomials = list(combinations_with_replacement(range(n), n + 1))
    quadrics = list(combinations_with_replacement(range(n), 2))
    basis = {monomial: i for i, monomial in enumerate(monomials)}
    extra = []
    # Reverse the priority independently of the primary scan.
    contributions = []
    for row_index, monomial in enumerate(monomials):
        indices = [i for i in range(n) if monomial.count(i) >= 2]
        if len(indices) > 1:
            extra.append(row_index)
        i = indices[-1]
        multiplier = list(monomial)
        multiplier.remove(i)
        multiplier.remove(i)
        destinations = [basis[tuple(sorted(multiplier + list(q)))] for q in quadrics]
        contributions.append((i, destinations))
    checked = 0
    degree = n * 2 ** (n - 1)
    assert len(coefficients) == degree + 1
    for point in range(-1, -(degree + len(extra) + 2), -1):
        matrix = [[0 for _ in basis] for _ in basis]
        for j, (i, destinations) in enumerate(contributions):
            for column, value, q in zip(destinations, f[i], quadrics, strict=True):
                matrix[j][column] = value - (point if q == (i, i) else 0)
        extraneous = determinant([[matrix[i][j] for j in extra] for i in extra])
        if extraneous:
            assert determinant(matrix) == extraneous * evaluate(coefficients, point)
            checked += 1
            if checked == degree + 1:
                return checked
    raise AssertionError("insufficient nonsingular denominator samples")


def sylvester_transpose(a, b):
    # Transpose of the convolution map (for fixed degrees).
    m, n = len(a) - 1, len(b) - 1
    rows = []
    for coeff, count in ((a, n), (b, m)):
        for i in range(count):
            rows.append([0] * i + coeff + [0] * (count - 1 - i))
    return list(zip(*rows))


def check_binary(controls):
    g1, g2 = [1, -7, 14, -8], [1, 6, -25, -150]
    h1, h2 = [1, 4, 1, -6], [1, 3, -1, -3]
    assert determinant(sylvester_transpose(g2, [1, 0, -1])) == controls["res_g2_m2"]
    for s in range(-7, 0):
        p = [a - s * b for a, b in zip(h1, g1)]
        q = [a - s * b for a, b in zip(h2, g2)]
        assert determinant(sylvester_transpose(p, q)) == evaluate(controls["phi_1_plus_s"], s)
    print("Example 4.2: 7 independent exact evaluation points and binary resultant verified")


def check_embedded_example(data_path):
    record = json.loads((data_path / "embedded-example.json").read_text())
    # Last form is -lambda*x_5^2. The resultant is lambda^16 times the
    # square of the four-variable resultant on x_5 = 0.
    quadric_terms = list(combinations_with_replacement(range(5), 2))
    keep = [i for i, term in enumerate(quadric_terms) if 4 not in term]
    restricted = [[row[i] for i in keep] for row in record["f"][:4]]
    coefficients = [0] * 24 + [(-1) ** i * comb(8, i) for i in range(9)]
    count = check_quadrics(4, restricted, coefficients)
    assert record["coefficients"] == [0] * 64 + [(-1) ** i * comb(16, i) for i in range(17)]
    assert record["order"] == 64
    print(f"n=5 embedded line: reduction to n=4 verified at {count} exact points")


def main():
    data_path = Path(__file__).resolve().parents[1] / "data"
    record = json.loads((data_path / "results.json").read_text())
    check_binary(record["controls"]["example_4_2"])
    controls = record["controls"]["example_2_9"]
    count = check_quadrics(3, [[0, 0, 2, 0, 0, 0], [0] * 6, [0, 1, 0, 0, 0, 0]],
                           controls["phi_lambda"])
    print(f"Example 2.9: {count} independent exact evaluation points verified")
    for line in record["scan"]:
        case = line["cases"][0]
        count = check_quadrics(line["n"], case["f"], case["coefficients"])
        print(f"n={line['n']} {line['family']}: {count} independent exact evaluation points verified")

    check_embedded_example(data_path)


if __name__ == "__main__":
    main()
