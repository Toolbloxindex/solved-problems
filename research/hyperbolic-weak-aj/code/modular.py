#!/usr/bin/env python3
"""Finite-field Jones recurrence and exterior-power probes for known controls."""

import argparse
from itertools import combinations
import json
from math import comb
from pathlib import Path
import random
from time import process_time

from classical import add, multiply
from compare import DATA, monic, polynomial, quotient, reverse

PRIME = 65537


def rank_kernel(rows, columns):
    """Return echelon pivots and a kernel vector when the nullity is one."""
    pivots = {}
    for original in rows:
        row = [x % PRIME for x in original]
        for col in range(columns):
            value = row[col]
            if not value:
                continue
            if col not in pivots:
                inverse = pow(value, -1, PRIME)
                pivots[col] = [x * inverse % PRIME for x in row[col:]]
                break
            row[col:] = [(a - value*b) % PRIME for a, b in zip(row[col:], pivots[col])]
    if len(pivots) != columns - 1:
        return len(pivots), None
    free = next(i for i in range(columns) if i not in pivots)
    kernel = [0] * columns
    kernel[free] = 1
    for col, row in sorted(pivots.items(), reverse=True):
        kernel[col] = -sum(a*b for a, b in zip(row[1:], kernel[col+1:])) % PRIME
    return len(pivots), kernel


def guess(sequence, q, order, degree, training):
    start = [pow(q, i, PRIME) for i in range(len(sequence))]
    rows = [[sequence[n+j]*pow(start[n], e, PRIME) % PRIME
             for j in range(order+1) for e in range(degree+1)]
            for n in range(len(sequence)-order)]
    rank, kernel = rank_kernel(rows[:training], (order+1)*(degree+1))
    if kernel is not None:
        assert all(sum(a*b for a, b in zip(row, kernel)) % PRIME == 0 for row in rows[training:])
    return rank, kernel


def c_coefficients_74(q, count):
    # Garoufalidis–Koutschan §2, equation (4), evaluated as a finite sum.
    factorial = [1]
    for i in range(1, 2*count+1):
        factorial.append(factorial[-1]*(1-pow(q, i, PRIME)) % PRIME)
    out = []
    for n in range(count):
        value = 0
        for k in range(n+1):
            exponent = (k*(k-1)+n*(n+3))//2 + 2*k*(k+1)
            term = pow(q, exponent, PRIME)*(1-pow(q, 2*k+1, PRIME))*factorial[n]
            bottom = factorial[n-k]*factorial[n+k+1] % PRIME
            value += (-1)**(n+k)*term*pow(bottom, -1, PRIME)
        out.append((-1)**n * value**2 * pow(q, -n*(n+3)//2, PRIME) % PRIME)
    return out


def habiro_74(q):
    # Acuña §5.3, coefficients in Q after fixing q.
    f = {0: 1, 1: -q**3, 2: q**5*(1+q)}
    g = {0: 1, 1: -q**2, 2: q**3*(1+q)}
    h = {0: 1, 1: -q**2*(1+q), 2: q**3*(1+q+2*q*q+q**3),
         3: -q**6*(1+q+q*q), 4: q**8*(1+q+q*q)}
    return [multiply(f, {1: q*q, 2: -q**3*(q+2), 3: q**4*(1+2*q), 4: -q**6}),
            multiply(multiply(g, h), {0: 1, 1: -q*q}),
            add({}, multiply(f, h), -q**4, 2), add({}, g, -q**20, 7)]


def interpolate(points, samples):
    """Interpolate rows of coefficients via Newton divided differences."""
    columns = len(samples[0])
    differences = [row.copy() for row in samples]
    for k in range(1, len(points)):
        for i in range(len(points)-1, k-1, -1):
            inverse = pow(points[i]-points[i-k], -1, PRIME)
            differences[i] = [(a-b)*inverse % PRIME for a, b in zip(differences[i], differences[i-1])]
    coefficients = [{} for _ in range(columns)]
    basis = {0: 1}
    for point, row in zip(points, differences):
        for j, coefficient in enumerate(row):
            coefficients[j] = add(coefficients[j], basis, coefficient)
        basis = multiply(basis, {0: -point, 1: 1})
    return [{i: ((x + PRIME//2) % PRIME) - PRIME//2 for i, x in row.items() if x % PRIME}
            for row in coefficients]


def shifted(poly, count):
    return {(i+count*j, j): c for (i, j), c in poly.items()}


def bivariate_product(left, right):
    result = {}
    for (i, j), a in left.items():
        for (k, m), b in right.items():
            degree = i+k, j+m
            result[degree] = result.get(degree, 0) + a*b
    return {degree: c for degree, c in result.items() if c}


def exact_habiro_identity(reconstructed):
    # In the mirror convention c(n+2)=-a(n)c(n+1)-b(n)c(n).
    a = {(-3,-1): 1, (-4,-1): 1, (-5,-2): -1, (-7,-3): 1}
    b = {(-6,-2): 1, (-7,-3): -1}
    initial = [{(0,0): 1}, {}], [{}, {(0,0): 1}]
    vectors = list(initial)
    for n in range(2):
        vectors.append([add(bivariate_product(shifted(a,n), vectors[n+1][i]),
                            bivariate_product(shifted(b,n), vectors[n][i]))
                        for i in range(2)])
        vectors[-1] = [add({}, entry, -1) for entry in vectors[-1]]
    residuals = [{}, {}, {}]
    for j, (left, right) in enumerate(vectors):
        coefficient = {(i,e): c for e, row in enumerate(reconstructed[10*j:10*(j+1)])
                       for i, c in row.items()}
        gauge = {(j*(j+3)//2,j): (-1)**j}
        weight = bivariate_product(coefficient, gauge)
        for k, (first, second) in enumerate(((left,left),(left,right),(right,right))):
            residuals[k] = add(residuals[k], bivariate_product(weight, bivariate_product(first, second)))
    return residuals == [{}, {}, {}]


def check_guess():
    records = []
    samples = []
    points = [q for q in range(2, 40) if q not in (31, 37) and pow(q, 128, PRIME) != 1][:25]
    for q in points + [31, 37]:
        values = c_coefficients_74(pow(q,-1,PRIME), 70)
        rank, kernel = guess(values, q, 3, 9, 47)
        expected = [row.get(e, 0) % PRIME for row in habiro_74(q) for e in range(10)]
        assert kernel is not None and expected[-1] and kernel[-1]
        scale = expected[-1]*pow(kernel[-1], -1, PRIME) % PRIME
        normalized = [x*scale % PRIME for x in kernel]
        assert normalized == expected
        samples.append(normalized)
        records.append({"q": q, "rank": rank, "columns": 40, "training": 47, "holdout": 20})
    reconstructed = interpolate(points, samples[:len(points)])
    for q, expected in zip((31,37), samples[len(points):]):
        assert [sum(c*pow(q, i, PRIME) for i, c in row.items()) % PRIME
                for row in reconstructed] == expected
    assert exact_habiro_identity(reconstructed)
    return {"q_fibres": records, "exact_symmetric_square_identity": True,
            "terms_q_Q_E": [[i,e,j,c] for j in range(4) for e in range(10)
                            for i,c in sorted(reconstructed[10*j+e].items())]}


def determinant(matrix):
    # Pivoting is required because early companion minors are mostly singular.
    matrix = [list(row) for row in matrix]
    det = 1
    for col in range(len(matrix)):
        pivot = next((idx for idx in range(col, len(matrix)) if matrix[idx][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
            det = -det
        value = matrix[col][col]
        det = det*value % PRIME
        inverse = pow(value, -1, PRIME)
        for idx in range(col+1, len(matrix)):
            scale = matrix[idx][col]*inverse % PRIME
            for j in range(col+1, len(matrix)):
                matrix[idx][j] = (matrix[idx][j] - scale*matrix[col][j]) % PRIME
    return det


def exterior_rows(order, wedge, coefficients_at):
    """Rows v_j of Acuña Thm. 14, from a finite-field fundamental matrix."""
    subsets = list(combinations(range(order), wedge))
    dimension = len(subsets)
    fundamental = [[int(i == j) for j in range(order)] for i in range(order)]
    for n in range(dimension+wedge-1-order):
        coefficients = coefficients_at(n)
        assert len(coefficients) == order+1 and coefficients[0] and coefficients[-1]
        leading_inverse = pow(coefficients[-1], -1, PRIME)
        fundamental.append([-leading_inverse * sum(coefficients[i]*fundamental[n+i][j]
                                                     for i in range(order)) % PRIME
                            for j in range(order)])
    return [[determinant([[fundamental[j+i][col] for col in subset] for i in range(wedge)])
             for subset in subsets] for j in range(dimension)]


def check_published_74():
    input_data = json.loads((DATA / "gk-74.json").read_text())
    published = input_data["coefficients_by_shift"]
    recorded = json.loads((DATA / "comparison.json").read_text())["7_4"]["A"]
    full = polynomial(recorded)
    # Divide by L-1, then compare the nonabelian polynomial at Q=M^2.
    a = quotient(full, [{0: -1}, {0: 1}])
    specialization = []
    for block in published:
        row = {}
        for _, j, coefficient in block:
            row = add(row, {2*j: coefficient})
        specialization.append(row)
    matching = [is_inverse for is_inverse, poly in ((False, a), (True, reverse(a)))
                if [multiply(row, specialization[-1]) for row in monic(poly)] == specialization]
    assert len(matching) == 1
    witnesses = []
    for q, x in ((3, 5), (5, 7)):
        def evaluate(block, point):
            return sum(c*pow(q,i,PRIME)*pow(point,j,PRIME) for i,j,c in block) % PRIME

        def coefficients(n):
            point = x*pow(q, n, PRIME) % PRIME
            return [evaluate(block, point) for block in published]

        cyclotomic = c_coefficients_74(q, 36)
        jones = [0]
        for n in range(1, 37):
            product = total = 1
            centre = pow(q,n,PRIME) + pow(q,-n,PRIME)
            for k in range(1, n):
                product = product*(centre-pow(q,k,PRIME)-pow(q,-k,PRIME)) % PRIME
                total = (total+product*cyclotomic[k]) % PRIME
            jones.append(total)
        for n in range(1, 32):
            point = pow(q,n,PRIME)
            residual = evaluate(input_data["standalone_term"],point)
            residual += sum(evaluate(block,point)*jones[n+j] for j,block in enumerate(published))
            assert residual % PRIME == 0

        for wedge in (2, 3):
            rows = exterior_rows(5, wedge, coefficients)
            dimension = len(rows)
            det = determinant(rows)
            assert det != 0
            witnesses.append({"q": q, "Q": x, "wedge": wedge, "dimension": dimension,
                              "casoratian_rows_determinant": det})
    return {"q1_boundary_identity": True, "invert_Riley_longitude_for_GK": matching[0],
            "casoratian_witnesses": witnesses, "inhomogeneous_windows_per_q": 31}


def synthetic_probe(order, wedge):
    randomizer = random.Random(5701 + order)
    coefficient_polynomials = [[randomizer.randrange(1, PRIME) for _ in range(12)]
                               for _ in range(order)]

    def coefficients(index):
        point = pow(3, index+1, PRIME)
        return [sum(c*pow(point, e, PRIME) for e, c in enumerate(row)) % PRIME
                for row in coefficient_polynomials] + [1]

    start = process_time()
    rows = exterior_rows(order, wedge, coefficients)
    generated = process_time()
    rank, _ = rank_kernel(rows, len(rows))
    return {"order": order, "wedge": wedge, "dimension": comb(order, wedge), "rank": rank,
            "minors_cpu_s": round(generated-start, 6), "rank_cpu_s": round(process_time()-generated, 6)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = {"prime": PRIME, "habiro_74": check_guess(),
              "published_74": check_published_74(),
              "synthetic_exterior": [synthetic_probe(order, wedge)
                                     for order, wedge in ((5,2), (5,3), (8,2), (8,3),
                                                          (11,2), (11,3), (13,2), (13,3),
                                                          (11,4), (11,5))]}
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    for row in result["synthetic_exterior"]:
        print(row)


if __name__ == "__main__":
    main()
