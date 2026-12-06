#!/usr/bin/env python3
"""Exact classical boundary norm for two-bridge knots, over Z[M, M^-1]."""

import argparse
import json
from math import gcd
from pathlib import Path


# Laurent polynomials in the meridian, represented by exponent -> coefficient.
ONE = {0: 1}


def add(left, right, scale=1, shift=0):
    out = left.copy()
    for degree, coefficient in right.items():
        if shift:
            degree += shift
        value = out.get(degree, 0) + scale * coefficient
        if value:
            out[degree] = value
        else:
            out.pop(degree, None)
    return out


def multiply(left, right):
    out = {}
    for i, a in left.items():
        for j, b in right.items():
            out[i + j] = out.get(i + j, 0) + a * b
    return {i: a for i, a in out.items() if a}


# Polynomials in the Riley variable, ascending coefficients.
def sum_product(left, right, accumulator):
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            if a and b:
                accumulator[i + j] = add(accumulator[i + j], multiply(a, b))


def trim(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def matmul(left, right):
    result = []
    for i in range(2):
        for j in range(2):
            cell = [{} for _ in range(max(len(left[2 * i + k]) +
                                           len(right[2 * k + j]) for k in range(2)))]
            for k in range(2):
                sum_product(left[2 * i + k], right[2 * k + j], cell)
            result.append(trim(cell))
    return result


def reduce_monic(poly, modulus):
    """Reduce a polynomial by a monic polynomial in the same variable."""
    poly = poly.copy()
    degree = len(modulus) - 1
    for top in range(len(poly) - 1, degree - 1, -1):
        coefficient = poly.pop()
        if coefficient:
            for j, factor in enumerate(modulus[:-1], top - degree):
                poly[j] = add(poly[j], multiply(coefficient, factor), -1)
    return trim(poly)


def riley_longitude(p, q):
    """Use Yoon §3 and Jo–Kim §7, with y the lower-left entry of b."""
    if not (p > 1 and p % 2 and q % 2 and -p < q < p and gcd(p, q) == 1):
        raise ValueError("expected a pair of coprime odd Schubert parameters")
    signs = [1 - 2 * ((i * q // p) % 2) for i in range(1, p)]
    letters = []
    for i, sign in enumerate(signs):
        letter = [[{sign: 1}], [], [], [{-sign: 1}]]
        if i % 2 == 0:
            letter[1] = [{0: sign}]
        else:
            letter[2] = [{}, {0: sign}]
        letters.append(letter)
    word = reversed_word = [[ONE], [], [], [ONE]]
    for letter in letters:
        word = matmul(word, letter)
        reversed_word = matmul(letter, reversed_word)
    w11, w12 = word[:2]
    riley = [{} for _ in range(max(len(w11), len(w12)))]
    for i, coefficient in enumerate(w11):
        riley[i] = coefficient
    for i, coefficient in enumerate(w12):
        riley[i] = add(add(riley[i], coefficient, -1, 1), coefficient, 1, -1)
    trim(riley)
    assert len(riley) - 1 == (p - 1) // 2 and riley[-1] in (ONE, {0: -1})
    if riley[-1] != ONE:
        riley = [add({}, coefficient, -1) for coefficient in riley]
    a = [[{1: 1}], [ONE], [], [{-1: 1}]]
    b = [[{1: 1}], [], [{}, ONE], [{-1: 1}]]
    for left, right in zip(matmul(word, a), matmul(b, word)):
        difference = [{} for _ in range(max(len(left), len(right)))]
        for i, row in enumerate(left):
            difference[i] = row
        for i, row in enumerate(right):
            difference[i] = add(difference[i], row, -1)
        assert not reduce_monic(difference, riley)
    peripheral = matmul(reversed_word, word)
    assert not reduce_monic(peripheral[2], riley)
    shift = -2 * sum(signs)
    longitude = reduce_monic([add({}, coef, shift=shift) for coef in peripheral[0]], riley)
    # Simultaneous eigenlines occur only at u=0 or u=-(M-M^-1)^2 generically.
    reducible = {-2: -1, 0: 2, 2: -1}
    evaluation = {}
    for row in reversed(riley):
        evaluation = add(multiply(evaluation, reducible), row)
    assert riley[0] and evaluation and longitude
    return riley, longitude


def newton(sums):
    """Return descending coefficients from power sums s_1,...,s_n."""
    coefficients = [ONE]
    for k in range(1, len(sums) + 1):
        numerator = {}
        for i in range(k):
            numerator = add(numerator, multiply(coefficients[i], sums[k - 1 - i]), -1)
        assert all(coefficient % k == 0 for coefficient in numerator.values())
        coefficients.append({i: value // k for i, value in numerator.items()})
    return coefficients


def boundary_norm(riley, longitude):
    """Norm of L-longitude, using traces of powers of multiplication."""
    n = len(riley) - 1
    traces_y = [{0: n}]
    for k in range(1, n):
        trace = add({}, riley[n - k], -k)
        for i in range(1, k):
            trace = add(trace, multiply(riley[n - i], traces_y[k - i]), -1)
        traces_y.append(trace)
    power = [ONE]
    traces_longitude = []
    for _ in range(n):
        product = [{} for _ in range(len(power) + len(longitude) - 1)]
        sum_product(power, longitude, product)
        power = reduce_monic(product, riley)
        trace = {}
        for coefficient, trace_y in zip(power, traces_y):
            trace = add(trace, multiply(coefficient, trace_y))
        traces_longitude.append(trace)
    return list(reversed(newton(traces_longitude)))


def canonical(poly):
    offsets = [i for row in poly for i in row]
    sign = 1 if poly[-1][max(poly[-1])] > 0 else -1
    return [add({}, row, sign, -min(offsets)) for row in poly]


def terms(poly):
    return [[j, i, coefficient] for j, row in enumerate(poly)
            for i, coefficient in sorted(row.items())]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    riley, longitude = riley_longitude(args.p, args.q)
    norm = boundary_norm(riley, longitude)
    assert norm[-1] == ONE and len(norm[0]) == 1 and abs(next(iter(norm[0].values()))) == 1
    result = {"schubert": [args.p, args.q], "riley": terms(riley),
              "longitude": terms(longitude), "norm": terms(canonical(norm))}
    args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(f"b({args.p},{args.q}): degree {len(norm)-1}, {len(result['norm'])} norm terms")


if __name__ == "__main__":
    main()
