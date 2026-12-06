#!/usr/bin/env python3
"""Look for a finite-field obstruction to right factors of a candidate operator."""

import argparse
import json
from pathlib import Path

import reconstruct77 as poly

P = 65537


def matrix_product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) % P for col in zip(*b)] for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def characteristic(matrix):
    result = [1]
    current = identity(len(matrix))
    for k in range(1, len(matrix)+1):
        current = matrix_product(matrix, current)
        coefficient = -sum(current[i][i] for i in range(len(matrix))) * pow(k, -1, P) % P
        result.insert(0, coefficient)
        for i in range(len(matrix)):
            current[i][i] = (current[i][i]+coefficient) % P
    return result


def power_mod(base, exponent, modulus):
    result = [1]
    while exponent:
        if exponent & 1:
            result = poly.divide(poly.product(result, base), modulus)[1]
        exponent //= 2
        if exponent:
            base = poly.divide(poly.product(base, base), modulus)[1]
    return result


def factor_degrees(f):
    derivative = [(i*c) % P for i, c in enumerate(f[1:], 1)]
    if len(poly.gcd(f, derivative)) > 1:
        return None
    step = [0, 1]
    remaining = f
    degrees = []
    degree = 1
    while 2*degree < len(remaining):
        step = power_mod(step, P, remaining)
        part = poly.gcd(remaining, poly.plus(step, [0, 1], -1))
        if len(part) > 1:
            assert (len(part)-1) % degree == 0
            degrees.extend([degree] * ((len(part)-1)//degree))
            remaining, remainder = poly.divide(remaining, part)
            assert not remainder
        degree += 1
    if len(remaining) > 1:
        degrees.append(len(remaining)-1)
    return degrees


def specialize(terms, q):
    result = []
    for row in terms:
        coefficients = [0] * (1+max(e for _, e, _ in row))
        for k, e, c in row:
            coefficients[e] = (coefficients[e]+c*pow(q, k, P)) % P
        result.append(poly.trim(coefficients))
    return result


def monodromy(coefficients, q, meridian, order):
    n = len(coefficients)-1
    current = identity(n)
    point = meridian
    for _ in range(order):
        values = [poly.evaluate(row, point) for row in coefficients]
        if not values[0] or not values[-1]:
            return None
        inverse = -pow(values[-1], -1, P)
        last = [sum(a*b for a, b in zip(values, col))*inverse % P for col in zip(*current)]
        current = current[1:] + [last]
        point = point*q % P
    assert point == meridian
    return characteristic(current)


def search(terms):
    possible = {4, 5, 7}
    witnesses = []
    for order in (2, 4, 8, 16, 32, 64, 128):
        q = pow(3, (P-1)//order, P)
        coefficients = specialize(terms, q)
        for meridian in range(2, 41):
            f = monodromy(coefficients, q, meridian, order)
            if not f:
                continue
            degrees = factor_degrees(f)
            if not degrees:
                continue
            subset_sums = {0}
            for d in degrees:
                subset_sums |= {d+x for x in subset_sums}
            filtered = possible & subset_sums
            if filtered != possible or not any(row['order'] == order for row in witnesses):
                witnesses.append({'order': order, 'q': q, 'Q': meridian, 'characteristic': f,
                                  'factor_degrees': degrees, 'remaining': sorted(filtered)})
            possible = filtered
            if not possible:
                return witnesses
    return witnesses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operator', type=Path)
    args = parser.parse_args()
    terms = json.loads(args.operator.read_text())['coefficients_by_shift']
    print(json.dumps(search(terms), separators=(',', ':')))


if __name__ == '__main__':
    main()
