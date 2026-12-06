#!/usr/bin/env python3
"""Probe a rational telescope in the single outer index of the 7_7 Habiro sum."""

import argparse
import json
from pathlib import Path


PRIME = 65537


def inv(x):
    return pow(x, -1, PRIME)


def tensor(a, b, scale):
    return [[scale * a[i//2][j//2] * b[i%2][j%2] % PRIME for j in range(4)]
            for i in range(4)]


def forward(u, v, x):
    b = u*u*v % PRIME
    following = u*x % PRIME
    z = v*inv(x) % PRIME
    e = [[x*(-u-2*b+b*(u+1)*x), b*x*(1-x)**2*(1-u*v*x)], [1, 0]]
    trailing = 1-u*v*x
    w = [[2*following*(z-1), (following+1)*trailing],
         [(following+1)*(z-1), 2*trailing]]
    return tensor(e, w, -inv(u*v*(following-1)**3))


def backward(u, v, x):
    d = inv(1-v*x)
    e = [[1, -u*v*(1-x)**2], [-inv(x)*d, u*v*(x-2)*d]]
    w = [[0, 1], [(v*inv(x)-1)*d, (2-2*v)*d]]
    return tensor(e, w, x)


def recurrence(terms, u, v):
    q = inv(u)
    y = pow(u, 5, PRIME)*inv(v) % PRIME
    return [sum(c*pow(q, d, PRIME)*pow(y, e, PRIME) for d, e, c in row) % PRIME
            for row in terms]


def residual(coeffs, u, v, x):
    relative_v = v*pow(u, -5, PRIME) % PRIME
    row = [coeffs[0], 0, 0, 0]
    for coeff in coeffs[1:]:
        matrix = backward(u, relative_v, x)
        row = [sum(row[i]*matrix[i][j] for i in range(4)) % PRIME for j in range(4)]
        row[0] = (row[0]+coeff) % PRIME
        relative_v = relative_v*u % PRIME
    return row



def denominator(u, v, x, multiplicity):
    value = 1
    for i in range(6):
        value = value * pow(1-v*x*pow(u, -i, PRIME), multiplicity, PRIME) % PRIME
    return value


def check_transfers(u, terms):
    """Check both transfer matrices on direct sums at nonsingular endpoints."""
    def e_pair(h, p):
        b = pow(u, h+2, PRIME)
        old, current = 0, 1
        for k in range(p):
            x = pow(u, k, PRIME)
            nxt = x*(-u-2*b+b*(u+1)*x)*current+b*x*(1-x)**2*(1-b*x*inv(u))*old
            old, current = current, nxt % PRIME
        return [current, old]

    def w_coeff(p, s):
        if s < 0:
            return 0
        poly = [1]+[0]*s
        for k in range(p+1):
            root = pow(u, k, PRIME)
            for _ in range(2):
                for j in range(1, s+1):
                    poly[j] = (poly[j]+root*poly[j-1]) % PRIME
        return poly[s]

    def state(h, p):
        e = e_pair(h, p)
        w = [w_coeff(p, h-p), w_coeff(p, h-p-1)]
        return [a*b*pow(u, -(h+1)*p, PRIME) % PRIME for a in e for b in w]

    def product(matrix, column):
        return [sum(a*b for a, b in zip(row, column)) % PRIME for row in matrix]

    for h in range(6, 12):
        v = pow(u, h, PRIME)
        coeffs = recurrence(terms, u, v)
        for p in range(h+1):
            x = pow(u, p, PRIME)
            actual = state(h, p)
            assert product(forward(u, v, x), actual) == state(h, p+1), (h, p)
            if p:
                assert product(backward(u, v, x), actual) == state(h-1, p), (h, p)
                value = sum(a*b for a, b in zip(residual(coeffs, u, v, x), actual)) % PRIME
                assert value == sum(c*state(h-6+j, p)[0] for j, c in enumerate(coeffs)) % PRIME


def fit(u, v, coeffs, degree_low, degree_high, multiplicity):
    count = degree_high-degree_low+1
    columns = 4*count
    pivots = {}
    accepted = 0
    for x in range(1, PRIME):
        ux = u*x % PRIME
        try:
            a = forward(u, v, x)
            target = residual(coeffs, u, v, x)
            left_inv = inv(denominator(u, v, x, multiplicity))
            right_inv = inv(denominator(u, v, ux, multiplicity))
        except ValueError:
            continue
        accepted += 1
        powers = [pow(x, degree, PRIME)*left_inv % PRIME
                  for degree in range(degree_low, degree_high+1)]
        next_powers = [pow(ux, degree, PRIME)*right_inv % PRIME
                       for degree in range(degree_low, degree_high+1)]
        for slot in range(4):
            row = [((a[i][slot]*next_powers[k]) - (powers[k] if i == slot else 0)) % PRIME
                   for i in range(4) for k in range(count)]+[target[slot]]
            for j in range(columns):
                if not row[j]:
                    continue
                if j not in pivots:
                    scale = inv(row[j])
                    pivots[j] = [value*scale % PRIME for value in row]
                    break
                factor = row[j]
                prior = pivots[j]
                for k in range(j, columns+1):
                    row[k] = (row[k]-factor*prior[k]) % PRIME
            else:
                if row[-1]:
                    return False, len(pivots), accepted, None
        if accepted >= columns//4 + 30:
            solution = [0]*columns
            for j in sorted(pivots, reverse=True):
                row = pivots[j]
                solution[j] = (row[-1]-sum(row[k]*solution[k] for k in range(j+1, columns))) % PRIME
            return True, len(pivots), accepted, [solution[i:i+count] for i in range(0, columns, count)]
    raise RuntimeError("too few regular samples")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=int, default=81)
    parser.add_argument("--meridian", type=int, default=7)
    parser.add_argument("--minimum", type=int, default=-20)
    parser.add_argument("--maximum", type=int, default=50)
    parser.add_argument("--multiplicity", type=int, default=2)
    args = parser.parse_args()
    u, v = args.base, args.meridian
    terms = json.loads(Path("data/stage3-habiro77.json").read_text())["coefficients_by_shift"]
    check_transfers(u, terms)
    coeffs = recurrence(terms, u, v)
    assert any(coeffs)
    result, rank, points, solution = fit(u, v, coeffs, args.minimum, args.maximum, args.multiplicity)
    support = [[j+args.minimum for j, c in enumerate(row) if c] for row in solution] if solution else None
    if support:
        support = [[min(row), max(row)] if row else [] for row in support]
    print(json.dumps({"prime": PRIME, "u": u, "v": v,
                      "exponents": [args.minimum, args.maximum], "pole_multiplicity": args.multiplicity,
                      "rank": rank, "sample_points": points, "target_in_span": result, "support": support}))


if __name__ == "__main__":
    main()
