#!/usr/bin/env python3
"""Exact replay of the cubic witness and finite checks of the general estimates."""

from fractions import Fraction as Q
from itertools import product
from math import comb


def mul(left, right):
    out = [Q(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


def power(poly, exponent):
    out = [Q(1)]
    for _ in range(exponent):
        out = mul(out, poly)
    return out


def solve(matrix, target):
    n = len(target)
    rows = [[*map(Q, row), Q(value)] for row, value in zip(matrix, target)]
    determinant = Q(1)
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            determinant = -determinant
        value = rows[j][j]
        determinant *= value
        rows[j] = [entry / value for entry in rows[j]]
        for i in range(n):
            if i != j:
                value = rows[i][j]
                rows[i] = [a - value * b for a, b in zip(rows[i], rows[j])]
    return determinant, tuple(row[-1] for row in rows)


def cubic_witness():
    r, s = 6, 2
    weights = (-1, 2, -1)
    base = [[Q(0), c, b, 1] for c, b in zip((0, 0, -5), (0, 1, 2))]
    exponents = range(3 * r - 3, 3 * r - 6, -1)
    powers = [power(p, r) for p in base]
    derivatives = [power(p, r - 1) for p in base]
    matrix = [[r * w * p[k] for w, p in zip(weights, derivatives)] for k in exponents]
    target = [-sum(w * p[k] for w, p in zip(weights, powers)) for k in exponents]
    _, shifts = solve(matrix, target)
    assert shifts == (Q(153, 2), Q(227, 4), Q(67))
    for p, shift in zip(base, shifts):
        p[0] = shift
    residual = [sum(w * p[k] for w, p in zip(weights, map(lambda p: power(p, r), base)))
                for k in range(3 * r + 1)]
    assert all(value == 0 for value in residual[3 * r - 5:])
    ratios = []
    for j in range(r - 2, 0, -1):
        powers = [power(p, j) for p in base]
        exponents = range(3 * j, 3 * j - 3, -1)
        det, xs = solve([[p[k] for p in powers] for k in exponents], [-residual[k] for k in exponents])
        assert det == Q(j * j * (r - j) * s * (1 - s), 2)
        for k in range(3 * j + 1):
            residual[k] += sum(x * p[k] for x, p in zip(xs, powers))
        assert all(value == 0 for value in residual[3 * j - 2:])
        if j >= 3:
            ratio = xs[1] * weights[0] / (xs[0] * weights[1])
            ratios.append(ratio)
            print(f'X({r-j}) = {", ".join(map(str, xs))}')
    phi = ratios[0] ** 3 - ratios[1] ** 2
    assert phi == Q(-95503130132018262253328771353, 84994762846415953744629987364)
    print('D =', ', '.join(map(str, shifts)))
    print('Phi =', phi)


def score(degrees, cap, kappa, sum_degrees):
    return sum(min(cap, b - a) for a, b in zip(degrees, degrees[1:])) - (1 + kappa) * cap - sum_degrees


def equal_degrees(r, d, a):
    degrees = list(range(1, r))
    assert score([j * d - 2 * a for j in degrees], d, 1, 3 * d) >= 0
    assert score([j * d - 2 * a * ((r - j) % 2 == 0) for j in degrees], d + 2 * a, 1, 3 * d) + 2 * a >= 0
    checks = 2
    for order in range(3, r):
        for exceptional in range(order):
            include_zero = exceptional == 0 and r % order != 0
            indices = [0, *degrees] if include_zero else degrees
            losses = [2 * a if (r - j) % order == 0 else a if exceptional and (r - j) % order == exceptional else 0 for j in indices]
            assert score([j * d - loss for j, loss in zip(indices, losses)], d, int(exceptional == 0), 3 * d) >= 0
            checks += 1
    return checks


def mixed_degrees(r, d, f):
    for order in range(1, r + 1):
        for include_zero in (False, True):
            if order == 1 and not include_zero:
                continue
            indices = range(0 if include_zero else 1, r)
            kappa = (2 if include_zero else 1) if order == r else int(include_zero)
            cap = f if order == 1 else d
            degrees = [j * f if (r-j) % order == 0 else j * d for j in indices]
            assert score(degrees, cap, kappa, 2 * d + f) >= 0
    return 2 * r - 1


def main():
    cubic_witness()
    count = 0
    for r, d in product(range(8, 24), range(3, 35)):
        count += sum(equal_degrees(r, d, a) for a in range(1, (d + 1) // 2))
        count += sum(mixed_degrees(r, d, d - gap) for gap in range(1, (d - 1) // r + 1))
    print(f'{count} exact checks of root-of-unity and mixed-degree gap estimates')
    for r in range(24, 41):
        lam = -Q(1, r**r)
        center = (1 + r * lam) / (1 + lam)
        assert (-1)**r + lam * (-r)**r == 0
        u = lam / (1 + lam)
        for m, expected in ((1, 0), (2, u*(1-u)*(r-1)**2), (3, u*(1-u)*(2*u-1)*(r-1)**3)):
            coefficient = ((center - 1)**m + lam * (center - r)**m) / (1 + lam)
            assert comb(r, m) * coefficient == comb(r, m) * expected
            assert m == 1 or coefficient != 0
    print('17 exact checks of centered witness coefficients and vanishing at zero')


if __name__ == '__main__':
    main()
