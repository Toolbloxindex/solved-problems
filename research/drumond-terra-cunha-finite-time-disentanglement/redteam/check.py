"""Independent exact checks for the FTD review. Python standard library only."""

import json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


ZERO = (0, 0)


def mul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def conj(x):
    return x[0], -x[1]


def scale(s, x):
    return s * x[0], s * x[1]


def norm2(x):
    return x[0] ** 2 + x[1] ** 2


def dot(x, y):
    pairs = [mul(a, b) for a, b in zip(x, y, strict=True)]
    return sum(a for a, _ in pairs), sum(b for _, b in pairs)


def adj(a):
    return [[conj(x) for x in column] for column in zip(*a, strict=True)]


def matmul(a, b):
    columns = list(zip(*b, strict=True))
    return [[dot(row, column) for column in columns] for row in a]


def outer(v):
    return [[mul(x, conj(y)) for y in v] for x in v]


def decode(real, imag):
    return [list(zip(r, i, strict=True)) for r, i in zip(real, imag, strict=True)]


def vector(real, imag):
    return [x for (x,) in decode(real, imag)]


def identity(d):
    return [[(int(i == j), 0) for j in range(d)] for i in range(d)]


def trace(m):
    return sum(row[i][0] for i, row in enumerate(m)), sum(row[i][1] for i, row in enumerate(m))


def partial_transpose(m, b):
    return [[m[i // b * b + j % b][j // b * b + i % b] for j in range(len(m))]
            for i in range(len(m))]


def positive_definite(m):
    assert m == adj(m)
    # Eliminate a positive scalar pivot by taking its Schur complement.
    while m:
        pivot, imaginary = m[0][0]
        if imaginary or pivot <= 0:
            return False
        m = [[sub(m[i][j], scale(Q(1, pivot), mul(m[i][0], m[0][j])))
              for j in range(1, len(m))] for i in range(1, len(m))]
    return True


def archive_case(case):
    a, b = case['dims']
    d = a * b
    rho = decode(*case['input'])
    input_denominator = case['input_denominator']
    channel_denominator = case['channel_denominator']
    assert input_denominator > 0 and channel_denominator > 0
    assert trace(rho) == (input_denominator, 0) and positive_definite(rho)
    test = vector(*case['test'])
    npt, imaginary = dot([conj(x) for x in test],
                         [dot(row, test) for row in partial_transpose(rho, b)])
    assert not imaginary and npt < 0

    kraus = [(weight, decode(real, imag)) for weight, real, imag in case['kraus']]
    assert all(weight > 0 and len(k) == d and all(len(row) == d for row in k)
               for weight, k in kraus)
    products = [(w, matmul(adj(k), k), matmul(k, adj(k)), matmul(matmul(k, rho), adj(k)))
                for w, k in kraus]
    factors = [[mul(x, y) for x in vector(*left) for y in vector(*right)]
               for left, right in case['factors']]
    factor_scale = case['factor_scale']
    center = Q(case['ball_numerator'], factor_scale)
    assert factor_scale > 0 and center > 0
    assert all(len(vector(*left)) == a and len(vector(*right)) == b
               for left, right in case['factors'])
    output_scale = Q(1, input_denominator * channel_denominator)
    product_scale = Q(1, factor_scale ** 4)
    error = 0
    unital = True
    for i, j in product(range(d), repeat=2):
        expected = (channel_denominator * int(i == j), 0)
        gram = tuple(sum(w * k[i][j][part] for w, k, _, _ in products) for part in range(2))
        assert gram == expected
        image_identity = tuple(sum(w * k[i][j][part] for w, _, k, _ in products) for part in range(2))
        unital &= image_identity == expected
        output = tuple(sum(w * k[i][j][part] for w, _, _, k in products) for part in range(2))
        ensemble = [mul(v[i], conj(v[j])) for v in factors]
        sep = sum(x for x, _ in ensemble), sum(y for _, y in ensemble)
        residual = sub(scale(output_scale, output), scale(product_scale, sep))
        error += norm2(sub(residual, (center * int(i == j), 0)))
    assert case['unital'] == unital and error < center ** 2


def reset_attack(a, b, exponent):
    # A reset to |00> perturbs the partner (|00>-|11>)/sqrt(2).
    d = a * b
    r = Q(1, d * 10 ** exponent)
    ident = identity(d)
    reset = outer([(1, 0)] + [ZERO] * (d - 1))
    sigma = [[scale(1 / (1 - r), sub(scale(Q(1, d), ident[i][j]), scale(r, reset[i][j])))
              for j in range(d)] for i in range(d)]
    assert positive_definite(sigma)
    q = (sigma[0][0][0] + sigma[b + 1][b + 1][0]) / 2
    threshold = 2 * q / (1 + 2 * q)
    p0 = Q(2, d + 2)
    assert threshold < p0
    p = (threshold + p0) / 2
    ket = [(int(i in {1, b}), 0) for i in range(d)]
    psi = [[scale(Q(1, 2), x) for x in row] for row in outer(ket)]
    rho = [[add(scale(p, psi[i][j]), scale(1 - p, sigma[i][j])) for j in range(d)]
           for i in range(d)]
    assert positive_definite(rho) and trace(rho) == (1, 0)
    partner = [(int(i == 0) - int(i == b + 1), 0) for i in range(d)]
    npt = dot(partner, [dot(row, partner) for row in partial_transpose(rho, b)])
    assert npt[0] < 0 and npt[1] == 0

    # Average |(0+z1)⊗(1+conj(z)0)><...| over fourth roots.
    phase = [[[Q(0), Q(0)] for _ in range(d)] for _ in range(d)]
    for z in [(1, 0), (0, 1), (-1, 0), (0, -1)]:
        x = [(1, 0), z] + [ZERO] * (a - 2)
        y = [conj(z), (1, 0)] + [ZERO] * (b - 2)
        for i, row in enumerate(outer([mul(u, v) for u in x for v in y])):
            for j, entry in enumerate(row):
                for k, component in enumerate(entry):
                    phase[i][j][k] += Q(component, 4)
    remaining_diagonal = []
    for i, j in product(range(d), repeat=2):
        output = add(scale(1 - r, rho[i][j]), scale(r, reset[i][j]))
        remainder = sub(output, scale(p * (1 - r) / 2, phase[i][j]))
        if i == j:
            assert remainder[0] > 0 and remainder[1] == 0
            remaining_diagonal.append(remainder[0])
        else:
            assert remainder == ZERO
    return npt[0] / 2, min(remaining_diagonal)


def main():
    path = Path(__file__).resolve().parents[1] / 'data/channel-certificates.json'
    cases = json.loads(path.read_text())
    for case in cases:
        archive_case(case)
    print(f'{len(cases)} archived certificates independently verified')
    for a, b in [(2, 2), (3, 2), (3, 5)]:
        for exponent in [1, 6, 12]:
            npt, sep = reset_attack(a, b, exponent)
            print(f'{a}x{b}, reset 1/({a*b}*10^{exponent}): NPT={npt}, residual identity={sep}')


if __name__ == '__main__':
    main()
