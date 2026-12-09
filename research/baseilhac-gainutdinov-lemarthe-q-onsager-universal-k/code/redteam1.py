#!/usr/bin/env python3
"""Independent exact commutant-rank and singlet checks for the red-team review."""

from fractions import Fraction as Q
from itertools import product


def matrix_unit(size, row, column):
    return [[int((i, j) == (row, column)) for j in range(size)] for i in range(size)]


def diagonal(*entries):
    return [[value if i == j else 0 for j in range(len(entries))]
            for i, value in enumerate(entries)]


def scale(factor, matrix):
    return [[factor * entry for entry in row] for row in matrix]


def add(first, second):
    return [[a + b for a, b in zip(row_a, row_b)]
            for row_a, row_b in zip(first, second)]


def tensor(first, second):
    return [[a * b for a in row_a for b in row_b]
            for row_a in first for row_b in second]


def multiply(first, second):
    return [[sum(a * b for a, b in zip(row, column)) for column in zip(*second)]
            for row in first]


def commutator(first, second):
    return add(multiply(first, second), scale(-1, multiply(second, first)))


def rank(columns):
    pivots = {}
    for vector in columns:
        vector = list(map(Q, vector))
        for index, value in enumerate(vector):
            if not value:
                continue
            if index not in pivots:
                pivots[index] = [entry / value for entry in vector[index:]]
                break
            vector[index:] = [a - value * b for a, b in zip(vector[index:], pivots[index])]
    return len(pivots)


def check_commutant(q, kp, km):
    # Quantum space first, auxiliary space second. The one-site image of W0,W1
    # is obtained by applying the Chevalley coaction to a scalar character.
    e, f = matrix_unit(2, 0, 1), matrix_unit(2, 1, 0)
    t, t_inv = diagonal(q, 1 / q), diagonal(1 / q, q)
    identity = diagonal(1, 1)
    weight = Q(5, 3)
    w0 = add(t, [[0, kp / weight], [km * weight, 0]])
    w1 = add(scale(Q(-2, 3), t_inv), [[0, kp * weight], [km / weight, 0]])
    assert any(entry for row in commutator(w0, w1) for entry in row)
    upper, lower = scale(kp, tensor(identity, e)), scale(km, tensor(identity, f))
    zero = [[0] * 4 for _ in range(4)]
    for orientation in (1, -1):
        d0 = {-orientation: lower, 0: tensor(w0, t), orientation: upper}
        d1 = {-orientation: upper, 0: tensor(w1, t_inv), orientation: lower}
        # Use four Laurent coefficients in u^-1, starting at (u^-1)^-2,
        # and include the trace constraint on the last one.
        exponents = range(-2, 2)
        columns = []
        for power, i, j in product(exponents, range(4), range(4)):
            unit = matrix_unit(4, i, j)
            column = []
            for level, operator in product(range(-3, 2), (d0, d1)):
                column.extend(entry for row in commutator(unit, operator.get(level - power, zero))
                              for entry in row)
            columns.append(column)
        assert rank(columns) == 60
        assert rank(column[:-32] for column in columns) == 57


def check_singlet_and_constant(root, kp, km):
    q = root**2
    e, f = matrix_unit(2, 0, 1), matrix_unit(2, 1, 0)
    s = [[0], [1], [-1], [0]]
    s_dual = [[0, Q(1, 2), Q(-1, 2), 0]]
    second_weight = Q(7, 5)
    for first_weight in (second_weight / q, second_weight * q):
        annihilates = []
        for raising, lowering, half_cartan in ((e, f, root), (f, e, 1 / root)):
            h = diagonal(half_cartan, 1 / half_cartan)
            h_inv = diagonal(1 / half_cartan, half_cartan)
            assert multiply(tensor(h, h), s) == s
            for gen, weight_sign in ((raising, -1), (lowering, 1)):
                # Opposite of LBG (2.23), with the evaluation from (3.43).
                coproduct = add(tensor(h, scale(second_weight**weight_sign, gen)),
                                tensor(scale(first_weight**weight_sign, gen), h_inv))
                annihilates.append(not any(row[0] for row in multiply(coproduct, s)))
        assert all(annihilates) == (first_weight == second_weight / q)

    # K0 has degree 0 in u and R(qu^2) has degree 2. Compare the contracted
    # leading coefficient after multiplying by the leading scalar in (3.3).
    k_as_printed_in_draft = [[0, kp / (q - 1 / q)], [km / (q - 1 / q), 0]]
    k = scale(q + 1 / q, k_as_printed_in_draft)
    identity = diagonal(1, 1)
    r_leading = diagonal(q**2, q, q, q**2)
    leading = multiply(multiply(tensor(k, identity), r_leading), tensor(identity, k))
    gamma_leading = multiply(s_dual, multiply(leading, s))[0][0]
    f0 = gamma_leading / root**3
    rho = kp * km * (q + 1 / q)**2
    assert f0 == -rho * root / (q - 1 / q)**2
    assert f0 != 0
    draft_leading = multiply(multiply(tensor(k_as_printed_in_draft, identity), r_leading),
                             tensor(identity, k_as_printed_in_draft))
    draft_f0 = multiply(s_dual, multiply(draft_leading, s))[0][0] / root**3
    assert draft_f0 * (q + 1 / q)**2 == f0
    assert draft_f0 != f0


if __name__ == "__main__":
    for root, kp, km in [(Q(2), Q(-1, 7), Q(3, 5)), (Q(3, 2), Q(1, 3), Q(2, 7))]:
        check_commutant(root**2, kp, km)
        check_singlet_and_constant(root, kp, km)
        check_singlet_and_constant(-root, kp, km)
        print(f"q={root**2}: rank 60/64 in both orientations, rank 57/64 with last constraint removed")
        print("  singlet ratio and source F0 verified for both square-root signs")
        print("  reversed ratio and the draft's constant matrix fail their controls")
    check_commutant(Q(-4), Q(5, 2), Q(-2, 7))
    print("q=-4: ranks 60/64 and 57/64 in both orientations")
