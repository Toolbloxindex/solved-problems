"""Check the degree-one boundary by a trace-discriminant determinant calculation."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement


def rank(rows):
    """Row rank over Q, using exact elimination with no assumed pivot order."""
    pivots = {}
    for row in rows:
        row = list(map(Fraction, row))
        for column in range(len(row)):
            value = row[column]
            if not value:
                continue
            if column not in pivots:
                pivots[column] = [entry / value for entry in row]
                break
            row = [left - value * right for left, right in zip(row, pivots[column])]
    return len(pivots)


def check(ell, poles):
    """Build boundary rows in (u, psi_1, ..., psi_k) coordinates."""
    zeros = 2 * ell + sum(poles)
    width = len(poles) + 1
    hyperplanes = []
    for i, order in enumerate(poles, start=1):
        row = [-1] + [0] * len(poles)
        row[i] = ell - order
        hyperplanes.append(row)

    # The branch divisor is the determinant of the trace pairing of the
    # universal zero scheme. Its coefficient is -2 c1 of the zero algebra.
    # Relative duality reduces the base contribution to K^(ell+1) with
    # added poles, whose successive quotient bundles are K_i^(ell+1-j).
    discriminant = [-2 * (zeros + 1)] + [
        2 * sum(ell + 1 - j for j in range(1, order + 1)) for order in poles
    ]
    rows = hyperplanes + [discriminant]
    survives = rank(rows + [[1] + [0] * (width - 1)]) > rank(rows)

    target = sum(Fraction(r * (r + 1), ell - r) for r in poles) == 2 * (2 * ell + 1)
    unpointed_pullback = Fraction(2 + zeros + len(poles), ell) - Fraction(zeros, ell + 1) - sum(
        Fraction(1, ell - r) for r in poles
    )
    assert survives == target == (unpointed_pullback == 0), (ell, poles)
    return survives


def main():
    counts = Counter()
    for ell in range(2, 8):
        orders = [r for r in range(1, 10) if r != ell]
        for size in range(1, 6):
            for poles in combinations_with_replacement(orders, size):
                counts[check(ell, poles)] += 1
    # Use the quotient dimension directly on selected families and near misses.
    for ell in (2, 3, 5, 8):
        k = (2 * ell + 1) * (ell - 1)
        assert check(ell, (1,) * k)
        assert not check(ell, (1,) * (k - 1))
        assert not check(ell, (1,) * (k + 1))
    for j in (0, 1, 3, 10):
        poles = (1,) * (5 + 6 * j) + (3,) * j
        assert check(2, poles)
        assert not check(2, poles + (3,))
        assert check(2, tuple(reversed(poles)))
    # This signature is in the excluded domain. The pole row itself kills u.
    assert not check_pole_of_order_ell()
    print(f"Exhaustive signatures: {sum(counts.values())}, balanced {counts[True]}, unbalanced {counts[False]}")
    print("25 targeted assertions passed, including family near misses, pole reordering and the excluded pole row.")


def check_pole_of_order_ell():
    pole_row = [-1, 0]
    tautological_row = [1, 0]
    return rank([pole_row, tautological_row]) > rank([pole_row])


if __name__ == "__main__":
    main()
