"""Audit the proof's pivot and reduction using exact rational Gaussian entries."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import inf
import random
from time import process_time, time

from probe import (
    FIELDS, ONE, ZERO, check_budget, entries, exchange_ok, order,
    permutation_determinant, principal_minors, random_case,
)

RING = FIELDS["q2i"]


def inverse_scalar(x):
    norm, zero = RING.mul(x, RING.conj(x))
    assert norm and not zero
    return tuple(Fraction(value) / norm for value in RING.conj(x))


def val(x):
    if x == ZERO:
        return inf
    norm, zero = RING.mul(x, RING.conj(x))
    assert not zero
    norm = Fraction(norm)
    return order(norm.numerator, 2) - order(norm.denominator, 2)


def matrix_inverse(matrix, identity):
    rows = [a + b for a, b in zip(matrix, identity)]
    for col in range(len(rows)):
        pivot = next(i for i in range(col, len(rows)) if rows[i][col] != ZERO)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = inverse_scalar(rows[col][col])
        rows[col] = [RING.mul(scale, x) for x in rows[col]]
        for i in range(len(rows)):
            if i != col:
                factor = rows[i][col]
                rows[i] = [RING.sub(x, RING.mul(factor, y)) for x, y in zip(rows[i], rows[col])]
    return [row[len(rows):] for row in rows]


def dot(row, col):
    result = ZERO
    for a, b in zip(row, col):
        result = RING.add(result, RING.mul(a, b))
    return result


def multiply(x, y):
    cols = list(zip(*y))
    return [[dot(row, col) for col in cols] for row in x]


def adjoint(x):
    return [[RING.conj(z) for z in col] for col in zip(*x)]


def defect(x):
    return [[RING.add(a, b) for a, b in zip(row, star)] for row, star in zip(x, adjoint(x))]


def nonsingular_gf2(rows, mask):
    """Gaussian elimination with rows represented as bitsets."""
    positions = list(entries(mask))
    block = [rows[i] & mask for i in positions]
    for pos, col in enumerate(positions):
        pivot = next((i for i in range(pos, len(block)) if block[i] & (1 << col)), None)
        if pivot is None:
            return False
        block[pos], block[pivot] = block[pivot], block[pos]
        for i in range(pos + 1, len(block)):
            if block[i] & (1 << col):
                block[i] ^= block[pos]
    return True


def main():
    n = 4
    rng = random.Random(681)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=float, default=time())
    parser.add_argument("--starting-meter", type=float)
    args = parser.parse_args()
    cpu_start = process_time()
    digest = sha256()
    pivots = nontrivial = negative_entries = comparisons = 0
    identity = [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    for trial in range(120):
        if trial % 32 == 0:
            check_budget(args.start, args.starting_meter)
        a, _ = random_case("q2i", n, rng, True)
        powers = [rng.randrange(-3, 3) for _ in range(n)]
        scale = [Fraction(2) ** e for e in powers]
        m = [[RING.mul((scale[i] * scale[j], 0), a[i][j]) for j in range(n)] for i in range(n)]
        negative_entries += any(val(entry) < 0 for row in m for entry in row)
        minors = [permutation_determinant(RING, m, tuple(entries(mask))) for mask in range(1 << n)]
        heights = list(map(val, minors))
        minimal = {mask for mask, w in enumerate(heights) if w == min(heights)}
        assert exchange_ok(minimal)
        for t in sorted(minimal):
            pivots += 1
            nontrivial += bool(t)
            x = [m[i] if t & (1 << i) else identity[i] for i in range(n)]
            y = [identity[i] if t & (1 << i) else m[i] for i in range(n)]
            pivot = multiply(y, matrix_inverse(x, identity))
            assert multiply(pivot, x) == y
            assert multiply(multiply(adjoint(x), defect(pivot)), x) == defect(m)
            assert all(val(entry) >= 0 for row in pivot for entry in row)
            reduced = [sum(1 << j for j, entry in enumerate(row) if val(entry) == 0) for row in pivot]
            pminors = principal_minors(RING, pivot)
            for s, minor in enumerate(pminors):
                assert RING.mul(minor, minors[t]) == minors[t ^ s]
                assert nonsingular_gf2(reduced, s) == (t ^ s in minimal)
                comparisons += 1
            digest.update((json.dumps([a, powers, t, reduced], separators=(",", ":")) + "\n").encode())
    print(json.dumps({
        "trial_count": 120, "seed": 681, "pivots": pivots, "nonempty_pivots": nontrivial,
        "scaled_matrices_with_negative_entries": negative_entries,
        "minor_ratio_and_residue_checks": comparisons, "digest": digest.hexdigest(),
        "cpu_seconds": round(process_time() - cpu_start, 6),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
