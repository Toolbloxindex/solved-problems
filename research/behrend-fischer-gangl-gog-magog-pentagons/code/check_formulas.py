"""Independently replay Gangl's Pfaffian and the Fischer specialization."""

import argparse
import csv
from collections import defaultdict
from functools import cache
from math import comb, prod
from pathlib import Path


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def gangl(n, ell, r, t):
    """The form of Theorem 2.10 proved at the end of Section 5, times t."""
    right_barrier = r - ell + 2 * n
    paths = [
        [t * (choose(i - 1, e - i) - choose(i - 1, right_barrier - 1 - e - i))
         + choose(i - 1, e - 1 - i) - choose(i - 1, right_barrier - e - i)
         for e in range(1, r + 2)]
        for i in range(1, n)
    ]
    size = n if n % 2 == 0 else n - 1
    matrix = [[0] * size for _ in range(size)]
    for i, first in enumerate(paths):
        for j in range(i + 1, n - 1):
            second = paths[j]
            first_sum = second_sum = 0
            for a, b in zip(first, second):
                matrix[i][j] += first_sum * b - second_sum * a
                first_sum += a
                second_sum += b
        if n % 2 == 0:
            matrix[i][-1] = sum(first)

    @cache
    def pfaffian(indices):
        if not indices:
            return 1
        i = indices[0]
        return sum((-1) ** (p + 1) * matrix[i][j]
                   * pfaffian(indices[1:p] + indices[p + 1:])
                   for p, j in enumerate(indices[1:], 1) if matrix[i][j])

    return t * pfaffian(tuple(range(size)))


def fischer(n, ell, k):
    """Extract the indicated coefficient, pruning monomials outside the target box."""
    left = [max(0, ell + 1 - i) for i in range(1, n + 1)]
    right = [max(0, i - k - 1) for i in range(1, n + 1)]
    targets = [n - 1 - a - b for a, b in zip(left, right)]
    tops = [i - b for i, b in enumerate(right, 1)]
    # Coefficients of (x_i-x_j)(1+x_j+x_ix_j).
    terms = ((1, 0, 1), (0, 1, -1), (0, 2, -1), (2, 1, 1), (1, 2, -1),
             (1, 1, 1))
    polynomial = {(0,) * n: 1}
    for i in range(n):
        for j in range(i + 1, n):
            new = defaultdict(int)
            for exponents, coeff in polynomial.items():
                for a, b, sign in terms:
                    x, y = exponents[i] + a, exponents[j] + b
                    if x <= targets[i] and y <= targets[j]:
                        key = exponents[:i] + (x,) + exponents[i + 1:j] + (y,) + exponents[j + 1:]
                        new[key] += sign * coeff
            polynomial = {key: value for key, value in new.items() if value}
    return (-1) ** sum(left) * sum(
        coeff * prod(choose(top, target - exp)
                     for top, target, exp in zip(tops, targets, exponents))
        for exponents, coeff in polynomial.items()
    )


def evaluate(coefficients, t):
    return sum(value * t ** p for p, value in enumerate(coefficients, 1))


def main(path, ct_limit):
    raw = path.read_text().splitlines()
    if raw[:2] != ["control n=4 k=2 d=2 ell=3 Magog=9 Gog=9",
                   "control n=3 k=2 d=1 ell=3 Magog=3 Gog=1"]:
        raise AssertionError("Control lines differ")
    rows = list(csv.DictReader(raw[2:], delimiter="\t"))
    sizes = {int(row["n"]) for row in rows}
    keys = [(int(row["n"]), int(row["l"]), int(row["r"])) for row in rows]
    expected = {(n, ell, r) for n in sizes for ell in range(1, n - 1)
                for r in range(n - 1, 2 * n - 2)
                if ell + r <= 2 * n - 3 and r - ell >= n - 2}
    if set(keys) != expected or len(keys) != len(expected):
        raise AssertionError("Missing or repeated admissible triples")
    coefficient_cases = 0
    for (n, ell, r), row in zip(keys, rows):
        m = [int(value) for value in row["tau"].split(",")]
        g = [int(value) for value in row["gog_singleton"].split(",")]
        if len(m) != n or len(g) != n or m != g:
            raise AssertionError((n, ell, r, m, g))
        if (sum(m), sum(g)) != (int(row["magog"]), int(row["gog"])):
            raise AssertionError((n, ell, r, "totals"))
        # Both polynomials have degree <= n. Equality at these n+1 points is exact.
        for t in range(n + 1):
            if gangl(n, ell, r, t) != evaluate(m, t):
                raise AssertionError((n, ell, r, t, "Pfaffian"))
        if n <= ct_limit:
            if fischer(n, ell, r + 2 - n) != sum(g):
                raise AssertionError((n, ell, r, "constant term"))
            coefficient_cases += 1
    if gangl(4, 0, 4, 1) != 35:
        raise AssertionError("Table 1 reflected control")
    print(f"Pfaffian, both row transfers, and refined equality: {len(rows)} triples")
    print(f"Independent Fischer coefficient extraction: {coefficient_cases} triples")
    print("Gangl Table 1 reflected control (n,l,r)=(4,0,4): 35")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--ct-limit", type=int, default=6)
    args = parser.parse_args()
    main(args.path, args.ct_limit)
