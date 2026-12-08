"""Finite-field checks of the ternary proof, including both radical signs."""
import json
from itertools import product
from math import comb, factorial

from apolar import eliminate, matrix, monomials


def power_sum(degree):
    """Expand z^e(r^e+s^e) using the quadratic recurrence."""
    older, current = {(0, 0, 0): 2}, {(0, 1, 0): -1}
    if degree == 0:
        return older
    for _ in range(2, degree + 1):
        next_sum = {(i, j + 1, k): -c for (i, j, k), c in current.items()}
        for (i, j, k), c in older.items():
            term = (i + 1, j, k + 1)
            next_sum[term] = next_sum.get(term, 0) - c
        older, current = current, next_sum
    return current


def shift(terms, x, z):
    return {(i + x, j, k + z): c for (i, j, k), c in terms.items()}


def sections(d):
    base = power_sum(d)
    base[(d, 0, 0)] = base[(0, 0, d)] = 1
    a = shift(power_sum(2), 0, d - 2)
    a.update(shift(power_sum(d - 2), 2, 0))
    b = {(k, j, i): c for (i, j, k), c in a.items()}
    ab = shift(power_sum(d - 4), 2, 2)
    return base, a, b, ab


def evaluate(terms, x, y, p):
    return sum(c * pow(x, i, p) * pow(y, j, p) for (i, j, _), c in terms.items()) % p


def check_expansion(d, p, parts):
    for r, s in product(range(d + 1), repeat=2):
        x, y = r * s, -r - s
        values = [evaluate(section, x, y, p) for section in parts]
        pr, ps = pow(r, d, p) + 1, pow(s, d, p) + 1
        expected = (
            pr * ps,
            pr * s**2 + ps * r**2,
            pr * s**(d - 2) + ps * r**(d - 2),
            r**2 * s**(d - 2) + s**2 * r**(d - 2),
        )
        assert values == [value % p for value in expected], (d, p, r, s)


def mixed_by_columns(matrices, p):
    """Extract [ab] det directly by column multilinearity."""
    base, a, b, ab = matrices
    size = len(base)

    def substituted(changes):
        return [
            [changes.get(j, base)[i][j] for j in range(size)]
            for i in range(size)
        ]

    total = sum(eliminate(substituted({i: ab}), p)[1] for i in range(size))
    total += sum(
        eliminate(substituted({i: a, j: b}), p)[1]
        for i in range(size) for j in range(size) if i != j
    )
    return total % p


def check_exception(d, p):
    m = d // 2
    parts = sections(d)
    check_expansion(d, p, parts)
    matrices = [matrix(section, 3, m, m, p) for section in parts]
    base = matrices[0]
    x = monomials(3, m).index((m, 0, 0))
    z = monomials(3, m).index((0, 0, m))
    keep = [i for i in range(len(base)) if i not in (x, z)]
    _, complement = eliminate([[base[i][j] for j in keep] for i in keep], p)
    rank, determinant = eliminate([row[:] for row in base], p)
    assert complement and not determinant and rank == len(base) - 1
    diagonal = factorial(d) % p
    off_diagonal = (-1)**m * 2 * factorial(m)**2 % p
    sign = -diagonal * pow(off_diagonal, -1, p) % p
    assert sign in (1, p - 1)
    expected = (-4 * diagonal * sign * off_diagonal * (m - 1)
                * pow((d - 1)**2, -1, p) * complement) % p
    actual = mixed_by_columns(matrices, p)
    assert actual == expected and actual
    return dict(d=d, prime=p, base_rank=rank, size=len(base),
                radical_sign=sign if sign == 1 else -1, mixed_coefficient=actual)


def check_base(d, p):
    m = d // 2
    base = sections(d)[0]
    rows = matrix(base, 3, m, d - m, p)
    if d % 2:
        keep = [j for j, (_, y, _) in enumerate(monomials(3, m + 1)) if y]
        rows = [[row[j] for j in keep] for row in rows]
    rank, determinant = eliminate(rows, p)
    assert rank == comb(m + 2, 2) and determinant
    return dict(d=d, prime=p, rank=rank, determinant=determinant)


def main():
    report = {
        "base": [check_base(d, 1_000_003) for d in range(6, 32)],
        "exceptional": [
            check_exception(d, p) for d, p in ((6, 11), (8, 17), (10, 127),
                                              (12, 461), (12, 463))
        ],
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
