"""Symmetric exact theta program on a fixed-weight Pauli anticommutation graph."""

from argparse import ArgumentParser
from fractions import Fraction
from math import comb

from sector_lp import Simplex, choose, dot


def johnson(distance, size, weight, level):
    return sum(
        (-1)**h * comb(level, h) * choose(weight-level, distance-h)
        * choose(size-weight-level, distance-h)
        for h in range(level+1)
    )


def orbit_eigenvalue(n, k, shift, differences, contrasts, level):
    overlap = k-shift
    if contrasts > overlap:
        return 0
    label_factor = sum(
        (-1)**i * comb(contrasts, i) * choose(overlap-contrasts, differences-i)
        * 2**(differences-i)
        for i in range(min(contrasts, differences)+1)
    )
    return 3**shift * label_factor * johnson(shift, n-contrasts, k-contrasts, level)


def theta(n, k):
    vertices = 3**k * comb(n, k)
    edges = [(shift, diff) for shift in range(min(k, n-k)+1)
             for diff in range(1, k-shift+1, 2)]
    types = [(t, s) for t in range(k+1) for s in range(min(k-t, n-k)+1)]
    rows = []
    for t, s in types:
        values = [orbit_eigenvalue(n, k, a, d, t, s) for a, d in edges]
        rows.append(([1, *(-v for v in values), *values], vertices if t or s else 0))
    objective = [1] + [0]*(2*len(edges))
    saving, solution, dual = Simplex(rows, objective).solve()
    assert min(solution) >= 0 and min(dual) >= 0
    assert all(dot(row, solution) <= bound for row, bound in rows)
    assert all(sum(y*row[i] for y, (row, _) in zip(dual, rows, strict=True)) >= c
               for i, c in enumerate(objective))
    assert dot(objective, solution) == saving == sum(
        y*bound for y, (_, bound) in zip(dual, rows, strict=True))
    multipliers = {label: a-b for label, a, b in
                   zip(edges, solution[1:1+len(edges)], solution[1+len(edges):], strict=True)
                   if a != b}
    return Fraction(vertices)-saving, multipliers, dict(zip(types, dual, strict=True))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="+", help="n,k pairs")
    for pair in parser.parse_args().pairs:
        n, k = map(int, pair.split(","))
        value, multipliers, dual = theta(n, k)
        print(f"n={n} k={k}: theta={value}, binomial={comb(n,k)}")
        print("  edge coefficients:", {k: str(v) for k, v in multipliers.items()})
        print("  spectral masses:", {k: str(v) for k, v in dual.items() if v})
