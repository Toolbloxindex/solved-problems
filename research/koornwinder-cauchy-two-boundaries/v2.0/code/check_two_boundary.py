"""Exact rational checks for the two-boundary reflecting identity."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
from runpy import run_path


stage_one = run_path(str(Path(__file__).with_name('check66.py')))
bc_ordinary = stage_one['bc_ordinary']
determinant = stage_one['determinant']
entry_series = stage_one['entry_series']
ordinary_rank_two_cauchy = stage_one['ordinary_rank_two_cauchy']
pochhammer = stage_one['pochhammer']
rhs = stage_one['rhs']


def vandermonde(values):
    return prod(b - a for a, b in combinations(values, 2))


def h(x, z):
    return 1 - x * z + x * x


def prefactor(x, t, boundary):
    numerator = prod(prod(1 - a * v for a in boundary) / (1 - t * v * v)
                     for v in x)
    return numerator / prod(1 - t * a * b for a, b in combinations(x, 2))


def expanded(x, y, t, u, boundary):
    """Equation (5) using the reciprocal finite alphabet y."""
    z = [v + 1 / v for v in y]
    omega = [prod(h(t * v, w) / h(v, w) for w in z) for v in x]
    total = F(0)
    for choices in product((False, True), repeat=len(x)):
        r = [t * v if deform else v for v, deform in zip(x, choices)]
        total += ((-u)**sum(choices) * vandermonde(r)
                  * prod(1 - a * b for a, b in combinations(r, 2))
                  * prod(value for value, deform in zip(omega, choices) if not deform))
    return prefactor(x, t, boundary) * total / vandermonde(x)


def confluent(x, y, t, boundary):
    """Direct determinant after replacing zero rows by Taylor coefficients."""
    m = len(y) - len(x)
    z = [v + 1 / v for v in y]
    columns = [entry_series(t, t, v, m - 1) for v in y] if m else []
    rows = [list(row) for row in zip(*columns)]
    rows += [[1 / h(v, w) - t / h(t * v, w) for w in z] for v in x]
    deformed = prod(h(t * v, w) for v in x for w in z)
    divisor = vandermonde(x) * vandermonde(z) * prod(v**m for v in x)
    return (prefactor(x, t, boundary) * deformed * determinant(rows)
            / (divisor * pochhammer(t, t, m)))


def normalized_ordinary(partition, y, t, boundary):
    multiplicities = Counter(partition)
    v = prod(pochhammer(t, t, count) for count in multiplicities.values())
    return v * bc_ordinary(partition, y, t, boundary) / (1 - t)**len(y)


def check_boundary_lemma(y, t, a, b):
    count = 0
    for lam in product(range(5), repeat=len(y)):
        if sum(lam) > 5 or tuple(sorted(lam, reverse=True)) != lam:
            continue
        active = sum(k > 0 for k in lam)
        multiplicities = Counter(lam)
        right = F(0)
        for lowers in product((0, 1), repeat=active):
            mu = tuple(k - l for k, l in zip(lam, lowers)) + (0,) * (len(y) - active)
            if tuple(sorted(mu, reverse=True)) != mu:
                continue
            removed = Counter(k for k, l in zip(lam, lowers) if l)
            gaussian = prod(pochhammer(t, t, multiplicities[k])
                            / (pochhammer(t, t, r)
                               * pochhammer(t, t, multiplicities[k] - r))
                            for k, r in removed.items())
            right += (-a)**sum(lowers) * gaussian * normalized_ordinary(
                mu, y, t, (b, F(0), F(0), F(0)))
        assert right == normalized_ordinary(lam, y, t, (a, b, F(0), F(0))), lam
        count += 1
    return count


def main():
    x_grid = tuple(F(1, k) for k in (19, 13, 17))
    y_grid = tuple(map(F, (3, 2, 5, 7, 11)))
    a, b = F(1, 3), F(-1, 5)
    boundary = (a, b, F(0), F(0))
    square = rectangular = complete = pieri = 0
    for t in (F(2, 3), F(3, 5)):
        for n in range(1, 4):
            x = x_grid[:n]
            for u in (F(0), t, F(4, 7), 1 / t):
                y = y_grid[:n]
                assert rhs(x, y, t, u, boundary) == expanded(x, y, t, u, boundary)
                square += 1
            for m in (1, 2):
                y = y_grid[:n + m]
                assert confluent(x, y, t, boundary) == expanded(x, y, t, t**(m+1), boundary)
                rectangular += 1
        for pair in ((a, b), (a, F(0)), (F(-2, 7), F(2, 5))):
            boundaries = (*pair, F(0), F(0))
            x, y = x_grid[:2], y_grid[:2]
            assert ordinary_rank_two_cauchy(x, y, t, boundaries) == rhs(
                x, y, t, t, boundaries)
            complete += 1
        for n in (1, 2, 3):
            pieri += check_boundary_lemma(y_grid[:n], t, a, b)
    print(f'{square} square determinant comparisons at varying refinement')
    print(f'{rectangular} confluent determinant comparisons with surplus ranks')
    print(f'{complete} complete ordinary rank-two Cauchy sums with boundary factors')
    print(f'{pieri} signed-permutation comparisons of the boundary Pieri formula')
    print('All exact rational checks passed.')


if __name__ == '__main__':
    main()
