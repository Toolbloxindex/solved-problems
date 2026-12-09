"""Exact rational checks for the four-boundary transfer and one-variable gap."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path
from runpy import run_path


stage_one = run_path(str(Path(__file__).with_name('check66.py')))
bc_ordinary = stage_one['bc_ordinary']
bc_amplitude = stage_one['bc_amplitude']
determinant = stage_one['determinant']
entry_series = stage_one['entry_series']
multiply = stage_one['multiply']
ordinary_rank_two_cauchy = stage_one['ordinary_rank_two_cauchy']
pochhammer = stage_one['pochhammer']
rhs = stage_one['rhs']
signed_tuples = stage_one['signed_tuples']


def gaussian(m, k, t):
    return F(pochhammer(t, t, m)) / (pochhammer(t, t, k) * pochhammer(t, t, m - k))


def vertical_strips(partition, t):
    multiplicities = Counter(partition)
    blocks = sorted(multiplicities, reverse=True)
    for counts in product(*(range(multiplicities[k] + 1) for k in blocks)):
        lower = []
        for k, count in zip(blocks, counts):
            lower.extend([k] * (multiplicities[k] - count))
            if k > 1:
                lower.extend([k - 1] * count)
        coefficient = prod(gaussian(multiplicities[k], count, t)
                           for k, count in zip(blocks, counts))
        yield tuple(lower), sum(counts), coefficient


def tail_coefficients(k, rank_power, t, a, b):
    @cache
    def expand(p, remaining):
        if remaining == 0:
            return {p: F(1)}
        out = defaultdict(F)
        for j, value in expand(p + 1, remaining - 1).items():
            out[j] -= a * b * rank_power * t**(-p - 1) * value
        for j, value in expand(p, remaining - 1).items():
            out[j] += (a + b) * t**(remaining - 1) * value
        if remaining >= 2:
            scale = a * b * t**(remaining - 2) * (1 - t**(remaining - 1))
            for j, value in expand(p, remaining - 2).items():
                out[j] += scale * value
        return out

    return expand(0, k)


def transfer_weights(partition, t, T, boundary):
    a, b, c, d = boundary
    length = len(partition)
    ones_normalizer = pochhammer(prod(boundary) * T**2 * t**(-2 * length),
                                 t, partition.count(1))
    for mu, removed_c, coeff_c in vertical_strips(partition, t):
        surplus = length - len(mu)
        for nu, removed_d, coeff_d in vertical_strips(mu, t):
            for k in range(surplus + 1):
                multiplier = ((-c)**removed_c * coeff_c * (-d)**(removed_d + k)
                              * coeff_d * gaussian(surplus, k, t) * (T * t**(-length))**k)
                for j, coefficient in tail_coefficients(k, T * t**(-len(nu)), t, a, b).items():
                    rho = nu + (1,) * j
                    aux_normalizer = prod(1 - a * b * T * t**(-i)
                                          for i in range(len(rho) + 1, length + 1))
                    yield rho, multiplier * coefficient * aux_normalizer / ones_normalizer


def ordinary_coefficient(partition, n, y, t, boundary):
    """The coefficient after surplus x-variables are zeroed, using aux=(0,0)."""
    N = len(y)
    u = t**(N - n + 1)
    zero_weight = pochhammer(u, t, n - len(partition))
    positive_weight = prod(pochhammer(t, t, m) for m in Counter(partition).values())
    padded = partition + (0,) * (N - len(partition))
    return zero_weight * positive_weight * bc_ordinary(padded, y, t, boundary)


def check_transfer(n, y, t, boundary):
    T = t**len(y)
    a, b, _, _ = boundary

    @cache
    def base(partition):
        return ordinary_coefficient(partition, n, y, t, (a, b, F(0), F(0)))

    count = 0
    for parts in product(range(5), repeat=n):
        if tuple(sorted(parts, reverse=True)) != parts or sum(parts) > 8:
            continue
        lam = tuple(k for k in parts if k)
        expected = ordinary_coefficient(lam, n, y, t, boundary)
        actual = sum(weight * base(rho) for rho, weight in transfer_weights(lam, t, T, boundary)
                     if weight)
        assert expected == actual, (lam, y, t, boundary, expected, actual)
        count += 1
    return count


def h(x, z):
    return 1 - x * z + x * x


def proposed_on_line(X, y, t, u, boundary):
    """Confluent limit directly from the rows of the printed determinant."""
    n = len(y)
    z = [v + 1 / v for v in y]
    columns = [entry_series(t, u, v, n - 2) for v in y] if n > 1 else []
    rows = [list(row) for row in zip(*columns)]
    rows.append([1 / h(X, w) - u / h(t * X, w) for w in z])
    divisor = X**(n - 1) * prod(w - v for v, w in combinations(z, 2))
    prefactor = prod(1 - b * X for b in boundary) / (1 - t * X * X)
    return prefactor * prod(h(t * X, w) for w in z) * determinant(rows) / divisor


def simplified_on_line(X, n, y, t, u, boundary):
    T = u * t**(n - 1)
    omega = prod(h(t * X, v + 1 / v) / h(X, v + 1 / v) for v in y)
    B = prod(1 - b * X for b in boundary)
    return pochhammer(u, t, n - 1) * B * (omega - T) / (1 - t * X * X)


def ordinary_on_line(X, n, y, t, boundary):
    """Sum the one-box and geometric tail directly over the signed Weyl group."""
    N = len(y)
    u = t**(N - n + 1)
    one = (1,) + (0,) * (N - 1)
    rank_normalizer = pochhammer(t, t, N - 1) / (1 - t)**(N - 1)
    assert all(abs(X * v) < 1 and abs(X / v) < 1 for v in y)
    tail = sum(bc_amplitude(w, t, boundary, N - 1, 0) * (X * w[0])**2 / (1 - X * w[0])
               for w in signed_tuples(y)) / rank_normalizer
    return (pochhammer(u, t, n) + pochhammer(u, t, n - 1) * (1 - t)
            * (X * bc_ordinary(one, y, t, boundary) + tail))


def predicted_on_line(X, n, t, u, boundary):
    r = u * t**(n - 2)
    E1 = sum(boundary)
    E3 = sum(prod(triple) for triple in combinations(boundary, 3))
    E4 = prod(boundary)
    return pochhammer(u, t, n) * (
        (r * E3 - r**2 * E4 * E1) * X / (1 - r**2 * E4) - r * E4 * X**2
    )



def line_coefficients(y, t, u, boundary, degree):
    n = len(y)
    T = u * t**(n - 1)
    undeformed = deformed = [F(1)]
    for value in y:
        z = value + 1 / value
        undeformed = multiply(undeformed, [1, -z, 1], degree)
        deformed = multiply(deformed, [1, -t*z, t*t], degree)
    numerator = [v - T*w for v, w in zip(deformed, undeformed)]
    for value in boundary:
        numerator = multiply(numerator, [1, -value], degree)
    denominator = multiply(undeformed, [1, 0, -t], degree)
    zero_weight = pochhammer(u, t, n - 1)
    out = []
    for k in range(degree + 1):
        coefficient = zero_weight * (numerator[k] if k < len(numerator) else 0)
        out.append(coefficient - sum(denominator[i] * out[k-i]
                                     for i in range(1, min(k + 1, len(denominator)))))
    return out


def check_lifted_line(y, t, u, boundary, degree):
    n = len(y)
    T = u * t**(n - 1)
    a, b, _, _ = boundary
    base = line_coefficients(y, t, u, (a, b, F(0), F(0)), degree)
    proposed = line_coefficients(y, t, u, boundary, degree)
    positive = predicted_on_line(F(1), n, t, u, boundary)
    negative = predicted_on_line(F(-1), n, t, u, boundary)
    gap = {1: (positive - negative) / 2, 2: (positive + negative) / 2}
    for k, coefficient in enumerate(proposed):
        lam = (k,) if k else ()
        via_transfer = sum(weight * base[sum(rho)]
                           for rho, weight in transfer_weights(lam, t, T, boundary))
        assert via_transfer == coefficient + gap.get(k, 0), (y, t, u, boundary, k)
    return degree + 1


def check_three_boundary_operator(x, y, t, a, b, c):
    boundary = (a, b, c, F(0))
    base_boundary = (a, b, F(0), F(0))
    z = a * b
    constant = pochhammer(t, t, 2)

    def apply_operator(full, line):
        cross_terms = sum((t*x[i] - x[1-i]) / (x[i] - x[1-i]) * line(x[1-i])
                          for i in range(2))
        return full - z * cross_terms + z*z*t*constant

    three = apply_operator(ordinary_rank_two_cauchy(x, y, t, boundary),
                           lambda X: ordinary_on_line(X, 2, y, t, boundary))
    two = apply_operator(rhs(x, y, t, t, base_boundary),
                         lambda X: simplified_on_line(X, 2, y, t, t, base_boundary))
    assert three == prod(1 - c * X for X in x) * two, (x, y, t, a, b, c)


def main():
    y_grid = tuple(map(F, (2, 3, 5, 7)))
    t_grid = (F(2, 5), F(-1, 3))
    boundary_grid = (
        (F(1, 3), F(2, 7), F(-1, 5), F(1, 8)),
        (F(1, 3), F(-1, 3), F(2, 7), F(-2, 7)),
        (F(0), F(2, 7), F(-1, 5), F(1, 8)),
        (F(1, 3), F(2, 7), F(0), F(0)),
    )
    transfer = ordinary_line = determinant_line = 0
    for t, boundary in product(t_grid, boundary_grid):
        for n, N in ((1, 1), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4)):
            transfer += check_transfer(n, y_grid[:N], t, boundary)
            u = t**(N - n + 1)
            for X in (F(1, 23), F(-1, 19)):
                actual = ordinary_on_line(X, n, y_grid[:N], t, boundary)
                proposed = simplified_on_line(X, n, y_grid[:N], t, u, boundary)
                assert actual - proposed == predicted_on_line(X, n, t, u, boundary)
                ordinary_line += 1
        for n, u, X in product(range(1, 5), (F(5, 11), F(3, 7), F(0)), (F(1, 23), F(-1, 19))):
            assert proposed_on_line(X, y_grid[:n], t, u, boundary) == simplified_on_line(
                X, n, y_grid[:n], t, u, boundary
            )
            determinant_line += 1
    lifted_line = sum(check_lifted_line(y_grid[:n], t, u, boundary, 8)
                      for n, t, u, boundary in product(range(1, 5), t_grid,
                                                       (F(5, 11), F(3, 7)), boundary_grid))
    t = F(4, 9)
    double_u_turn = (F(1), F(-1), F(2, 3), F(-2, 3))
    for n in range(1, 5):
        lifted_line += check_lifted_line(y_grid[:n], t, -t, double_u_turn, 8)
        X = F(1, 17)
        assert predicted_on_line(X, n, t, -t, double_u_turn) == (
            t**n * prod(1 + t**i for i in range(1, n + 1)) * X**2
        )
    operator = 0
    for x, t, (a, b, c, _) in product(((F(1, 13), F(1, 17)), (F(-1, 14), F(1, 19))),
                                     t_grid, boundary_grid):
        check_three_boundary_operator(x, y_grid[:2], t, a, b, c)
        operator += 1
    print(f'{transfer} transfer coefficients, {ordinary_line} full ordinary line sums, '
          f'{determinant_line} generic-refinement determinant reductions, '
          f'{lifted_line} lifted transfer/gap cross-checks, '
          f'and {operator} full three-boundary operator comparisons passed.')


if __name__ == '__main__':
    main()
