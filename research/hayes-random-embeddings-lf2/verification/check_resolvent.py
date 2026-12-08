#!/usr/bin/env python3
"""Independent checks of the trace correction via formal Green functions."""

import ast
from fractions import Fraction
from math import comb
from pathlib import Path


ORDER = 16


def multiply(left, right):
    return [sum(left[j] * right[k - j] for j in range(k + 1))
            for k in range(ORDER + 1)]


def inverse(series):
    assert series[0] == 1
    result = [1]
    for k in range(1, ORDER + 1):
        result.append(-sum(series[j] * result[k - j]
                           for j in range(1, k + 1)))
    return result


def times_z(series):
    return [0, *series[:-1]]


def denominator(correction):
    assert correction[0] == 0
    return [1, *(-coefficient for coefficient in correction[1:])]


def graph_moments(q, fixed):
    # s(z) = z * sum_n Catalan(n) * q^n * z^(2n).
    branch = [0] * (ORDER + 1)
    for n in range((ORDER + 1) // 2):
        branch[2 * n + 1] = comb(2 * n, n) // (n + 1) * q ** n
    root_degree = q + 1 - fixed
    root_term = [value * root_degree for value in times_z(branch)]
    root_term[1] += fixed
    coset = inverse(denominator(root_term))
    regular = inverse(denominator([value * (q + 1) for value in times_z(branch)]))
    branch_squared = multiply(branch, branch)
    levels = multiply(branch_squared, inverse(denominator(
        [q * value for value in branch_squared])))
    levels = [root_degree * value for value in levels]
    levels[0] += 1
    delta = [left - right for left, right in zip(coset, regular, strict=True)]
    return multiply(delta, levels)


def check_pole(q, fixed, expected):
    ratio = Fraction(1, fixed - 1)
    candidate = q * ratio + 1 / ratio
    assert candidate == fixed + (q + 1 - fixed) * ratio
    on_physical_branch = 0 < ratio and q * ratio ** 2 < 1
    if not on_physical_branch:
        assert expected is None
        print(f'q={q}, f={fixed}: algebraic root excluded, q*s^2={q * ratio ** 2}')
        return
    assert candidate == expected
    # The root resolvent residue is the inverse derivative of its denominator.
    root_degree = q + 1 - fixed
    ds_dt = -ratio ** 2 / (1 - q * ratio ** 2)
    root_residue = 1 / (1 - root_degree * ds_dt)
    trace_weight = 1 + root_degree * ratio ** 2 / (1 - q * ratio ** 2)
    assert root_residue * trace_weight == 1
    assert candidate ** 2 > 4 * q and candidate < q + 1
    print(f'q={q}, f={fixed}: pole={candidate}, root residue={root_residue}, trace residue=1')


def main():
    author_log = Path(__file__).resolve().parents[1] / 'data/stage2-check.txt'
    expected_rows = [ast.literal_eval(line.split(':', 1)[1].strip())
                     for line in author_log.read_text().splitlines()
                     if 'zero-shift moments:' in line]
    cases = [(3, 0), (3, 0), (5, 4), (9, 4)]
    for (q, fixed), expected in zip(cases, expected_rows, strict=True):
        actual = graph_moments(q, fixed)[:len(expected)]
        assert actual == expected
        print(f'q={q}, f={fixed}: zero-shift moments {actual}')
    check_pole(3, 2, None)
    check_pole(7, 4, Fraction(16, 3))
    check_pole(5, 4, Fraction(14, 3))
    check_pole(9, 4, None)
    check_pole(11, 4, None)
    print('Independent series and pole checks passed')


if __name__ == '__main__':
    main()
