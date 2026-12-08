#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the two upper-edge formulas via inverse-series coordinates."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod


PRIME = 1_000_000_007


@cache
def partitions(weight, ceiling):
    if weight == 0:
        return ((),)
    return tuple(
        (part,) + tail
        for part in range(min(weight, ceiling), 0, -1)
        for tail in partitions(weight - part, part)
    )


def multiplicity_factor(partition):
    return prod(factorial(count) for count in Counter(partition).values())


@cache
def expansion(monomial):
    """Expand a monomial in v_i=i*u_i in the x basis over the integers."""
    if not monomial:
        return {(): 1}
    if len(monomial) == 1:
        weight = monomial[0]
        return {
            parts: (-1) ** len(parts)
            * comb(weight + len(parts) - 1, len(parts))
            * (factorial(len(parts)) // multiplicity_factor(parts))
            for parts in partitions(weight, weight)
        }
    result = Counter()
    for left, a in expansion(monomial[:1]).items():
        for right, b in expansion(monomial[1:]).items():
            result[tuple(sorted(left + right, reverse=True))] += a * b
    return dict(result)


def constraints(monomial, offset):
    """Record the terms of -j*d/dv_j above the permitted degree j+offset."""
    weight = sum(monomial)
    column = {}
    for j, count in Counter(monomial).items():
        if j == weight:
            continue
        index = monomial.index(j)
        derivative = monomial[:index] + monomial[index + 1:]
        for x_parts, coefficient in expansion(derivative).items():
            if len(x_parts) > j + offset:
                column[j, x_parts] = -j * count * coefficient
    return column


def modular_rank(columns):
    pivots = {}
    for column in columns:
        current = {row: value % PRIME for row, value in column.items() if value % PRIME}
        while current:
            lead = max(current)
            if lead not in pivots:
                scale = pow(current[lead], -1, PRIME)
                pivots[lead] = {row: value * scale % PRIME for row, value in current.items()}
                break
            scale = current[lead]
            for row, value in pivots[lead].items():
                updated = (current.get(row, 0) - scale * value) % PRIME
                if updated:
                    current[row] = updated
                else:
                    current.pop(row, None)
    return len(pivots)


def verify(weight, offset):
    indices = partitions(weight, weight)
    columns = {parts: constraints(parts, offset) for parts in indices}
    assert not columns[(weight,)]
    nullity_bound = 1
    if offset == 0:
        # The coefficients of n*[z^n]log(F(z)) in the v variables come from
        # [w^n]exp(-n*sum(v_i*w^i/i)). Check membership over Q directly.
        log_candidate = {
            parts: Fraction((-weight) ** len(parts), prod(parts) * multiplicity_factor(parts))
            for parts in indices
        }
        image = Counter()
        for parts, coefficient in log_candidate.items():
            for key, value in columns[parts].items():
                image[key] += coefficient * value
        assert not any(image.values())
        assert log_candidate[(weight - 1, 1)]
        nullity_bound += 1
        if weight % 2 == 0 and weight >= 4:
            square = (weight // 2, weight // 2)
            assert not columns[square]
            assert square != (weight - 1, 1)
            nullity_bound += 1
    rank = modular_rank(columns.values())
    assert rank == len(indices) - nullity_bound
    return len(indices), rank, nullity_bound - 1


def verify_degree_lemma(last_weight):
    for weight in range(2, last_weight + 1):
        for lower_index in range(2, weight + 1):
            indices = [p for p in partitions(weight, weight) if p[-1] >= lower_index]
            columns = [
                {p: value for p, value in expansion(index).items() if len(p) > lower_index}
                for index in indices
            ]
            if weight == lower_index:
                assert indices == [(weight,)] and columns == [{}]
                assert expansion((weight,))[(1,) * weight]
            else:
                assert modular_rank(columns) == len(indices)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("last_d", type=int)
    args = parser.parse_args()
    verify_degree_lemma(args.last_d + 1)
    print("d,n,dim_stable_ideal,rank_products,r_d_n")
    for d in range(2, args.last_d + 1):
        for n in (d, d + 1):
            print(d, n, *verify(n, d - n), sep=",")


if __name__ == "__main__":
    main()
