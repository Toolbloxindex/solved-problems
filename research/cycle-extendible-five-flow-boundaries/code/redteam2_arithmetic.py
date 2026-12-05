#!/usr/bin/env python3
"""Independent checks of the rank and orbit arithmetic in SPAN-BARRIER.md."""

from itertools import product
from math import comb, factorial, gcd, prod


# One representative of each color permutation type. The multiplicities
# below are recovered from its centralizer, without enumerating permutations.
COLOR_TYPES = [(1, 1, 1, 1, 1), (2, 1, 1, 1), (2, 2, 1), (3, 1, 1),
               (3, 2), (4, 1), (5,)]


def multiplicity(cycles):
    return factorial(5) // prod(length**cycles.count(length) * factorial(cycles.count(length))
                                for length in set(cycles))


def terminal_types(n):
    for rotation in range(n):
        count = gcd(rotation, n)
        yield (n // count,) * count
    for shift in range(n):
        fixed = 1 if n % 2 else 2 * (shift % 2 == 0)
        yield (1,) * fixed + (2,) * ((n - fixed) // 2)


def averaged_rank(n):
    numerator = 0
    for color_type, terminal_type in product(COLOR_TYPES, terminal_types(n)):
        factors = [sum(k for k in color_type if length % k == 0) - 1
                   for length in terminal_type]
        trace = prod(factors)
        assert trace >= -1
        numerator += multiplicity(color_type) * trace
    rank, remainder = divmod(numerator, 240 * n)
    assert remainder == 0
    return rank


def orbit_upper_bound(n):
    # The order of a scalar is 1, 2, 4 or 4. Every terminal cycle must
    # have a length divisible by that order for a nonzero fixed assignment.
    types = iter(terminal_types(n))
    assert next(types) == (1,) * n
    numerator = 3**n + 3
    for terminal_type in types:
        numerator += sum(4**len(terminal_type) for order in (1, 2, 4, 4)
                         if gcd(*terminal_type) % order == 0)
    return numerator // (8 * n)


def unaveraged_ranks(limit):
    # Binomial inversion of dimensions for the permutation representation
    # U = 1 + V. The invariants of U**n count partitions into at most 5 blocks.
    stirling = [1, 0, 0, 0, 0, 0]
    dimensions = [1]
    for n in range(1, limit + 1):
        stirling = [0] + [stirling[k-1] + k * stirling[k] for k in range(1, 6)]
        rank = sum(stirling) - sum(comb(n, k) * dimensions[k] for k in range(n))
        assert 120 * rank == 4**n + 10 * 2**n + 20 + 44 * (-1)**n
        dimensions.append(rank)
    return dimensions


def parity_margin(n):
    return 4**n - 240*n - 30 * (3**n + 3 + (8*n - 4) * 4**(n//2 + 1))


if __name__ == "__main__":
    assert unaveraged_ranks(30)[12] == 140152
    print("Unaveraged dimension at C12: 140152, by restricted Bell inversion")
    for n, expected in ((11, 1699), (12, 6226), (13, 21945), (14, 81433)):
        rank = averaged_rank(n)
        assert rank == expected
        print(f"C{n} averaged rank: {rank}")
    for n, expected in ((13, 17378), (14, 49142)):
        upper = orbit_upper_bound(n)
        assert upper == expected < averaged_rank(n)
        print(f"C{n} good-orbit upper bound: {upper}")
    for n in (15, 16):
        margin = parity_margin(n)
        assert margin > 0
        print(f"C{n} general estimate integer margin: {margin}")
