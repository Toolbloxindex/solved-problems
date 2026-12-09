"""Exact modular certificate for Phi_105+1 and checks of the ternary collision list."""

from collections import Counter
from functools import cache
from itertools import combinations
import json
from math import isqrt, prod


def trim(coefficients):
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def divmod_poly(dividend, divisor, prime=None):
    remainder = dividend.copy()
    count = max(0, len(remainder) - len(divisor) + 1)
    quotient = [0] * count
    inverse = pow(divisor[-1], -1, prime) if prime else 1
    if not prime:
        assert divisor[-1] == 1
    for shift in range(count - 1, -1, -1):
        coefficient = inverse * remainder[shift + len(divisor) - 1]
        if prime:
            coefficient %= prime
        quotient[shift] = coefficient
        for index, value in enumerate(divisor, shift):
            remainder[index] -= coefficient * value
            if prime:
                remainder[index] %= prime
    return trim(quotient), trim(remainder)


def multiply(left, right, prime):
    if not (left and right):
        return []
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return trim([a % prime for a in product])


def power_mod(base, exponent, modulus, prime):
    result = [1]
    while exponent:
        if exponent % 2:
            result = divmod_poly(multiply(result, base, prime), modulus, prime)[1]
        exponent //= 2
        if exponent:
            base = divmod_poly(multiply(base, base, prime), modulus, prime)[1]
    return result


def gcd_poly(left, right, prime):
    while right:
        left, right = right, divmod_poly(left, right, prime)[1]
    inverse = pow(left[-1], -1, prime)
    return [(value * inverse) % prime for value in left]


@cache
def cyclotomic(index):
    result = [-1] + [0] * (index - 1) + [1]
    for divisor in range(1, index):
        if index % divisor == 0:
            result, remainder = divmod_poly(result, cyclotomic(divisor))
            assert not remainder
    return result


def distinct_degrees(poly, prime):
    reduced = [value % prime for value in poly]
    derivative = trim([i * coefficient % prime for i, coefficient in enumerate(reduced)][1:])
    if gcd_poly(reduced, derivative, prime) != [1]:
        return None
    remaining = reduced
    frobenius = [0, 1]
    step = 1
    degrees = []
    while 2 * step <= len(remaining) - 1:
        frobenius = power_mod(frobenius, prime, remaining, prime)
        difference = frobenius + [0] * max(0, 2 - len(frobenius))
        difference[1] = (difference[1] - 1) % prime
        block = gcd_poly(remaining, trim(difference), prime)
        block_degree = len(block) - 1
        assert block_degree % step == 0
        degrees.extend([step] * (block_degree // step))
        remaining, remainder = divmod_poly(remaining, block, prime)
        assert not remainder
        step += 1
    if len(remaining) > 1:
        degrees.append(len(remaining) - 1)
    assert sum(degrees) == len(reduced) - 1
    return degrees


def proper_degrees(profile):
    totals = {0}
    for degree in profile:
        totals |= {total + degree for total in totals}
    return totals - {0, sum(profile)}


def prime_numbers(limit):
    return [n for n in range(2, limit + 1) if all(n % d for d in range(2, isqrt(n) + 1))]


def subset_counts(exponents):
    return Counter(sum(subset) for size in range(len(exponents) + 1)
                   for subset in combinations(exponents, size))


def check_collisions(limit):
    counts = Counter()
    max_norm = 0
    for p, q, r in combinations(prime_numbers(limit)[1:], 3):
        positive = subset_counts((p, q, r, p * q * r))
        negative = subset_counts((1, p * q, p * r, q * r))
        assert max(positive.values()) == 1
        overlap = (set(positive) & set(negative)) - {0}
        assert overlap == ({p * q + 1} if r in (p * q + 1 - p, p * q + 1 - q)
                           else {p * q} if r == p * q - p - q else set())
        internal = {exponent for exponent, count in negative.items() if count > 1}
        assert internal == ({q * r} if r * (q - p) == p * q + 1
                            else {q * r + 1} if r * (q - p) == p * q - 1 else set())
        norm = sum(coefficient ** 2 for coefficient in (positive + negative).values())
        assert norm == 34 + 2 * (len(overlap) + len(internal)) <= 38
        counts[bool(overlap or internal)] += 1
        max_norm = max(max_norm, norm)
    return {"prime_limit": limit, "triples": sum(counts.values()), "collisions": counts[True],
            "maximum_squared_norm": max_norm}


def check_seed():
    index = 105
    seed = cyclotomic(index).copy()
    seed[0] += 1
    possible = set(range(1, len(seed) - 1))
    profiles = {}
    for prime in prime_numbers(43):
        profile = distinct_degrees(seed, prime)
        if profile is not None and not possible <= proper_degrees(profile):
            possible &= proper_degrees(profile)
            profiles[prime] = profile
        if not possible:
            break
    assert not possible
    positive = subset_counts((3, 5, 7, 105))
    negative = subset_counts((1, 15, 21, 35))
    left_norm = sum(coefficient ** 2 for coefficient in positive.values())
    right_norm = sum(coefficient ** 2 for coefficient in negative.values())
    inner_product = sum(coefficient * negative[exponent] for exponent, coefficient in positive.items())
    degree_in_x = max(max(positive), max(negative))
    squared_norm = 2 * (left_norm * right_norm + inner_product ** 2)
    assert (degree_in_x, squared_norm) == (120, 584)
    return {"split_degree_in_x": degree_in_x, "split_squared_norm": squared_norm, "index": index, "degree": len(seed) - 1, "coefficients_ascending": seed,
            "DDF": profiles, "proper_degree_intersection": sorted(possible)}


if __name__ == "__main__":
    print(json.dumps({"seed": check_seed(), "collision_check": check_collisions(101)}, sort_keys=True))
