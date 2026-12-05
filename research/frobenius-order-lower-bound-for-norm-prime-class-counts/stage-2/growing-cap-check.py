#!/usr/bin/env python3
"""Exact controls for local exclusions and square-modulus Selberg weights."""
from fractions import Fraction
from itertools import product
from math import lcm, prod

from sanity import prime


def forbidden(r, d, b):
    """Enumerate residue classes by the actual divisibility conditions."""
    modulus = r * r
    return {
        t for t in range(modulus)
        if t % r == 0
        or (r % 3 == 2 and (t - 8) % r == 0 and (t - 8) % modulus != 0)
        or (
            r % d != 1
            and (1 + d * (t - b)) % r == 0
            and (1 + d * (t - b)) % modulus != 0
        )
    }


def check_local_conditions():
    tested = 0
    three_conditions = 0
    skipped = 0
    for d in range(3, 42, 2):
        for b in range(1, d + 1):
            exceptional = 6 * d * (d * b - 1) * (d * (b - 8) - 1)
            for r in range(5, 80):
                if not prime(r):
                    continue
                if exceptional % r == 0:
                    skipped += 1
                    continue
                active = (r % 3 == 2) + (r % d != 1)
                assert len(forbidden(r, d, b)) == r + (r - 1) * active
                tested += 1
                three_conditions += active == 2
    assert three_conditions > 0 and skipped > 0
    # At (d,b,r)=(3,2,5) the primality condition subsumes the kernel condition.
    assert len(forbidden(5, 3, 2)) == 9
    print(f"local residue counts: {tested} cases, {three_conditions} with all three conditions")
    print(f"excluded-prime branches: {skipped}; collision control passed")


def check_selberg_weights():
    primes = (5, 7, 11)
    d, b = 9, 8
    forbidden_sets = {r: forbidden(r, d, b) for r in primes}
    densities = {r: Fraction(len(forbidden_sets[r]), r * r) for r in primes}
    divisors = {}
    for indicator in product((False, True), repeat=len(primes)):
        factors = tuple(r for r, present in zip(primes, indicator) if present)
        divisors[prod(factors)] = factors
    g = {m: prod(densities[r] for r in factors) for m, factors in divisors.items()}
    h = {
        m: prod(densities[r] / (1 - densities[r]) for r in factors)
        for m, factors in divisors.items()
    }
    for level in (1, 7, 40, 100, 385):
        support = [m for m in divisors if m <= level]
        total = sum(h[m] for m in support)
        weights = {}
        for m in support:
            coprime_sum = sum(
                h[n] for n in support
                if m * n <= level and set(divisors[m]).isdisjoint(divisors[n])
            )
            weights[m] = (-1)**len(divisors[m]) * Fraction(h[m], g[m]) * coprime_sum / total
        assert weights[1] == 1 and all(abs(w) <= 1 for w in weights.values())
        main = sum(weights[m] * weights[n] * g[lcm(m, n)] for m in support for n in support)
        assert main == Fraction(1, total)
        direct = Fraction()
        upper = Fraction()
        for t in range(1, 1000):
            in_forbidden = {r for r in primes if t % (r * r) in forbidden_sets[r]}
            direct += not in_forbidden
            upper += sum(weights[m] for m in support if in_forbidden.issuperset(divisors[m])) ** 2
        assert direct <= upper
    print("square-modulus weights: 5 truncations checked in exact rational arithmetic")


if __name__ == "__main__":
    check_local_conditions()
    check_selberg_weights()
