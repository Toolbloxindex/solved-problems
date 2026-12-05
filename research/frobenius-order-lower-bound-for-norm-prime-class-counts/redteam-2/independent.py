#!/usr/bin/env python3
"""Finite adversarial checks for the Stage 2 written argument."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def group_fixtures():
    # Count conjugacy classes by uniting the edges of generator conjugations.
    for moduli in ((), (7,), (5, 5), (19,), (19, 19), (7, 13)):
        vectors = tuple(product(*(range(p) for p in moduli)))
        indices = {vector: i for i, vector in enumerate(vectors)}
        if moduli == (5, 5):
            images = [(-y % 5, (x - y) % 5) for x, y in vectors]
        else:
            roots = [next(x for x in range(2, p) if pow(x, 3, p) == 1) for p in moduli]
            images = [tuple(x * root % p for x, root, p in zip(v, roots, moduli)) for v in vectors]
        perms = [[indices[v] for v in vectors], [indices[v] for v in images]]
        perms.append([perms[1][i] for i in perms[1]])
        assert [perms[1][i] for i in perms[2]] == perms[0]
        assert all(i != j for i, j in enumerate(perms[1]) if i)
        size = len(vectors) * 19
        parents = list(range(9 * size))

        def find(i):
            while parents[i] != i:
                parents[i] = parents[parents[i]]
                i = parents[i]
            return i

        def join(i, j):
            parents[find(i)] = find(j)

        steps = [tuple(int(i == j) for j in range(len(moduli))) for i in range(len(moduli))]
        for j in range(9):
            shift_b = (1 - pow(4, j, 19)) % 19
            shifts_a = [
                tuple((x - y) % p for x, y, p in zip(step, vectors[perms[j % 3][indices[step]]], moduli))
                for step in steps
            ]
            for i, a in enumerate(vectors):
                translations = [
                    indices[tuple((x + y) % p for x, y, p in zip(a, shift, moduli))]
                    for shift in shifts_a
                ]
                for b in range(19):
                    v = j * size + 19 * i + b
                    join(v, j * size + 19 * perms[1][i] + 4 * b % 19)
                    join(v, j * size + 19 * i + (b + shift_b) % 19)
                    for k in translations:
                        join(v, j * size + 19 * k + b)
        counts = Counter(find(i) // size for i in range(len(parents)) if find(i) == i)
        a = len(vectors)
        expected = [1 + (a - 1) // 3 + 2 * a] + [1] * 8
        expected[3] = expected[6] = 1 + (a - 1) // 3
        assert [counts[j] for j in range(9)] == expected
        print(f"generator conjugation A={moduli}: order={len(parents)}, classes={sum(counts.values())}, cosets={expected}")


def prime_powers(n):
    p = 2
    powers = []
    while p * p <= n:
        if n % p == 0:
            q = 1
            while n % p == 0:
                q *= p
                n //= p
            powers.append((p, q))
        p += 1
    if n > 1:
        powers.append((n, n))
    return powers


def overlap_fixtures():
    # Enumerate target values by integer pairs and kernel sizes by factoring.
    limit = 30_000
    radius = isqrt(4 * limit // 9)
    targets = set()
    for x in range(-radius, radius + 1):
        for y in range(-radius, radius + 1):
            norm = x * x - x * y + y * y
            t = 8 + 3 * norm
            if 11 < t <= limit and norm % 6 == 1 and prime(t):
                targets.add(t)
    primes = [r for r in range(5, 70) if prime(r)]
    feasible = Counter()
    masks_hit = Counter()
    candidate_checks = 0
    for t in sorted(targets):
        absolute_norm = (t - 8) // 3
        assert all(p % 3 != 2 or q % 3 == 1 for p, q in prime_powers(absolute_norm))
        for d in (3, 5, 7, 9, 15, 25, 45):
            for b in range(1, d + 1):
                if b >= t:
                    continue
                n = 1 + d * (t - b)
                factors = dict(prime_powers(n))
                fits_kernel = all((q - 1) % d == 0 for q in factors.values())
                if fits_kernel and b == d:
                    feasible[d] += 1
                e = 6 * d * (d * b - 1) * (d * (b - 8) - 1)
                for r in primes:
                    if e % r == 0 or r >= t:
                        continue
                    mask = (t % r == 0, r % 3 == 2 and (t - 8) % r == 0 and (t - 8) % (r * r) != 0,
                            r % d != 1 and n % r == 0 and n % (r * r) != 0)
                    assert not mask[0] and not mask[1]
                    assert mask[2] == (r % d != 1 and factors.get(r) == r)
                    assert not (mask[2] and fits_kernel)
                    masks_hit[mask] += 1
                candidate_checks += 1
    assert feasible[3] and feasible[45] and masks_hit[(False, False, True)]
    print(f"norm primes through {limit}: {len(targets)}. Candidate (t,d,b) checks: {candidate_checks}.")
    print(f"local kernel rejections: {masks_hit[(False, False, True)]}. Counts admitting cyclic complement:", sorted(feasible.items()))


def solve(matrix, rhs):
    augmented = [[*row, v] for row, v in zip(matrix, rhs)]
    for j in range(len(rhs)):
        pivot = next(k for k in range(j, len(rhs)) if augmented[k][j])
        augmented[j], augmented[pivot] = augmented[pivot], augmented[j]
        denominator = augmented[j][j]
        augmented[j] = [v / denominator for v in augmented[j]]
        for k, row in enumerate(augmented):
            if k != j:
                augmented[k] = [v - row[j] * w for v, w in zip(row, augmented[j])]
    return [row[-1] for row in augmented]


def sieve_fixtures():
    checks = 0
    collisions = 0
    for d, b, primes in ((3, 2, (5, 7, 11)), (5, 4, (7, 11, 13)), (25, 24, (5, 7, 11, 17))):
        local = {}
        for p in primes:
            # Build the three masks by lifting their roots separately.
            masks = [set(range(0, p * p, p))]
            if p % 3 == 2:
                masks.append({(8 + k * p) % (p * p) for k in range(1, p)})
            if gcd(p, d) == 1 and p % d != 1:
                root = (b - pow(d, -1, p * p)) % (p * p)
                masks.append({(root + k * p) % (p * p) for k in range(1, p)})
            local[p] = set.union(*masks)
            e = 6 * d * (d * b - 1) * (d * (b - 8) - 1)
            if e % p:
                assert len(local[p]) == sum(map(len, masks))
            collisions += len(local[p]) < sum(map(len, masks))
        all_products = {prod(powers) for powers in product(*[(1, p) for p in primes])}
        local_density = {p: Fraction(len(local[p]), p * p) for p in primes}
        g = {m: prod((rate for p, rate in local_density.items() if m % p == 0), start=Fraction(1)) for m in all_products}
        for y in (1, 5, 11, 50, 150, 500):
            divisors = sorted(m for m in all_products if m <= y)
            joins = {lcm(m, n) for m in divisors for n in divisors}
            matrix = [[g[lcm(m, n)] for n in divisors] for m in divisors]
            inverse_column = solve(matrix, [Fraction(m == 1) for m in divisors])
            norm = sum(prod((rate / (1 - rate) for p, rate in local_density.items() if m % p == 0)) for m in divisors)
            assert inverse_column[0] == norm
            weights = dict(zip(divisors, (v / norm for v in inverse_column)))
            assert weights[1] == 1 and all(abs(v) <= 1 for v in weights.values())
            for x in (100, 1469):
                squares = []
                survivors = 0
                measured = Counter()
                for n in range(1, x + 1):
                    modulus = prod(p for p, residues in local.items() if n % (p * p) in residues)
                    divisibility = [m for m in divisors if modulus % m == 0]
                    measured.update(m for m in joins if modulus % m == 0)
                    survivors += modulus == 1
                    squares.append(sum(weights[m] for m in divisibility) ** 2)
                assert survivors <= sum(squares)
                assert all(abs(measured[m] - x * g[m]) <= m * m for m in joins)
                checks += 1
    assert collisions
    print(f"independent exact Selberg normal equations and interval counts: {checks} checks, {collisions} active collision controls")


if __name__ == "__main__":
    group_fixtures()
    overlap_fixtures()
    sieve_fixtures()
