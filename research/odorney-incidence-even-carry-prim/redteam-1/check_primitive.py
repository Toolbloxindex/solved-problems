#!/usr/bin/env python3
"""Independent finite-field check using the signed monomials of O'Dorney's M."""

from functools import cache, reduce
from itertools import combinations_with_replacement, product
from operator import xor


def subtract_scaled(vector, pivot, scale, prime):
    for key, value in pivot.items():
        coefficient = (vector.get(key, 0) - scale * value) % prime
        if coefficient:
            vector[key] = coefficient
        else:
            vector.pop(key, None)


def reduce_column(vector, pivots, prime, lift=None):
    while vector:
        lead = min(vector)
        column, preimage = pivots.get(lead, (None, None))
        if column is None:
            pivots[lead] = (vector, lift)
            return True
        scale = vector[lead] * pow(column[lead], -1, prime) % prime
        subtract_scaled(vector, column, scale, prime)
        if lift is not None:
            subtract_scaled(lift, preimage, scale, prime)
    return False


@cache
def monomials(weight):
    layers = [[] for _ in range(sum(weight) + 1)]
    for z in product(*(range(cap + 1) for cap in weight)):
        w = tuple(b - u - 1 for b, u in zip(z, weight))
        layers[sum(z)].append((z, w))
    return layers


def omega(vector, prime):
    result = {}
    for (z, w), coefficient in vector.items():
        for i, exponent in enumerate(w):
            if exponent < -1:
                raised = (z[:i] + (z[i] + 1,) + z[i + 1:],
                          w[:i] + (exponent + 1,) + w[i + 1:])
                value = (result.get(raised, 0) + coefficient) % prime
                if value:
                    result[raised] = value
                else:
                    result.pop(raised, None)
    return result


def power(vector, exponent, prime):
    for _ in range(exponent):
        vector = omega(vector, prime)
    return vector


@cache
def kernel(weight, degree, prime):
    pivots = {}
    solutions = []
    for monomial in monomials(weight)[degree]:
        lift = {monomial: 1}
        if not reduce_column(omega(lift, prime), pivots, prime, lift):
            solutions.append(lift)
    return solutions


@cache
def shifts(weight, prime):
    """Enumerate multipliers left after pulling pth powers inside Frobenius."""
    multipliers = []
    for r in product(range(prime), repeat=len(weight)):
        s = tuple((prime - 1 + x - u) % prime for x, u in zip(r, weight))
        source = tuple((u - prime + 1 - x + y) // prime
                       for u, x, y in zip(weight, r, s))
        if min(source) >= 0:
            multipliers.append((r, s, source))
    return multipliers


def frobenius_span(weight, degree, prime):
    pivots = {}
    for r, s, source in shifts(weight, prime):
        t, remainder = divmod(degree - sum(r) - prime + 1, prime)
        if remainder or not 0 <= t <= sum(source):
            continue
        for vector in kernel(source, t, prime):
            raised = {}
            for (z, w), coefficient in vector.items():
                image = (tuple(prime * a + x for a, x in zip(z, r)),
                         tuple(prime * b + y for b, y in zip(w, s)))
                assert max(image[1]) < 0
                raised[image] = coefficient  # F fixes the prime field.
            image = power(raised, prime - 1, prime)
            assert all(sum(z) == degree and tuple(a - b - 1 for a, b in zip(z, w)) == weight
                       for z, w in image)
            assert not omega(image, prime)
            reduce_column(image, pivots, prime)
    return pivots


def block_counts(weight, prime):
    """Recover ungraded multiplicities by successive differences of ranks."""
    ranks = []
    for j in range(prime + 1):
        rank = 0
        for layer in monomials(weight):
            pivots = {}
            for monomial in layer:
                reduce_column(power({monomial: 1}, j, prime), pivots, prime)
            rank += len(pivots)
        ranks.append(rank)
    return {j: ranks[j - 1] - 2 * ranks[j] + ranks[j + 1] for j in range(1, prime)}


def carry_condition(weight, prime):
    total = sum(weight)
    if total % 2 or max(weight) > total // 2:
        return 0
    digits = [total // 2 - u for u in weight] + [1]
    carry = 0
    while any(digits) or carry:
        carry = (carry + sum(a % prime for a in digits)) // prime
        if carry % 2:
            return 0
        digits = [a // prime for a in digits]
    return 1


def verify_weight(weight, prime):
    counts = block_counts(weight, prime)
    total = sum(weight)
    for degree in range(total + 1):
        span = frobenius_span(weight, degree, prime)
        actual = len(kernel(weight, degree, prime)) - len(span)
        difference = 2 * degree - total + 1
        assert actual == counts.get(difference, 0), (prime, weight, degree, actual, counts)
        if difference == 1 and len(weight) == 3:
            assert actual == carry_condition(weight, prime), (prime, weight, degree, actual)
        if difference == 1 and prime == 2:
            nim = all(u % 2 == 0 for u in weight) and reduce(xor, (u // 2 for u in weight)) == 0
            assert actual == nim, (prime, weight, degree, actual)
    return total + 1


def main():
    weights_checked = layers_checked = 0
    for n, prime, bound in ((3, 2, 13), (3, 3, 15), (3, 5, 15),
                            (3, 7, 11), (4, 2, 10), (4, 3, 9), (5, 2, 8)):
        for u in combinations_with_replacement(range(bound + 1), n):
            if sum(u) <= bound:
                layers_checked += verify_weight(u, prime)
                weights_checked += 1
    for prime, u in ((3, (3, 3, 3, 3)), (3, (4, 3, 3)), (3, (9, 9, 0)),
                     (3, (12, 12, 12)), (3, (16, 9, 9)), (3, (16, 16, 16)),
                     (3, (20, 20, 0)), (5, (5, 5, 6)), (5, (6, 6, 6)),
                     (5, (5, 6, 7)), (5, (8, 8, 8)), (5, (9, 10, 11))):
        layers_checked += verify_weight(u, prime)
        weights_checked += 1

    witness = ((1, 1, 0), (1, 0, 1), (0, 1, 1))
    weight = (1, 1, 1)
    basis = [(z, tuple(value - 2 for value in z)) for z in witness]
    cycle = {basis[0]: 1, basis[1]: 2}
    span = frobenius_span(weight, 2, 3)
    assert len(span) == 1 and not omega(cycle, 3)
    for vector, _ in span.values():
        assert (vector.get(basis[0], 0) + 2 * vector.get(basis[2], 0)) % 3 == 0
    assert (cycle.get(basis[0], 0) + 2 * cycle.get(basis[2], 0)) % 3 == 1
    for p, expected in ((3, 1), (5, 2), (7, 2)):
        assert len(kernel(weight, 2, p)) - len(frobenius_span(weight, 2, p)) == expected
    assert len(kernel((3, 3, 3, 3), 6, 3)) == 4
    assert len(frobenius_span((3, 3, 3, 3), 6, 3)) == 1

    print(f"Verified {weights_checked} prime-weight pairs and {layers_checked} weight degrees.")
    print("The (d,e)=(1,3) witness survives for p=3,5,7 and the p=3 functional separates it.")
    print("The boxed weight in Remark 4.3 has primitive multiplicity 4 - 1 = 3.")


if __name__ == "__main__":
    main()
