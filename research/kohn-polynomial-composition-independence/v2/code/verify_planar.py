"""Exact coefficient checks for the planar threshold research note."""

from itertools import combinations
from math import comb


def mul(left, right):
    product = {}
    for i, a in left.items():
        for j, b in right.items():
            product[i + j] = product.get(i + j, 0) + a * b
    return {degree: value for degree, value in product.items() if value}


def power(base, exponent):
    product = {0: 1}
    for _ in range(exponent):
        product = mul(product, base)
    return product


def add_weighted(pairs):
    total = {}
    for weight, poly in pairs:
        for degree, value in poly.items():
            total[degree] = total.get(degree, 0) + weight * value
    return {degree: value for degree, value in total.items() if value}


def shift_outer(outer, slope, shift):
    return add_weighted(
        (coefficient, power({1: slope, 0: shift}, degree))
        for degree, coefficient in outer.items()
    )


def main():
    parallel_checks = 0
    contact_checks = 0
    space_checks = 0
    for degree in range(6, 14):
        outer = {degree: 1, degree - 2: 2, degree - 3: -3, 0: 7}
        for slope, shift, expected in [(2, 1, 1), (-1, 2, 1), (2, 0, 2), (-1, 0, 3)]:
            shifted = shift_outer(outer, slope, shift)
            difference = add_weighted([(1, shifted), (-slope**degree, outer)])
            assert max(difference) == degree - expected
            parallel_checks += 1

        for a, b, c in combinations(range(-3, 4), 3):
            weights = (b - c, c - a, a - b)
            expanded = add_weighted(
                (weight, power({0: 1, 1: slope}, degree))
                for weight, slope in zip(weights, (a, b, c))
            )
            assert min(expanded) == 2
            assert expanded[2] == comb(degree, 2) * sum(
                weight * slope**2 for weight, slope in zip(weights, (a, b, c))
            )
            contact_checks += 1

        expanded = add_weighted([
            (1, power({0: 1, 1: 1}, degree)),
            (-1, power({0: 1, 1: 2}, degree)),
            (3, {degree: 1}),
        ])
        assert min(expanded) == 1
        contact_checks += 1

        for d, s in [(7, 5), (11, 8), (13, 9)]:
            for e in range(2 * s - d - 1, 2 * s - d + 2):
                inputs = [
                    {d: 1},
                    {d: 1, s: 3, e: -3 * (degree - 1)},
                    {d: 1, s: 6, e: -15 * (degree - 1)},
                ]
                lhs = add_weighted(
                    (weight, power(poly, degree))
                    for weight, poly in zip((1, -2, 1), inputs)
                )
                cutoff = max((degree - 1) * d + e, (degree - 2) * d + 2 * s)
                if e == 2 * s - d:
                    assert max(lhs) < cutoff
                else:
                    assert max(lhs) == cutoff
                space_checks += 1

    print(f"PASS: {parallel_checks} parallel-direction degree checks")
    print(f"PASS: {contact_checks} binary-form contact checks")
    print(f"PASS: {space_checks} equal-degree leading-cancellation checks")


if __name__ == "__main__":
    main()
