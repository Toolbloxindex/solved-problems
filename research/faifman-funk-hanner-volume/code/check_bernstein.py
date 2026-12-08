"""Recheck signs using the ordinary coefficients of the Möbius transform."""
from collections import defaultdict
from itertools import product
from math import comb, prod

from certify_eight import one_cap, two_caps


def transformed_coefficients(polynomial, degree):
    # Multiply P(z/(1+z)) by the product of (1+z_i)**degree_i.
    # Each resulting coefficient has the sign of its Bernstein counterpart.
    coefficients = defaultdict(int)
    for exponents, coefficient in polynomial.items():
        remaining = tuple(d - k for d, k in zip(degree, exponents))
        assert min(remaining) >= 0
        for increments in product(*(range(r + 1) for r in remaining)):
            index = tuple(k + i for k, i in zip(exponents, increments))
            coefficients[index] += coefficient * prod(
                comb(r, i) for r, i in zip(remaining, increments))
    return coefficients


def main():
    cases = (
        ("single", one_cap()[0], (5, 5, 5), 171),
        ("double", two_caps()[0], (9, 7, 4), 179),
    )
    for name, polynomial, degree, expected in cases:
        coefficients = transformed_coefficients(polynomial, degree)
        assert all(coefficient >= 0 for coefficient in coefficients.values())
        positive = sum(coefficient > 0 for coefficient in coefficients.values())
        assert positive == expected
        print(f"{name} Möbius transform positive={positive}, nonnegative throughout")
        if name == "single":
            assert coefficients[5, 5, 5] == 0
            assert [coefficients[i] for i in ((4, 5, 5), (5, 4, 5), (5, 5, 4))] == [320]*3
        else:
            assert coefficients[0, 0, 0] == 20


if __name__ == "__main__":
    main()
