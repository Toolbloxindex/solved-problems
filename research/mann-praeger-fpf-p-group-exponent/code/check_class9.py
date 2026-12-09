"""Check the finite-field arithmetic in the class-nine fifth-power proof."""

from itertools import combinations
from math import factorial


PRIME = 5
FIELD = range(PRIME)
NONZERO = range(1, PRIME)


def bracket_coefficient(lower, upper):
    numerator = sum(
        j**lower * k**upper - j**upper * k**lower
        for j, k in combinations(FIELD, 2)
    )
    return numerator * pow(2 * factorial(lower) * factorial(upper), -1, PRIME) % PRIME


def associative_coefficients(step):
    """Expand the log of a product of exponentials to tensor degree two."""
    vectors = [
        [(step * j) ** power * pow(factorial(power), -1, PRIME) % PRIME
         for power in range(4)]
        for j in FIELD
    ]
    linear = [0] * 4
    quadratic = [[0] * 4 for _ in range(4)]
    half = pow(2, -1, PRIME)
    for vector in vectors:
        for r in range(4):
            for s in range(4):
                quadratic[r][s] += (linear[r] + half * vector[r]) * vector[s]
        for r in range(4):
            linear[r] += vector[r]
    return [
        [(quadratic[r][s] - half * linear[r] * linear[s]) % PRIME for s in range(4)]
        for r in range(4)
    ]


def main():
    pairs = list(combinations(range(4), 2))
    coefficients = [bracket_coefficient(r, s) for r, s in pairs]
    assert coefficients == [0, 0, 4, 1, 0, 2]
    for step in FIELD:
        tensor = associative_coefficients(step)
        for (r, s), coefficient in zip(pairs, coefficients, strict=True):
            expected = coefficient * step ** (r + s) % PRIME
            assert tensor[r][s] == expected
            assert tensor[s][r] == (-expected) % PRIME
        assert all(tensor[r][r] == 0 for r in range(4))
    print("Quadratic BCH coefficients in pair order", coefficients)
    print("Tensor-product expansion agrees at all five field elements")

    field_sums = [sum(i**degree for i in FIELD) % PRIME for degree in range(8)]
    assert field_sums == [0, 0, 0, 0, 4, 0, 0, 0]
    average = pow(len(NONZERO), -1, PRIME)
    nonzero_averages = [average * sum(a**degree for a in NONZERO) % PRIME
                        for degree in range(6)]
    assert nonzero_averages == [1, 0, 0, 0, 1, 0]
    for a_degree in range(8):
        for i_degree in range(8 - a_degree):
            numerator = sum(a**a_degree * i**i_degree for a in NONZERO for i in FIELD)
            assert (average * numerator - 0**a_degree * field_sums[i_degree]) % PRIME == 0
    assert all((i**5 - i) % PRIME == 0 for i in FIELD)
    assert (coefficients[2] - coefficients[3]) % PRIME == 3
    print("Field sums, nonzero averages, monomial interpolation and polarization agree")


if __name__ == "__main__":
    main()
