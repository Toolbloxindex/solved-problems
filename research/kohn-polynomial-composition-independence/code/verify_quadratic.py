"""Replay the operators and coefficient formulas in QUADRATIC-THRESHOLD.md."""

from fractions import Fraction
from math import comb


def evaluate(coefficients, point):
    value = Fraction(0)
    for coefficient in reversed(coefficients):
        value = value * point + coefficient
    return value


def translate(coefficients, shift):
    result = [Fraction(0)] * len(coefficients)
    for degree, coefficient in enumerate(coefficients):
        for target in range(degree + 1):
            result[target] += coefficient * comb(degree, target) * shift ** (degree - target)
    return result


def average_even(coefficients, half_width):
    """Average an even polynomial on [t-half_width, t+half_width].

    Input and output coefficients are in the square variable.
    """
    result = [Fraction(0)] * len(coefficients)
    for degree, coefficient in enumerate(coefficients):
        for target in range(degree + 1):
            power = 2 * (degree - target)
            result[target] += (
                coefficient * comb(2 * degree, power) * half_width**power / (power + 1)
            )
    return result


def verify_relation(degree, centers, polynomial):
    lengths = [centers[1] - centers[2], centers[2] - centers[0], centers[0] - centers[1]]
    averaged = [average_even(polynomial, length) for length in lengths]
    antiderivative = [
        coefficient / (2 * index + 1) for index, coefficient in enumerate(polynomial)
    ]

    def integral_at(point):
        return point * evaluate(antiderivative, point**2)

    # Replay the relation by binomial expansion and by evaluation of the
    # integrals, without using the expanded translates in the second check.
    relation = [Fraction(0)] * (2 * degree + 1)
    for center, length, coefficients in zip(centers, lengths, averaged, strict=True):
        even = [Fraction(0)] * (2 * degree + 1)
        even[::2] = coefficients
        for index, value in enumerate(translate(even, -center)):
            relation[index] += length * value
    assert all(value == 0 for value in relation)

    for point in range(2 * degree + 1):
        terms = []
        for center, length, coefficients in zip(centers, lengths, averaged, strict=True):
            argument = point - center
            integral = (integral_at(argument + length) - integral_at(argument - length)) / 2
            assert length * evaluate(coefficients, argument**2) == integral
            terms.append(integral)
        assert sum(terms) == 0
    return lengths, averaged


def centered(coefficients):
    degree = len(coefficients) - 1
    beta = coefficients[-2] / degree
    translated = translate(coefficients, -beta)
    assert translated[-2] == 0
    return translated


def verify_coefficients(degree, polynomial, lengths, averaged):
    q1, q2 = polynomial[-2], polynomial[-3]
    quadratic = []
    for length, coefficients in zip(lengths, averaged, strict=True):
        x = length**2
        assert coefficients[-2] == q1 + Fraction(degree * (2 * degree - 1), 3) * x
        expected = (
            q2 - Fraction(degree - 1, 2 * degree) * q1**2
            - Fraction(2 * (degree - 1), 3) * q1 * x
            - Fraction(2 * degree * (degree - 1) * (2 * degree - 1) * (degree + 1), 45) * x**2
        )
        quadratic.append(centered(coefficients))
        assert quadratic[-1][-3] == expected

    for j in range(3, min(6, degree - 1) + 1):
        modified = polynomial.copy()
        modified[degree - j + 1] += 1
        changes = [
            centered(average_even(modified, length))[degree - j] - coefficients[degree - j]
            for length, coefficients in zip(lengths, quadratic, strict=True)
        ]
        for index in (1, 2):
            delta_square = lengths[index] ** 2 - lengths[0] ** 2
            assert changes[index] - changes[0] == -Fraction(
                2 * (degree - j + 1) * (j - 1), 3
            ) * delta_square

        modified = polynomial.copy()
        modified[degree - j] += 1
        for length, coefficients in zip(lengths, quadratic, strict=True):
            assert centered(average_even(modified, length))[degree - j] == coefficients[degree - j] + 1


def main():
    for degree in (6, 7, 8, 12, 13):
        polynomial = [Fraction((-1) ** index * (index**2 + 1), index + 2)
                      for index in range(degree)] + [Fraction(1)]
        for third_center in (Fraction(3, 5), Fraction(1, 2), Fraction(-2), Fraction(2)):
            centers = [Fraction(0), Fraction(1), third_center]
            lengths, averaged = verify_relation(degree, centers, polynomial)
            verify_coefficients(degree, polynomial, lengths, averaged)
        print(f"Degree {degree}: four rational center configurations passed expansion and evaluation.")

    # Only orders at most six can cause any equality at the indices in the proof.
    for end, bound in ((5, 1), (6, 2)):
        multiplicity = max(sum(j % order == 0 for j in range(3, end + 1))
                           for order in range(2, 7))
        assert multiplicity == bound
        print(f"Indices 3 through {end}: maximum of {bound} multiples of one order greater than one.")


if __name__ == "__main__":
    main()
