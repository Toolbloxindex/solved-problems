"""Check the Stage 5 Gram formulas against exact Bernstein coefficient vectors."""

from fractions import Fraction
from math import factorial, prod
from time import monotonic

from stage4_gram import coefficients, first_coefficient


def anchored_coefficients(p, r, s):
    half_sum = (p + r + s) // 2
    differences = (half_sum - p, half_sum - r, half_sum - s)
    gaunt = Fraction(factorial(half_sum), prod(factorial(i) for i in differences))**2
    gaunt *= Fraction(prod(factorial(2*i) for i in differences), factorial(2*half_sum + 1))
    first = gaunt * Fraction(p*(p+1) + s*(s+1) - r*(r+1), 2*s*(s+1))
    assert first == first_coefficient((p, 0), (r, s)) and first > 0
    return tuple(first * Fraction(prod(p * (p + 1) - i * (i + 1)
                                      for i in range(1, j)), factorial(j - 1))
                 for j in range(1, p + 1))


def transfer_numerator(d, z):
    """Numerator with denominator 8(d+1)(2p-3)(2p+3), p=d+z+1."""
    return (-24 + 6*d + 79*d**2 + 62*d**3 + 13*d**4
            + z * (-34 + 187*d + 209*d**2 + 54*d**3)
            + z*z * (124 + d * (221 + 81*d))
            + z**3 * (74 + 52*d)
            + 12*z**4)


def transfer_coefficients(p):
    f_lead = Fraction(factorial(2*p), 2**p * factorial(p)**2)
    g_lead = Fraction(factorial(2*p-2), 2**(p-1) * factorial(p-1)**2)
    for j in range(1, p + 1):
        d, z = p-j, j-1
        norm = Fraction(factorial(p+z), (2*p+1)*factorial(p-z))
        f_derivative_lead = f_lead * 2**z * factorial(p) / factorial(p-z)
        g_derivative_lead = g_lead * 2**z * factorial(p-1) / factorial(p-1-z)
        scale = Fraction(g_derivative_lead, f_derivative_lead) * norm / factorial(z)
        yield scale * Fraction(transfer_numerator(d, z), 8*(d+1)*(2*p-3)*(2*p+3))
    # At j=p+1 only two terms survive, both with constant derivatives.
    f_final = f_lead * 2**p * factorial(p)
    g_final = g_lead * 2**(p-1) * factorial(p-1)
    weighted = Fraction(factorial(p)**2, factorial(2*p+1))
    mean_t_squared = Fraction(1, 2*p+3)
    yield f_final * g_final * weighted * (
        (5-mean_t_squared) / (2*factorial(p-1))
        + 3*(1-mean_t_squared) / (4*factorial(p-2))
    )


def main():
    start = monotonic()
    count_anchors = count_transfers = count_coefficients = 0
    for p in range(2, 13):
        for s in range(1, p + 1):
            r = p - s % 2
            expected = anchored_coefficients(p, r, s)
            actual = coefficients((p, 0), (r, s))
            assert actual == expected, (p, r, s, actual, expected)
            count_anchors += 1
            count_coefficients += len(actual)
    for p in range(3, 17):
        expected = tuple(transfer_coefficients(p))
        actual = coefficients((p, 1), (p-1, 2))
        assert actual == expected, (p, actual, expected)
        assert min(actual) > 0
        count_transfers += 1
        count_coefficients += len(actual)
    print(f"Verified {count_anchors} anchor comparisons and {count_transfers} transfers")
    print(f"All {count_coefficients} exact overlap coefficients agree and are positive")
    print(f"Elapsed {monotonic()-start:.2f} seconds")


if __name__ == "__main__":
    main()
