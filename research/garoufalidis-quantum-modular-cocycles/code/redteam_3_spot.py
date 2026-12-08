"""Independent Stage 3 tests using adjugate classes and real-parameter Faddeev integrals."""

import cmath
from itertools import product
import math


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def word_matrix(word):
    matrix = (1, 0, 0, 1)
    for digit in word:
        matrix = multiply(matrix, (digit, -1, 1, 0))
    return matrix


def class_key(matrix, m, k):
    a, b, c, d = matrix
    order = a + d - 2
    return ((d - 1) * m - c * k) % order, ((a - 1) * k - b * m) % order


def quotient_representatives(matrix):
    a, _, _, d = matrix
    order = a + d - 2
    representatives = {}
    for m, k in product(range(order), repeat=2):
        representatives.setdefault(class_key(matrix, m, k), (m, k))
        if len(representatives) == order:
            return list(representatives.values())
    raise AssertionError(matrix)


def check_strip(matrix):
    a, _, c, d = matrix
    order = a + d - 2
    enumerated = {class_key(matrix, m, k) for m, k in quotient_representatives(matrix)}
    strip = []
    for m in range(c):
        k_right = (d - 1) * m // c
        for k in range(k_right - order // c - 1, k_right + 1):
            if 0 <= (d - 1) * m - c * k < order:
                strip.append(class_key(matrix, m, k))
    assert len(strip) == order and set(strip) == enumerated, matrix
    return order


def exponential(turns):
    return cmath.exp(2j * math.pi * turns)


def phi_s(z, tau, step):
    """Shift to the middle of the integral strip with the denominator recurrence."""
    shift = round((tau - 1) / 2 - z)
    centered = z + shift
    factor = 1 + 0j
    for k in range(1, shift + 1):
        factor *= 1 - exponential((z + k) / tau)
    for k in range(0, -shift):
        factor /= 1 - exponential((z - k) / tau)

    b = math.sqrt(tau)
    imaginary_argument = (centered + (1 - tau) / 2) / b
    cutoff = 24
    count = round(cutoff / step)
    integral = 0j
    for k in range(-count, count + 1):
        w = k * step + 0.35j
        numerator = cmath.exp(2 * imaginary_argument * w)
        denominator = 4 * cmath.sinh(b * w) * cmath.sinh(w / b) * w
        integral += numerator / denominator
    return factor * cmath.exp(integral * step)


def arithmetic_trace(word, step):
    a, b, c, d = matrix = word_matrix(word)
    order = a + d - 2
    unit = (order + 2 + math.sqrt(order * (order + 4))) / 2
    tau = (unit - d) / c
    full_eta_multiplier = exponential(sum(word) / 24 - len(word) / 8)
    total = complex(unit)
    for m, k in quotient_representatives(matrix)[1:]:
        z = (m * tau + k) / (1 / unit - 1)
        local_tau = tau
        factor = full_eta_multiplier
        for index, digit in enumerate(reversed(word)):
            local_z = z + m * local_tau if index == 0 else z
            factor *= phi_s(local_z, local_tau, step)
            z /= local_tau
            local_tau = digit - 1 / local_tau
        # Part I (3) and Part II (61), written with the determinant of two rows.
        gaussian_numerator = (a - d) * m * k + c * k * k - b * m * m
        gaussian = (-1) ** (m + k + m * k) * exponential(gaussian_numerator / (2 * order))
        total += gaussian * factor * factor
    return total / math.sqrt(order)


def main():
    cases = 0
    classes = 0
    for a, c, d in product(range(-6, 12), range(1, 11), range(-6, 12)):
        if 2 < a + d <= 23 and (a * d - 1) % c == 0:
            classes += check_strip((a, (a * d - 1) // c, c, d))
            cases += 1
    print(f"exact strip matrices={cases} classes={classes}")

    for word in [(3,), (4,), (5,), (6,), (7,), (2, 3), (2, 4), (3, 3), (8,)]:
        coarse_first = arithmetic_trace(word, 0.05)
        coarse_second = arithmetic_trace(word * 2, 0.05)
        first = arithmetic_trace(word, 0.025)
        second = arithmetic_trace(word * 2, 0.025)
        discrepancy = abs(second - first * first + 2)
        change = max(abs(first - coarse_first), abs(second - coarse_second))
        assert discrepancy < 1e-8 and change < 1e-8, (word, first, second, change, discrepancy)
        print(f"{word} |p2-p1^2+2|={discrepancy:.3g}  mesh change={change:.3g}  p1={first:.9g}")


if __name__ == "__main__":
    main()
