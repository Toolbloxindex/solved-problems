"""Independent exact stress tests for the three composition-polytope theorems."""

from fractions import Fraction
from itertools import accumulate
from math import factorial, prod
from random import Random


def count(parts, dilation):
    """Count lattice points by remaining slack in the current prefix."""
    counts = [1]
    for part in parts:
        counts = [0] * (part * dilation) + counts
        for _ in range(part):
            # A coordinate can consume any amount from zero to the old slack.
            counts = list(accumulate(reversed(counts)))[::-1]
    return sum(counts)


def interpolate(parts):
    """Divided differences on spaced nodes, in the ordinary power basis."""
    size = sum(parts)
    nodes = range(0, 2 * size + 2, 2)
    differences = [Fraction(count(parts, node)) for node in nodes]
    coefficients = [0] * (size + 1)
    basis = [1]
    for i, node in enumerate(nodes):
        for degree, coeff in enumerate(basis):
            coefficients[degree] += differences[0] * coeff
        basis = [b - node * a for a, b in zip(basis + [0], [0] + basis)]
        differences = [(right - left) / (2 * (i + 1))
                       for left, right in zip(differences, differences[1:])]
    assert evaluate(coefficients, 1) == count(parts, 1)
    return coefficients


def evaluate(coefficients, x):
    result = 0
    for coefficient in reversed(coefficients):
        result = result * x + coefficient
    return result


def divide_linear(coefficients, root):
    quotient = [0] * (len(coefficients) - 1)
    carry = coefficients[-1]
    for i in reversed(range(len(quotient))):
        quotient[i] = carry
        carry = coefficients[i] + root * carry
    assert carry == 0
    return quotient


def is_psd(matrix):
    """Exact Schur complements, with explicit zero-pivot handling."""
    for i, row in enumerate(matrix):
        pivot = row[i]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(row[i + 1:]):
                return False
            continue
        for j in range(i + 1, len(matrix)):
            for k in range(j, len(matrix)):
                matrix[j][k] -= row[j] * row[k] / pivot
    return True


def hermite_checks(coefficients):
    """Test real-rootedness and membership in the closed interval [-1, 0]."""
    degree = len(coefficients) - 1
    monic = [c / coefficients[-1] for c in reversed(coefficients)]
    sums = [Fraction(degree)]
    for k in range(1, 2 * degree):
        moment = -sum(monic[j] * sums[k - j]
                      for j in range(1, min(k - 1, degree) + 1))
        if k <= degree:
            moment -= k * monic[k]
        sums.append(moment)
    return (
        is_psd([[sums[i + j] for j in range(degree)] for i in range(degree)]),
        is_psd([[-sums[i + j + 1] for j in range(degree)] for i in range(degree)]),
        is_psd([[sums[i + j] + sums[i + j + 1] for j in range(degree)]
                for i in range(degree)]),
    )


def rising(value, length):
    return prod(value + j for j in range(length))


def check(parts):
    coefficients = interpolate(parts)
    assert coefficients[0] == 1 and coefficients[-1] > 0
    a = parts[0]
    quotient = divide_linear(coefficients, -1)
    assert evaluate(quotient, -1) == Fraction((-1) ** (sum(parts) - 1) * a, sum(parts))
    assert all(hermite_checks(quotient)), parts
    for j in range(1, a):
        quotient = divide_linear(quotient, -Fraction(j, a))
    # The binomial factor has leading coefficient a**a / a!.
    return [c * factorial(a) / a**a for c in quotient]


def check_grid(a, b):
    quotient = check((a, b))
    assert len(quotient) == b + 1 and evaluate(quotient, 0) == 1
    for ell in range(1, b + 1):
        s = Fraction(a * ell, b)
        expected = (-1) ** ell * rising(s, ell) * rising(a + 1 - s, b - ell) / rising(a + 1, b)
        assert expected * (-1) ** ell > 0
        assert evaluate(quotient, -Fraction(ell, b)) == expected, (a, b, ell)
    return b + 1


def compositions(size):
    if size == 0:
        yield ()
    for first in range(1, size + 1):
        for tail in compositions(size - first):
            yield (first, *tail)


def main():
    assert hermite_checks([Fraction(1), Fraction(0), Fraction(1)])[0] is False
    assert hermite_checks([Fraction(1, 4), Fraction(1), Fraction(1)]) == (True, True, True)
    assert hermite_checks([Fraction(-1), Fraction(1)])[1] is False
    assert hermite_checks([Fraction(2), Fraction(1)])[2] is False
    # The four points of the unit square and one extra point in Q_(1,1).
    assert count((1, 1), 1) == 5
    assert count((2, 1), 1) == 16
    small = 0
    for size in range(1, 9):
        for parts in compositions(size):
            check(parts)
            small += 1
    rng = Random(260304247)
    masks = {0, 1, 1 << 16, (1 << 17) - 1, 0xAAAA, 0x15555}
    masks.update(rng.sample(range(1 << 17), 32))
    for mask in sorted(masks):
        boundaries = (0, *(i for i in range(1, 18) if mask & (1 << (i - 1))), 18)
        check(tuple(right - left for left, right in zip(boundaries, boundaries[1:])))
    pairs = [(a, b) for a in range(1, 11) for b in range(1, 11)]
    pairs += [(1, 29), (29, 1), (12, 18), (18, 12), (15, 15)]
    grid = sum(check_grid(a, b) for a, b in pairs)
    print(f"Hermite checks: {small} exhaustive size 1–8 cases and {len(masks)} size-18 cases")
    print(f"Exact quotient grid: {grid} points across {len(pairs)} ordered pairs")


if __name__ == "__main__":
    main()
