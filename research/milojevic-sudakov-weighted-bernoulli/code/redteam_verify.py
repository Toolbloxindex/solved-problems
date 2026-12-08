"""Independent exact diagnostics for the weighted Bernoulli and sampling bounds."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb


def check_four_colors():
    profiles = assignments = 0
    for size in range(1, 6):
        for weights in combinations_with_replacement(range(1, 6), size):
            total = sum(weights)
            wins = 0
            for colors in product(range(4), repeat=size):
                loads = [0] * 4
                for color, weight in zip(colors, weights):
                    loads[color] += weight
                wins += sum(4 * load > total for load in loads)
                assignments += 1
            assert wins >= 4**size, weights
            assert (wins == 4**size) == (4 * weights[-1] >= 3 * total), weights
            profiles += 1
    return profiles, assignments


def check_tilt_comparison():
    eligible = active = min_at_cutoff = on_norm_boundary = 0
    biases = [Fraction(1, 4), Fraction(26, 101), Fraction(11, 40), Fraction(1, 3)]
    for p in biases:
        a, b = p.as_integer_ratio()
        cutoff = (1 - 2 * p)**3 / (1 - p)
        # Repeat residual coefficients 1/denominator and 2/denominator.
        for denominator, ones, twos in product(
            (18, 30, 36, 44, 60), range(0, 101, 2), range(0, 9, 2)
        ):
            total = ones + 2 * twos
            squared_norm = Fraction(ones + 4 * twos, denominator**2)
            if squared_norm > cutoff:
                continue
            power = ones + twos
            masses = [a**k * (b - a)**(power - k) for k in range(power + 1)]
            left = right = 0
            for i, j in product(range(ones + 1), range(twos + 1)):
                value = b * (i + 2 * j) - a * total
                if value <= -(b - a) * denominator:
                    left += comb(ones, i) * comb(twos, j) * masses[i + j]
                if value > a * denominator:
                    right += comb(ones, i) * comb(twos, j) * masses[i + j]
            assert (b - a) * right >= a * left, (p, denominator, ones, twos)
            if left and squared_norm < cutoff:
                assert (b - a) * right > a * left, (p, denominator, ones, twos)
            eligible += 1
            active += left > 0
            min_at_cutoff += a * total == (b - a) * denominator
            on_norm_boundary += bool(left and squared_norm == cutoff)
    assert active and min_at_cutoff and on_norm_boundary
    return eligible, active, min_at_cutoff, on_norm_boundary


def check_sampling_transfer():
    laws = 0
    for n in range(4, 17):
        for k in range(1, n):
            for m in range(1, min(n, 6) + 1):
                choose = comb(n, k)
                distance = Fraction()
                for hits in range(m + 1):
                    if 0 <= k - hits <= n - m:
                        without = Fraction(comb(n - m, k - hits), choose)
                    else:
                        without = Fraction()
                    with_replacement = Fraction(k**hits * (n - k)**(m - hits), n**m)
                    distance += comb(m, hits) * abs(without - with_replacement)
                assert distance / 2 <= Fraction(comb(m, 2), n), (n, k, m)
                laws += 1
    return laws


if __name__ == "__main__":
    print("four-color (profiles, assignments):", check_four_colors())
    print("tilt (eligible, positive left tail, left endpoint, active norm boundary):",
          check_tilt_comparison())
    print("sampling law comparisons:", check_sampling_transfer())
