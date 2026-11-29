from itertools import groupby
from math import isqrt
import sys


def divisors(n):
    lower = [k for k in range(1, isqrt(n) + 1) if n % k == 0]
    return lower + [n // k for k in reversed(lower) if k * k != n]


def source_srs(n):
    """Literal translation of the OEIS recurrence, ceil formula, and runs."""
    row = (isqrt(8 * n + 1) - 1) // 2
    widths = [1]
    for k in range(2, row + 1):
        change = (1 if k % 2 else -1) if (n - k * (k + 1) // 2) % k == 0 else 0
        widths.append(widths[-1] + change)

    def ceiling(k):
        numerator = 2 * (n + 1) - k * (k + 1)
        return -((-numerator) // (2 * k))

    half = [width * (ceiling(k) - ceiling(k + 1))
            for k, width in enumerate(widths, 1)]
    areas = [sum(group) for positive, group in groupby(half + half[::-1], bool)
             if positive]
    areas[(len(areas) - 1) // 2] -= widths[-1]
    compressed = [value for value, _ in groupby(widths + widths[::-1])]
    groups = [list(group) for _, group in groupby(compressed, bool)]
    return areas, groups[(len(groups) - 1) // 2] == [1]


def gap_test(n, ds):
    return n % 2 == 1 and all(2 * a < b for a, b in zip(ds, ds[1:]))


def main(bound):
    assert source_srs(275**2)[0] == [37813, 7565, 3443, 1525, 715, 738, 275,
                                     738, 715, 1525, 3443, 7565, 37813]
    qualifying = []
    for m in range(1, bound + 1):
        ds = divisors(m)
        root_parts, _ = source_srs(m)
        square_parts, central_width_one = source_srs(m**2)
        center = (len(square_parts) - 1) // 2
        square_passes = central_width_one and square_parts[center] == m
        gap = gap_test(m, ds)
        assert (len(root_parts) == len(ds)) == gap == square_passes, m
        if square_passes:
            assert all(area > m for i, area in enumerate(square_parts) if i != center), m
            qualifying.append(m)
    assert qualifying[:15] == [1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 31]
    print(f"Checked every root through {bound}, including even roots.")
    print(f"{len(qualifying)} satisfy both membership tests, all with strict central minimum.")
    print(f"Last qualifying root in range: {qualifying[-1]}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1000)
