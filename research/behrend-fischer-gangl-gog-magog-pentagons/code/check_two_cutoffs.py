"""Replay the two-corner counts and the boundary deletion multiplicities."""

from collections import Counter
from functools import cache
from itertools import combinations
from fractions import Fraction
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
gangl = run_path(str(HERE / "check_formulas.py"))["gangl"]
gog = run_path(str(HERE / "row_dp.py"))["gog"]


@cache
def signed_rows(first, last):
    """Bitmasks of plus and minus positions in a row of sum one."""
    rows = []
    for length in range(1, last - first + 2, 2):
        for support in combinations(range(first - 1, last), length):
            positive = sum(1 << position for position in support[::2])
            negative = sum(1 << position for position in support[1::2])
            rows.append((positive, negative))
    return rows


def arrays(intervals, final_mask=None):
    """Enumerate rows, enforcing alternation by column prefix sums."""
    def extend(prefix, occupied):
        if len(prefix) == len(intervals):
            if final_mask is None or occupied == final_mask:
                yield prefix
            return
        for plus, minus in signed_rows(*intervals[len(prefix)]):
            if plus & occupied or minus & occupied != minus:
                continue
            yield from extend(prefix + (plus,), (occupied ^ minus) | plus)

    return extend((), 0)


def matrices(order, width):
    intervals = [(1, min(order, i + width)) for i in range(1, order + 1)]
    return arrays(intervals, (1 << order) - 1)


def triangles(order, width):
    right = order + width
    intervals = [(i, min(2 * order - i, right)) for i in range(1, order + 1)]
    return arrays(intervals)


def matrix_events(order, width):
    counts = Counter()
    for rows in matrices(order, width):
        if rows[0] == 1:
            counts["corner"] += 1
        elif rows[0] == 2:
            counts["top"] += 1
        elif rows[1] & 1:
            counts["left_only"] += 1
        else:
            counts["pentagon"] += 1
    return counts


def triangle_events(order, width):
    counts = Counter()
    for rows in triangles(order, width):
        if rows[0] == 1:
            counts["corner"] += 1
        elif rows[0] == 2:
            counts["top"] += 1
        elif rows[1] & 2:
            counts["second"] += 1
        else:
            counts["pentagon"] += 1
    return counts


def check_moments(order, width):
    matrix = matrix_events(order, width)
    triangle = triangle_events(order, width)
    matrix_top = matrix_left = smaller_matrices = 0
    for rows in matrices(order - 1, width):
        left = next(i for i, row in enumerate(rows, 1) if row & 1)
        top = rows[0].bit_length()
        matrix_top += left
        matrix_left += top - 1 - int(top == width + 1)
        smaller_matrices += 1

    triangle_top = triangle_second = smaller_triangles = 0
    for rows in triangles(order - 1, width):
        smaller_triangles += 1
        top = rows[0].bit_length()
        if top > 1:
            triangle_top += 1
            triangle_second += top - 1

    assert (matrix["corner"], matrix["top"], matrix["left_only"]) == (
        smaller_matrices, matrix_top, matrix_left
    )
    assert (triangle["corner"], triangle["top"], triangle["second"]) == (
        smaller_triangles, triangle_top, triangle_second
    )
    assert sum(matrix.values()) == sum(triangle.values())
    assert matrix["pentagon"] == triangle["pentagon"]
    print(order, width, smaller_matrices, matrix_top + matrix_left,
          triangle_top + triangle_second, matrix["pentagon"], sep="\t")


def asm_total(order):
    numerator = prod(factorial(3 * i + 1) for i in range(order))
    denominator = prod(factorial(order + i) for i in range(order))
    result, remainder = divmod(numerator, denominator)
    assert remainder == 0
    return result


def check_second_moments(n):
    """Check the second deletion and published moment evaluations directly."""
    N, m = n - 1, n - 2
    F, J = asm_total(m), asm_total(m - 1)
    U = V = W = 0
    count = 0
    for rows in matrices(m, m - 1):
        p = rows[0].bit_length()
        s = next(i for i, row in enumerate(rows, 1) if row & 1)
        h = next(i for i, row in enumerate(rows, 1) if row & (1 << (m - 1)))
        U += p ** 2
        V += p * s
        W += s * h
        count += 1
    assert count == F

    Q = sum(rows[0].bit_length() ** 2 for rows in triangles(m, m - 1))
    assert Q == 2 * U + 2 * V + (5 - 2 * N) * F - 4 * m * J
    H = Fraction(asm_total(N) * comb(N + 1, N - 1) * comb(2 * N - 4, N - 1),
                 comb(3 * N - 2, N - 1))
    assert W + Fraction(U, 2) + H == (Fraction(N ** 2, 2) + Fraction(N, 4) - 1) * F

    S = N * (asm_total(N) - 2 * F)
    matrix_sum = S + (Fraction(11 * N, 4) - Fraction(3 * N ** 2, 2)) * F
    matrix_sum += -W + V + Fraction(U, 2) - H
    triangle_sum = S + (-2 * N ** 2 + Fraction(5 * N, 2) + 1) * F + U + V
    target = matrix_events(n, n - 4)
    assert matrix_sum == triangle_sum == target["top"] + target["left_only"]
    print(n, F, Q, W, H, matrix_sum, sep="\t")


def check_balanced(order):
    expected = (asm_total(order) - 2 * order * asm_total(order - 1)
                + (2 * order - 1) * asm_total(order - 2))
    width = order - 3
    check_pentagons(order, width, expected)


def check_pentagons(order, width, expected=None):
    gogs = sum(gog(order, width, 3)[0].values())
    magogs = gangl(order, 2, order + width - 2, 1)
    assert gogs == magogs, (order, width, gogs, magogs)
    if expected is not None:
        assert gogs == expected, (order, width, gogs, expected)
    print(order, width, gogs, sep="\t")


if __name__ == "__main__":
    print("order\twidth\tcorner_fails\tASM_second_fails\tAST_second_fails\tpentagons")
    for n in range(5, 8):
        for k in range(2, n - 2):
            check_moments(n, k)

    print("order\twidth\tbalanced_pentagons")
    for n in range(5, 11):
        check_balanced(n)

    print("order\twidth\tunequal_pentagons")
    for n in range(6, 11):
        check_pentagons(n, n - 4)

    print("order\tasm_total_smaller\tast_top_square_sum\tasm_left_right_product_sum"
          "\tasm_top_three\tsecond_diagonal_loss")
    for n in range(6, 9):
        check_second_moments(n)
