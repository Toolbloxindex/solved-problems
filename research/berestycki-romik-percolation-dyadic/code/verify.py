"""Independent exact limit evaluation from the uncollapsed kernel (5.4)."""

import argparse
import csv
from fractions import Fraction
from math import comb, prod
from pathlib import Path
from time import perf_counter


def p_without_global_sign(w, c):
    if w < c:
        return Fraction(0)
    catalan = comb(2*c - 2, c - 1) // c
    return Fraction((-1)**c * (3*c - 1) * catalan * comb(w + c - 1, 2*c - 1),
                    comb(2*w + c - 1, 2*c - 1))


def interpolated_limit(a, b):
    """Leading coefficient of D(t)H(sqrt(t)), divided by that of D(t)."""
    factors = [h*h for h in range(1, a)] + [h*h for h in range(1, b)]
    nodes = [n*n for n in range(a, a + len(factors) + 1)]
    accumulated = Fraction(0)
    leading = Fraction(0)
    previous_a = p_without_global_sign(a - 1, a)
    previous_b = p_without_global_sign(a - 1, b)
    for i, t in enumerate(nodes):
        n = a + i
        current_a = p_without_global_sign(n, a)
        current_b = p_without_global_sign(n, b)
        accumulated += current_a * previous_b - previous_a * current_b
        previous_a, previous_b = current_a, current_b
        leading += (accumulated * prod(4*t - square for square in factors)
                    / prod(t - s for j, s in enumerate(nodes) if j != i))
    return leading / 4**len(factors)


def band_formula(a, b):
    """One-summand formulas in REPORT.md, section 5."""
    m = b - 1
    cat_product = (comb(2*a - 2, a - 1) // a) * (comb(2*m, m) // (m + 1))
    if a == 2*m:
        return Fraction((-1)**(3*m + 1) * cat_product
                        * (6*m - 1) * (3*m + 2) * (m - 1) * (63*m*m + m - 2),
                        3 * (3*m - 2) * (3*m - 1) * (3*m + 1))
    assert a == 2*m - 1
    return Fraction((-1)**(3*m) * cat_product
                    * (6*m - 4) * (3*m + 2) * (m - 2) * (63*m*m - 65*m + 12),
                    3 * (3*m - 4) * (3*m - 1) * (3*m - 2))



def check_small_residues():
    expected = {
        0: [(2, 0, 1), (2, 1, 2), (4, 1, 1), (4, 3, 1), (5, 4, 1), (7, 2, 1)],
        1: [(2, 0, 2), (2, 1, 1), (4, 3, 1), (5, 2, 1), (5, 4, 1), (7, 6, 1)],
    }
    for family, shifts in enumerate(((2, 1, -1), (4, 1, 2))):
        deficits = []
        for q in (2, 4, 5, 7, 8):
            for r in range(q):
                denominator = sum((3*r - shift) % q == 0 for shift in shifts)
                catalan = sum(q <= 2*(n % q) and n % q <= q - 2 for n in (r, 2*r - 1 - family))
                if denominator > catalan:
                    deficits.append((q, r, denominator - catalan))
        assert deficits == expected[family], (family, deficits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path, default=Path('data/kernel.csv'))
    parser.add_argument('--max-c1', type=int, default=60)
    args = parser.parse_args()
    check_small_residues()
    count = band_count = 0
    start = perf_counter()
    with args.kernel.open(newline='') as stream:
        for row in csv.DictReader(stream):
            a, b = int(row['c1']), int(row['c2'])
            if a > args.max_c1:
                continue
            expected = Fraction(int(row['numerator']), int(row['denominator']))
            assert interpolated_limit(a, b) == expected, (a, b)
            count += 1
            if 2*b - a in {2, 3}:
                assert band_formula(a, b) == expected * 2**(2*a + 2*b - 2), (a, b)
                band_count += 1
    assert count == comb(args.max_c1, 2)
    print(f'{count} independently interpolated limits, {band_count} band controls, '
          f'{perf_counter() - start:.3f} s')


if __name__ == '__main__':
    main()
