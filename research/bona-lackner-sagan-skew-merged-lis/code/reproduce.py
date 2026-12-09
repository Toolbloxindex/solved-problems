"""Exact replay of the skew-merged LIS probe, using Python's standard library."""

import argparse
import bisect
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from time import perf_counter


def lis(values):
    tails = []
    for value in values:
        index = bisect.bisect_left(tails, value)
        if index == len(tails):
            tails.append(value)
        else:
            tails[index] = value
    return len(tails)


def is_shuffle(values):
    for mask in range(1 << len(values)):
        inc = 0
        dec = len(values) + 1
        for index, value in enumerate(values):
            if mask & (1 << index):
                if value <= inc:
                    break
                inc = value
            else:
                if value >= dec:
                    break
                dec = value
        else:
            return True
    return False


def avoids(values, fours):
    for i, j, k, m in fours:
        a, b, c, d = values[i], values[j], values[k], values[m]
        if b < a < d < c or c < d < a < b:
            return False
    return True


def covering_marks(values):
    n = len(values)
    longest_inc = []
    longest_dec = []
    for size in range(1, n + 1):
        inc, dec = [], []
        for indices in combinations(range(n), size):
            pairs = list(zip(indices, indices[1:]))
            if all(values[i] < values[j] for i, j in pairs):
                inc.append(set(indices))
            if all(values[i] > values[j] for i, j in pairs):
                dec.append(set(indices))
        if inc:
            longest_inc = inc
        if dec:
            longest_dec = dec
    marks = [
        next(iter(inc & dec))
        for inc in longest_inc for dec in longest_dec
        if len(inc | dec) == n and inc & dec
    ]
    assert len(set(marks)) == len(marks)
    if marks:
        indices = sorted(marks)
        coordinates = sorted(values[index] for index in marks)
        assert indices[-1] - indices[0] + 1 == len(marks)
        assert coordinates[-1] - coordinates[0] + 1 == len(marks)
        assert min(len(longest_inc), len(longest_dec)) == 1
    return len(marks)


def direct_rows():
    avoiders = [()]
    for n in range(1, 11):
        fours = list(combinations(range(n), 4))
        if n <= 6:
            for values in permutations(range(1, n + 1)):
                assert avoids(values, fours) == is_shuffle(values)
        # Every avoider has a unique parent by deletion of its maximum.
        new_avoiders = []
        counts = [0] * (n + 1)
        mark_counts = [0] * n
        for parent in avoiders:
            for index in range(n):
                values = parent[:index] + (n,) + parent[index:]
                if avoids(values, fours):
                    new_avoiders.append(values)
                    length = lis(values)
                    counts[length] += 1
                    if n <= 6:
                        mark_counts[length - 1] += covering_marks(values)
        avoiders = new_avoiders
        yield counts, mark_counts


def binomial_row(n):
    return [0] + [
        comb(n, k)**2 - comb(n - 1, k)**2 - 2 * sum(
            comb(n - 2 - i - j, k - 1 - i) * comb(i + j, i)**2
            for i in range(k) for j in range(n - k)
        )
        for k in range(1, n + 1)
    ]


def next_pascal_row(previous):
    n = len(previous)
    values = [1] * (n + 1)
    for k in range(1, n):
        values[k] = previous[k - 1] + previous[k]
    return values


def at(row, index):
    return row[index] if 0 <= index < len(row) else 0


def recurrence_rows(limit):
    previous_pascal = [1, 1]
    old_h, h, row = [1], [1, 1], [0, 1]
    yield row
    for n in range(2, limit + 1):
        previous_pascal = next_pascal_row(previous_pascal)
        new_h = [value * value for value in previous_pascal]
        row = [
            at(row, k) + at(row, k - 1) + new_h[k] - 2 * at(h, k)
            - at(h, k - 1) + at(old_h, k) - at(old_h, k - 1)
            for k in range(n + 1)
        ]
        old_h, h = h, new_h
        yield row


def marked_rows(limit):
    # Alternative positive update for marked white permutations, followed by
    # the colored minus marked counts identity. indexed by LIS minus one.
    older_marked, marked = [], [1]
    for n in range(1, limit + 1):
        yield [0] + [
            comb(n, k)**2 - comb(n - 1, k)**2 - 2 * at(older_marked, k - 1)
            for k in range(1, n + 1)
        ]
        older_marked, marked = marked, [
            comb(n, i)**2 + at(marked, i) + at(marked, i - 1)
            for i in range(n + 1)
        ]


def normalized_row(n):
    row = [0]
    for a in range(1, n + 1):
        b = n - a
        choose = comb(n, a)
        weighted_terms = (
            Fraction(comb(a, t) * comb(b, t) * t, 2 * t - 1)
            for t in range(1, min(a, b) + 1)
        )
        correction = sum(weighted_terms, Fraction(0)) / choose
        assert 0 <= correction <= (Fraction(5, 6) if a >= 2 and b >= 5 else 1)
        coefficient = Fraction(choose**2, n) * (a - correction)
        assert coefficient.denominator == 1
        row.append(coefficient.numerator)
    return row


def negative_remainder(dividend, divisor):
    remainder = list(dividend)
    while remainder and len(remainder) >= len(divisor):
        offset = len(remainder) - len(divisor)
        factor = remainder[-1] / divisor[-1]
        for index, coefficient in enumerate(divisor):
            remainder[offset + index] -= factor * coefficient
        while remainder and remainder[-1] == 0:
            remainder.pop()
    return [-coefficient for coefficient in remainder]


def variations(signs):
    return sum(a != b for a, b in zip(signs, signs[1:]))


def sturm_certificate(row):
    chain = [list(map(Fraction, row)), [Fraction(k * value) for k, value in enumerate(row) if k]]
    while remainder := negative_remainder(*chain[-2:]):
        # Positive rescaling preserves signed remainders for Sturm counting.
        scale = abs(remainder[-1])
        chain.append([value / scale for value in remainder])
    ends = []
    for negative in (True, False):
        signs = [1 if poly[-1] > 0 else -1 for poly in chain]
        if negative:
            signs = [sign * (-1)**(len(poly) - 1) for sign, poly in zip(signs, chain)]
        ends.append(variations(signs))
    return {
        "minus_infinity": ends[0], "plus_infinity": ends[1],
        "real_roots": ends[0] - ends[1], "gcd_degree": len(chain[-1]) - 1,
    }


def exact_check(limit):
    inequalities = 0
    weakest = None
    weakest_nk = None
    for n, row in enumerate(recurrence_rows(limit), 1):
        assert row[0] == 0 and row[1] == row[-1] == 1
        for k in range(2, n):
            square = row[k] ** 2
            neighbor_product = row[k - 1] * row[k + 1]
            assert square > neighbor_product > 0, (n, k, square, neighbor_product)
            inequalities += 1
            if weakest is None or square * weakest[1] < neighbor_product * weakest[0]:
                weakest = square, neighbor_product
                weakest_nk = n, k
    return inequalities, weakest_nk, weakest


def reproduce(output):
    started = perf_counter()
    rows = list(recurrence_rows(200))
    assert rows == list(marked_rows(200))
    direct, direct_marks = map(list, zip(*direct_rows()))
    assert rows[:10] == direct
    previous_marks = []
    for n, marks in enumerate(direct_marks[:6], 1):
        assert marks == [
            comb(n - 1, k)**2 + at(previous_marks, k - 1) + at(previous_marks, k)
            for k in range(n)
        ]
        previous_marks = marks
    direct_time = perf_counter() - started
    for n, row in enumerate(rows[:50], 1):
        total = comb(2 * n, n) - sum(
            2**(n - m - 1) * comb(2 * m, m) for m in range(n)
        )
        assert sum(row) == total
        assert row == binomial_row(n) == normalized_row(n)
    totals = [sum(row) for row in rows[:10]]
    assert totals == [1, 2, 6, 22, 86, 340, 1340, 5254, 20518, 79932]
    sturm_start = perf_counter()
    sturm = {n: sturm_certificate(rows[n - 1]) for n in range(1, 30)}
    assert all(certificate["gcd_degree"] == 0 for certificate in sturm.values())
    assert [item["real_roots"] for item in sturm.values()] == list(range(1, 29)) + [27]
    sturm_time = perf_counter() - sturm_start
    inequalities, coordinates, pair = exact_check(200)
    assert coordinates == (200, 100)
    with localcontext() as context:
        context.prec = 25
        minimum_ratio = str(Decimal(pair[0]) / Decimal(pair[1]))
    record = {
        "totals_n1_to_n10": totals,
        "direct_rows_n1_to_n10": direct,
        "direct_marked_crossing_rows_n1_to_n6": direct_marks[:6],
        "atkinson_totals_n1_to_n50": [sum(row) for row in rows[:50]],
        "sturm_n1_to_n29": sturm,
        "strict_inequalities_n1_to_n200": inequalities,
        "minimum_ratio_coordinates": coordinates,
        "minimum_ratio_fraction": pair,
        "minimum_ratio_decimal": minimum_ratio,
    }
    output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(f"Direct enumeration plus recurrence cross-check: {direct_time:.3f}s")
    print(f"Rational Sturm checks: {sturm_time:.3f}s")
    print(f"Total through n=200: {perf_counter() - started:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("data/reproduction.json"))
    parser.add_argument("--benchmark", nargs="+", type=int)
    args = parser.parse_args()
    if args.benchmark:
        for limit in args.benchmark:
            started = perf_counter()
            count, coordinates, _ = exact_check(limit)
            print(f"n={limit}: {count} inequalities in {perf_counter() - started:.3f}s, minimum at {coordinates}", flush=True)
    else:
        reproduce(args.output)


if __name__ == "__main__":
    main()
