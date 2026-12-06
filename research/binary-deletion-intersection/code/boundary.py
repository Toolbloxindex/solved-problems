#!/usr/bin/env python3
"""Certify the uniform witness formula from 1,024 binary boundary pairs."""

from collections import Counter
from itertools import product
from math import comb
from runpy import run_path
from pathlib import Path

definitions = run_path(str(Path(__file__).with_name("verify.py")))
alternating = definitions["alternating"]
greedy_profile = definitions["greedy_profile"]
enumerate_reads = definitions["enumerate_reads"]
published_formula = definitions["published_formula"]
witness = definitions["witness"]

SHIFTS = ((6, 6, 3), (4, 8, 3), (6, 9, 3), (4, 11, 3), (2, 13, 5), (1, 13, 6))


def equal_edges(word):
    return sum(a == b for a, b in zip(word, word[1:]))


def consumed(word, center):
    cursor = 0
    for bit in word:
        cursor = center.index(bit, cursor) + 1
    return cursor


def tally():
    prefixes = ["".join(w) for w in product("01", repeat=5)]
    # At most ten bits of alternating continuation are needed for five matches.
    y = "10011" + alternating(10)
    reversed_x_normalized = "0110" + alternating(10)
    result = Counter()
    for p in prefixes:
        for q_reversed in prefixes:
            ep, eq = equal_edges(p), equal_edges(q_reversed)
            dy = consumed(p, y) - 5 - ep
            dx = consumed(q_reversed, reversed_x_normalized) - 5 - eq
            threshold = ep + eq + max(dx, dy)
            parity = int(p[-1] != q_reversed[-1])
            result[threshold, parity] += 1
    return result


def boundary_counts(s, thresholds):
    return sum(count for (threshold, parity), count in thresholds.items()
               if threshold <= s and parity == s % 2)


def published_boundary(s):
    return sum(
        weight * sum(comb(9 - shift_n + shift_t, j)
                     for j in range(min(s - shift_t, 9 - shift_n + shift_t) + 1))
        for weight, shift_n, shift_t in SHIFTS
    )


def main():
    thresholds = tally()
    assert sum(thresholds.values()) == 1024
    assert sum(v for (_, p), v in thresholds.items() if p == 0) == 512
    assert max(a for a, _ in thresholds) == 9
    print("s\tthreshold_even\tthreshold_odd\twitness\tpublished\tdifference")
    for s in range(-1, 12):
        b, m = boundary_counts(s, thresholds), published_boundary(s)
        assert b - m == {5: 2, 6: 3, 7: 2}.get(s, 0)
        print(s, thresholds[s, 0], thresholds[s, 1], b, m, b - m, sep="\t")
    for s in range(12):
        assert len(enumerate_reads(*witness(9 + s), 9)) == boundary_counts(s, thresholds)
    print("independent direct membership check: every length-nine read at n=9..20")
    # Both parity classes and the published boundary sum are 512 above this table.
    assert sum(weight * 2 ** (9 - a + r) for weight, a, r in SHIFTS) == 512
    for n in range(13, 51):
        x, y = witness(n)
        profile = greedy_profile(x, y, n - 8)
        for t in range(n - 8):
            k = n - t
            by_convolution = sum(comb(k - 9, j) * boundary_counts(t - j, thresholds)
                                 for j in range(k - 8))
            assert by_convolution == profile[t], (n, t, by_convolution, profile[t])
            if t >= 4:
                assert by_convolution - published_formula(n, t) == sum(
                    weight * comb(k - 9, t - shift)
                    for shift, weight in ((5, 2), (6, 3), (7, 2)) if 0 <= t - shift <= k - 9
                )
    for n, expected in ((13, 155), (14, 221), (15, 250)):
        t = n - 8
        actual = greedy_profile(*witness(n), t)[t]
        assert actual == expected
        print(f"cutoff n={n} t={t} witness={actual} published={published_formula(n, t)}")
    print("checked all n=13..50, t=0..n-9 against paired greedy automata")


if __name__ == "__main__":
    main()
