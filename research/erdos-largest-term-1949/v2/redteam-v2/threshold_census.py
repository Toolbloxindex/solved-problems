#!/usr/bin/env python3
"""Replay the three strict cutoffs with direct exact thresholds for every candidate."""

import csv
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys


def log_interval():
    scale = 10**6400
    power = 3
    k = 0
    total = 0
    while power < scale:
        total += (2 * scale) // ((2 * k + 1) * power)
        power *= 9
        k += 1
    # log 2 = 2 atanh(1/3). Each retained term loses < 1 unit.
    # The omitted terms sum to less than 2/(power * (1 - 1/9)).
    return Fraction(total, scale), Fraction(total + k + 3, scale)


def convergents(lo, hi):
    u, v = lo.numerator, lo.denominator
    x, y = hi.numerator, hi.denominator
    p_old, p = 1, 0
    q_old, q = 0, 1
    j = -1
    while v and y:
        a, rem_lo = divmod(u, v)
        b, rem_hi = divmod(x, y)
        if a != b:
            break
        if j >= 0:
            yield j, p, q, a
            p_old, p = p, a * p + p_old
            q_old, q = q, a * q + q_old
        else:
            assert a == 0
        j += 1
        u, v, x, y = v, rem_lo, y, rem_hi


def threshold_signs(m, n, lo, hi):
    if m < 10**5:
        first = pow(m - 1, n) - 2 * pow(m - 2, n)
        if first <= 0:
            return False, False
        return True, sum(pow(k, n) for k in range(1, m)) > pow(m, n)
    s = 2 * m - 3
    z = s * s
    partial = 1 + Fraction(1, 3 * z) + Fraction(1, 5 * z**2)
    tail = Fraction(1, 7 * z**2 * (z - 1))
    if 2 * n * (partial + tail) <= lo * s:
        return False, False
    assert 2 * n * partial > hi * s, ("first sign", m, n)

    # Divide by L only after enclosing it. Compare delta against the
    # strict upper/lower bounds of Mehdi-Nezhad–Rahimi, Theorem 5.5.
    middle = Fraction(s, 2)
    delta_low = m * (middle - n / lo)
    delta_high = m * (middle - n / hi)
    gamma_low = Fraction(25, 12) - 3 * hi - Fraction(87, m)
    gamma_high = Fraction(25, 12) - 3 * lo + Fraction(116, m)
    if delta_high <= gamma_low:
        return True, False
    assert delta_low >= gamma_high, ("power-sum sign", m, n)
    return True, True


def main():
    lo, hi = log_interval()
    cutoffs = (10**399, 10**1000, 10**3000)
    caps = tuple(2 * cutoff - 5 for cutoff in cutoffs)
    stops = [None] * len(caps)
    counts = [0] * len(caps)
    first_signs = [0] * len(caps)
    pairs = []
    for j, p, q, next_digit in convergents(lo, hi):
        for i, cap in enumerate(caps):
            if stops[i] is None and q > cap:
                stops[i] = j
        if q > caps[-1]:
            break
        if j % 2 or p == 0 or p % 2 or q % 2 == 0:
            continue
        t = 1
        while t * q <= caps[-1] and 4 * t * t < next_digit + 2:
            m, n = (t * q + 3) // 2, t * p // 2
            first, success = threshold_signs(m, n, lo, hi)
            for i, cutoff in enumerate(cutoffs):
                if m < cutoff:
                    counts[i] += 1
                    first_signs[i] += first
            if success:
                pairs.append((m, n, j, t))
            t += 2
    else:
        raise RuntimeError("ran out of certified quotients before cutoff")
    pairs.sort()
    totals = [sum(m < cutoff for m, _, _, _ in pairs) for cutoff in cutoffs]
    assert totals == [50, 130, 398]
    assert len({m for m, _, _, _ in pairs}) == len(pairs)
    assert [t for _, _, j, t in pairs if j == 108] == [1, 3]
    assert threshold_signs(3, 1, lo, hi) == (False, False)
    print(f"Stops {stops}; candidates {counts}; first-sign positives {first_signs}; pairs {totals}.")
    print(f"Occupied indices {len(Counter(j for _, _, j, _ in pairs))}; nonprimitive pairs {sum(t > 1 for _, _, _, t in pairs)}.")
    target = Path(sys.argv[1])
    with target.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("m", "n", "j", "t"))
        writer.writerows(pairs)


if __name__ == "__main__":
    main()
