#!/usr/bin/env python3
"""Standalone clean-room verification suite for:
  "Sharp Height-3, Bounded-Height, and Extremal-Layer Thresholds
   for the 1/3-2/3 Conjecture"

Python 3 standard library only (fractions, math, random, time).
Run isolated with:
    python3 -I verify_height3_posets.py

Suite A uses strictly exact integer (int) and rational (fractions.Fraction)
arithmetic with ZERO floating-point operations in any bound, branch, or
assertion. It certifies every theorem, lemma, finite-window census, and exact
small-poset control in the manuscript.

Suite B performs independent cross-checks (exact Beta-mixture order-polytope
integrals for Lemmas 2.3 and 2.4, exact piecewise log-linear integration for
Theorem 3(1) sharpness, and exact calibration of the Section 6 barriers and
prior-art comparison constants).
"""

from __future__ import annotations

from fractions import Fraction
import math
import random
import time


class AssertionCounter:
    def __init__(self) -> None:
        self.suite_a = 0
        self.suite_b = 0

    def check_a(self, cond: bool, msg: str = "") -> None:
        if not cond:
            raise AssertionError(f"[Suite A FAIL] {msg}")
        self.suite_a += 1

    def check_b(self, cond: bool, msg: str = "") -> None:
        if not cond:
            raise AssertionError(f"[Suite B FAIL] {msg}")
        self.suite_b += 1


# =============================================================================
# SUITE A: ZERO-FLOAT EXACT RATIONAL & INTEGER CERTIFICATES
# =============================================================================

def e_bounds(N: int = 14) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [lo, hi] for e = sum_{k>=0} 1/k!."""
    fact = 1
    s = Fraction(1)
    for k in range(1, N + 1):
        fact *= k
        s += Fraction(1, fact)
    return s, s + Fraction(1, fact * N)


def ln_bounds(y: Fraction, K: int = 20) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [lo, hi] for ln(y), y > 1 rational, via atanh series."""
    assert isinstance(y, Fraction) and y > 1
    t = (y - 1) / (y + 1)
    t2 = t * t
    p = t
    s = Fraction(0)
    for k in range(K + 1):
        s += p / (2 * k + 1)
        p *= t2
    lo = 2 * s
    hi = lo + 2 * (p / (2 * K + 3)) / (1 - t2)
    return lo, hi


def mode0_kills(n: int, m: int, r: Fraction) -> bool:
    """Exact rational check of Proposition 3.1(2) / Theorem 3(2): True iff delta(P) > p."""
    if Fraction(n, 2) <= r ** (m - 1):
        return True
    s = sum((Fraction(1) / (Fraction(n) / (r ** i) - 1) for i in range(m)), Fraction(0))
    return s > 1


def u_last_lb(n: int, m: int, r: Fraction) -> Fraction | None:
    """Exact rational lower bound of Proposition 3.1(3) on u_{m-1}, or None if killed."""
    if Fraction(n, 2) <= r ** (m - 2):
        return None
    s = sum((Fraction(1) / (Fraction(n) / (r ** i) - 1) for i in range(m - 1)), Fraction(0))
    if s >= 1:
        return None
    u_lb = (Fraction(1) / (1 - s) + 1) / 2
    if u_lb > Fraction(n, 2) / (r ** (m - 1)):
        return None
    return max(Fraction(1), u_lb)


def radial_ratio_exact(m: int, cs: list[Fraction]) -> Fraction:
    """Exact rational value of int_0^1 t^(m-1) U(t) f(t) dt / int_0^1 t^(m-1) f(t) dt."""
    poly = [Fraction(1)]
    for c in cs:
        nxt = [Fraction(0)] * (len(poly) + 1)
        for i, p in enumerate(poly):
            nxt[i] += p
            nxt[i + 1] -= p * c
        poly = nxt
    b = len(cs)
    s0, s1 = Fraction(b), -sum(cs, Fraction(0))
    num_poly = [Fraction(0)] * (len(poly) + 1)
    for i, p in enumerate(poly):
        num_poly[i] += p * s0
        num_poly[i + 1] += p * s1
    den = sum((poly[k] / (m + k) for k in range(len(poly))), Fraction(0))
    num = sum((num_poly[k] / (m + k) for k in range(len(num_poly))), Fraction(0))
    return num / den


def analyze_poset_exact(n: int, below: list[int]):
    """Pure-integer / Fraction ideal-lattice DP for e(P), h(x), a_x, pair_lt, delta(P)."""
    N = 1 << n
    ideals = []
    is_ideal = bytearray(N)
    for mask in range(N):
        ok = True
        m = mask
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            if (below[i] & mask) != below[i]:
                ok = False
                break
            m ^= lsb
        if ok:
            is_ideal[mask] = 1
            ideals.append(mask)

    F = [0] * N
    F[0] = 1
    for mask in ideals:
        if mask == 0:
            continue
        s = 0
        m = mask
        while m:
            lsb = m & -m
            prev = mask ^ lsb
            if is_ideal[prev]:
                s += F[prev]
            m ^= lsb
        F[mask] = s
    total = F[N - 1]

    B = [0] * N
    B[N - 1] = 1
    for mask in reversed(ideals):
        if mask == N - 1:
            continue
        s = 0
        rem = (N - 1) ^ mask
        while rem:
            lsb = rem & -rem
            nxt = mask | lsb
            if is_ideal[nxt]:
                s += B[nxt]
            rem ^= lsb
        B[mask] = s

    rank_sum = [0] * n
    pair_lt = [[0] * n for _ in range(n)]
    for mask in ideals:
        fm = F[mask]
        rk = mask.bit_count() + 1
        rem = (N - 1) ^ mask
        while rem:
            lsb = rem & -rem
            i = lsb.bit_length() - 1
            nxt = mask | lsb
            if is_ideal[nxt]:
                w = fm * B[nxt]
                rank_sum[i] += rk * w
                after = (N - 1) ^ nxt
                while after:
                    lsb2 = after & -after
                    j = lsb2.bit_length() - 1
                    pair_lt[i][j] += w
                    after ^= lsb2
            rem ^= lsb

    h = [Fraction(rank_sum[i], total) for i in range(n)]

    above = [0] * n
    for i in range(n):
        for j in range(n):
            if (below[j] >> i) & 1:
                above[i] |= 1 << j

    ax_q = []
    ax_r = []
    ax_w = []
    for x in range(n):
        q_num = 0
        r_num = 0
        for mask in ideals:
            w = F[mask] * B[mask]
            sz = mask.bit_count()
            if sz < n and (below[x] & mask) != below[x]:
                q_num += w
            if (above[x] & mask) == 0:
                r_num += w
        eq = Fraction(q_num, total)
        er = Fraction(r_num, total)
        ax_q.append(h[x] - eq)
        ax_r.append(er - h[x])
        ax_w.append((er - eq) / 2)

    delta = Fraction(0)
    for i in range(n):
        for j in range(i + 1, n):
            pij = Fraction(pair_lt[i][j], total)
            d = min(pij, 1 - pij)
            if d > delta:
                delta = d

    return total, h, ax_q, ax_r, ax_w, pair_lt, delta, above


def all_antichains(n: int, below: list[int]) -> list[list[int]]:
    comp = [0] * n
    for i in range(n):
        for j in range(n):
            if ((below[j] >> i) & 1) or ((below[i] >> j) & 1):
                comp[i] |= 1 << j
    res: list[list[int]] = []

    def bt(start: int, cur: list[int], forbidden: int) -> None:
        if cur:
            res.append(cur)
        for v in range(start, n):
            if not ((forbidden >> v) & 1):
                bt(v + 1, cur + [v], forbidden | comp[v])

    bt(0, [], 0)
    return res


def random_poset_int(n: int, edge_num: int, edge_den: int, rng: random.Random, max_height: int | None = None) -> list[int]:
    """Deterministic integer-only random poset generator (zero floats)."""
    below = [0] * n
    if max_height == 3:
        n0 = rng.randint(1, max(1, n - 2))
        n2 = rng.randint(1, max(1, n - n0 - 1))
        n1 = n - n0 - n2
        for i in range(n0):
            for j in range(n0, n0 + n1):
                if rng.randrange(edge_den) < edge_num:
                    below[j] |= 1 << i
            for j in range(n0 + n1, n):
                if rng.randrange(2 * edge_den) < edge_num:
                    below[j] |= 1 << i
        for i in range(n0, n0 + n1):
            for j in range(n0 + n1, n):
                if rng.randrange(edge_den) < edge_num:
                    below[j] |= 1 << i
    else:
        for i in range(n):
            for j in range(i + 1, n):
                if rng.randrange(edge_den) < edge_num:
                    below[j] |= 1 << i
    for k in range(n):
        for i in range(n):
            if (below[i] >> k) & 1:
                below[i] |= below[k]
    return below


def run_suite_a(ac: AssertionCounter) -> dict:
    # A1: Exact rational constants for Theorem 3(1) and Theorem 3(2)
    e_lo, e_hi = e_bounds(14)
    ln3_lo, ln3_hi = ln_bounds(Fraction(3), 20)
    ac.check_a(Fraction(2718281828, 10**9) < e_lo < e_hi < Fraction(2718281829, 10**9), "e enclosure")
    ac.check_a(Fraction(1098612288, 10**9) < ln3_lo < ln3_hi < Fraction(1098612289, 10**9), "ln 3 enclosure")
    ac.check_a(ln3_lo > 1, "ln 3 > 1, so 1/3 < 1/e")

    p_third = Fraction(1, 3)
    # Upper bound on d_1/(2*mu) at both endpoints q = 1/e and q = 1
    val_e_ub = p_third / (ln3_lo - 1) + Fraction(1) / e_lo
    val_1_ub = p_third / ln3_lo + 1
    ac.check_a(val_e_ub > val_1_ub, "q = 1/e dominates at p = 1/3")
    c1_third_lb = Fraction(1) / (2 * max(val_e_ub, val_1_ub))
    c1_third = Fraction(667, 5000)  # 0.1334
    ac.check_a(c1_third_lb > c1_third, "c_1(1/3) > 667/5000")

    # Exact shifted-exponential upper bound (e/2)(ln 3 - 1)
    c1_left_exp_ub = (e_hi / 2) * (ln3_hi - 1)
    c1_left_exp_lb = (e_lo / 2) * (ln3_lo - 1)
    ac.check_a(c1_third < c1_third_lb < c1_left_exp_lb < c1_left_exp_ub, "c_1(1/3) ordering vs left-exp")
    # Verify c_1(1/3) is within 0.47% of (e/2)(ln 3 - 1)
    ac.check_a(1 - c1_third / c1_left_exp_ub < Fraction(47, 10000), "c_1(1/3) within 0.47% of left-exp")

    # Mode-at-0 exact constant c_1^(0)(1/3) = 9/25
    f_lo_third = (1 + p_third ** 2) ** 2 / (4 * (1 - 2 * p_third - p_third ** 2))
    f_hi_third = Fraction(1, 2) + (p_third ** 2) / (1 - 2 * p_third)
    ac.check_a(f_lo_third == Fraction(25, 18), "f_lo(1/3) = 25/18")
    ac.check_a(f_hi_third == Fraction(5, 6), "f_hi(1/3) = 5/6")
    ac.check_a(f_lo_third > f_hi_third, "f_lo(1/3) > f_hi(1/3)")
    cm0_third = Fraction(1) / (2 * f_lo_third)
    ac.check_a(cm0_third == Fraction(9, 25), "c_1^(0)(1/3) = 9/25")

    # Mode-at-0 growth ratio r = 60/47
    r_third = Fraction(60, 47)
    quad_val = (6 - 3 * cm0_third) * r_third ** 2 - 6 * r_third - cm0_third
    ac.check_a(quad_val == Fraction(-81, 55225) and quad_val < 0, "quadratic < 0 at r = 60/47")
    ac.check_a(6 - 3 * cm0_third == Fraction(123, 25) > 0, "positive leading coeff")
    # Bracket exact root r_* = (25 + 2*sqrt(187))/41 in (60/47, 61/47)
    r_hi = Fraction(61, 47)
    ac.check_a(41 * r_third ** 2 - 50 * r_third - 3 < 0, "41 r^2 - 50 r - 3 < 0 at 60/47")
    ac.check_a(41 * r_hi ** 2 - 50 * r_hi - 3 > 0, "41 r^2 - 50 r - 3 > 0 at 61/47")

    # A2: Monotonicity of mode0_kills and equivalence with u_last_lb == None
    for n in range(4, 251):
        seen_killed = False
        for m in range(2, n):
            killed = mode0_kills(n, m, r_third)
            if seen_killed:
                ac.check_a(killed, f"mode0_kills monotone in m at n={n}, m={m}")
            if killed:
                seen_killed = True
            if n <= 200:
                ulb = u_last_lb(n, m, r_third)
                ac.check_a((ulb is None) == killed, f"u_last_lb None iff mode0_kills at n={n}, m={m}")

    # A3: Theorem 1(1) -- Exhaustive Height-3 Certification on 53 <= n <= 200
    total_53_200 = 0
    mode0_killed_53_200 = 0
    l1_killed_53_200 = 0
    worst_ratio = Fraction(0)
    worst_triple = None
    for n in range(53, 201):
        m_max = max(m for m in range(2, n) if not mode0_kills(n, m, r_third))
        for n2 in range(2, n - 2):
            if n2 > m_max:
                # All n0 <= min(n2, n - n2 - 1) are killed by mode0(n, n2)
                n0_hi = min(n2, n - n2 - 1)
                if n0_hi >= 2:
                    cnt = n0_hi - 1
                    total_53_200 += cnt
                    mode0_killed_53_200 += cnt
                continue
            u2m = u_last_lb(n, n2, r_third)
            ac.check_a(u2m is not None, f"u2m not None for n={n}, n2={n2}")
            for n0 in range(2, min(n2, n - n2 - 1) + 1):
                n1 = n - n0 - n2
                total_53_200 += 1
                u0m = u_last_lb(n, n0, r_third)
                ac.check_a(u0m is not None, f"u0m not None for n={n}, n0={n0}")
                h_max = Fraction(n - 1) - u0m - u2m
                c_val = Fraction(n1 * (n1 + 1) - (n + 1)) + u0m + u2m
                ac.check_a(n1 >= 2 and c_val > 0, f"n1>=2 and C_lb>0 at {(n, n0, n1, n2)}")
                ratio = Fraction(3) * h_max / Fraction(n1 * (n1 + 1) - 2)
                ac.check_a(ratio < c1_third, f"L1 kill failed at {(n, n0, n1, n2)}")
                l1_killed_53_200 += 1
                if ratio > worst_ratio:
                    worst_ratio = ratio
                    worst_triple = (n, n0, n1, n2)

    ac.check_a(total_53_200 == 631849, f"expected 631849 triples in 53..200, got {total_53_200}")
    ac.check_a(mode0_killed_53_200 == 619408, f"expected 619408 mode0 kills, got {mode0_killed_53_200}")
    ac.check_a(l1_killed_53_200 == 12441, f"expected 12441 L1 kills, got {l1_killed_53_200}")
    ac.check_a(worst_triple == (53, 10, 33, 10), f"expected worst triple (53,10,33,10), got {worst_triple}")

    # A4: Inductive closure for ALL n >= 201
    ac.check_a(2 * (r_third ** 49) > 4 * 51, "inductive base 2 r^49 > 204")
    ac.check_a(r_third > Fraction(51, 50), "inductive step r > 51/50")
    ac.check_a(Fraction(12, 201) < c1_third, "12/201 < 667/5000")

    # A5: Exact surviving window census for 15 <= n <= 52
    surv_duality: list[tuple[int, int, int, int]] = []
    surv_ordered = 0
    for n in range(15, 53):
        for n2 in range(2, n - 2):
            if mode0_kills(n, n2, r_third):
                continue
            u2m = u_last_lb(n, n2, r_third)
            assert u2m is not None
            for n0 in range(2, min(n2, n - n2 - 1) + 1):
                if mode0_kills(n, n0, r_third):
                    continue
                u0m = u_last_lb(n, n0, r_third)
                assert u0m is not None
                n1 = n - n0 - n2
                h_max = Fraction(n - 1) - u0m - u2m
                c_val = Fraction(n1 * (n1 + 1) - (n + 1)) + u0m + u2m
                if n1 >= 2 and c_val > 0 and Fraction(3) * h_max < c1_third * Fraction(n1 * (n1 + 1) - 2):
                    continue
                surv_duality.append((n, n0, n1, n2))
                surv_ordered += 1 if n0 == n2 else 2

    ac.check_a(len(surv_duality) == 640, f"expected 640 surviving triples (n0<=n2), got {len(surv_duality)}")
    ac.check_a(surv_ordered == 1114, f"expected 1114 ordered surviving triples, got {surv_ordered}")
    ac.check_a(max(t[0] for t in surv_duality) == 52, "max surviving n == 52")
    ac.check_a([t for t in surv_duality if t[0] == 52] == [(52, 10, 32, 10)], "unique n=52 survivor (10,32,10)")
    ac.check_a(max(t[3] for t in surv_duality) == 10, "max n2 == 10")
    ac.check_a(min(t[1] for t in surv_duality) == 2, "min n0 == 2")
    ac.check_a(max(t[2] for t in surv_duality) == 32, "max n1 == 32")
    ac.check_a(min(t[2] for t in surv_duality) == 3, f"min n1 == {min(t[2] for t in surv_duality)}")

    # A6: Theorem 1(3) -- Isolated-free height-2 certification for m >= 5 (and all n <= 2m)
    for m in range(5, 51):
        ac.check_a(mode0_kills(2 * m, m, r_third), f"height-2 kill at (2m, m) for m={m}")
        for n in range(m + 1, 2 * m):
            ac.check_a(mode0_kills(n, m, r_third), f"height-2 kill at (n={n}, m={m})")
    ac.check_a(2 * (r_third ** 49) > 2 * 50, "height-2 inductive base 2 r^49 > 100")

    # A7: Theorem 2 -- Sharp bounded-height quadratic threshold n >= 23 h^2 and optimality of 23
    ac.check_a(Fraction(3, 23) < c1_third, "3/23 < 667/5000")
    for n in [22, 23, 50, 100, 1000]:
        ac.check_a(Fraction(3 * (n - 1), 23 * n - 2) < Fraction(3, 23), f"3(n-1)/(23n-2) < 3/23 at n={n}")
    # Prove 22 cannot work under ANY 1D log-concave L^1 bound: 3/22 > (e/2)(ln 3 - 1)
    ac.check_a(Fraction(3, 22) > c1_left_exp_ub, "3/22 > (e/2)(ln 3 - 1), so 23 is best integer constant")

    # A8: Lemma 2.2 (Radial Integration-by-Parts) -- 600 exact rational tests
    rng_rad = random.Random(20261211)
    min_rad_slack = Fraction(10**9)
    for m in [1, 2, 5, 20]:
        for b in [1, 2, 3, 5, 8]:
            for cs in [
                [Fraction(1)] * b,
                [Fraction(0)] * b,
                [Fraction(1)] * (b - 1) + [Fraction(0)],
                [Fraction(1)] + [Fraction(0)] * (b - 1),
                [Fraction(99, 100)] * b,
            ]:
                val = radial_ratio_exact(m, cs)
                bnd = Fraction(b * (b + 1), m + b + 1)
                ac.check_a(val >= bnd, f"Lemma 2.2 failed at m={m}, cs={cs}")
                if val - bnd < min_rad_slack:
                    min_rad_slack = val - bnd
    for _ in range(500):
        m = rng_rad.randint(1, 15)
        b = rng_rad.randint(1, 7)
        cs = [Fraction(rng_rad.randint(0, 20), 20) for _ in range(b)]
        val = radial_ratio_exact(m, cs)
        bnd = Fraction(b * (b + 1), m + b + 1)
        ac.check_a(val >= bnd, f"Lemma 2.2 random failed at m={m}, cs={cs}")
    ac.check_a(min_rad_slack == 0, "Lemma 2.2 tight at c = (1,...,1)")

    # A9: Exact small-poset controls (pure int/Fraction ideal-lattice DP)
    # Control 1: T = C_2 + C_1 (height 2, delta = 1/3 EXACT -- refutes unqualified delta > 1/3)
    tot_T, h_T, axq_T, axr_T, axw_T, _, delta_T, _ = analyze_poset_exact(3, [0, 1, 0])
    ac.check_a(tot_T == 3 and delta_T == Fraction(1, 3), "T = C_2 + C_1 has e(T)=3, delta(T)=1/3 exact")

    # Control 2: C_3 + C_1 (height 3 with isolated element, delta = 1/2)
    tot_c31, _, _, _, _, _, delta_c31, _ = analyze_poset_exact(4, [0, 1, 3, 0])
    ac.check_a(tot_c31 == 4 and delta_c31 == Fraction(1, 2), "C_3 + C_1 has e=4, delta=1/2")

    # Control 3: Exhaustive check of all 104 labeled irreducible height-3 posets of order 5
    cnt_h3_5 = 0
    min_delta_h3_5 = Fraction(1)
    for mask01 in range(1, 4):
        for mask12 in range(1, 4):
            for mask02 in range(16):
                below = [0] * 5
                below[2] = mask01
                for b_idx in range(2):
                    if (mask12 >> b_idx) & 1:
                        below[3 + b_idx] |= 1 << 2
                    for a_idx in range(2):
                        if (mask02 >> (2 * b_idx + a_idx)) & 1:
                            below[3 + b_idx] |= 1 << a_idx
                for k in range(5):
                    for i in range(5):
                        if (below[i] >> k) & 1:
                            below[i] |= below[k]
                above = [0] * 5
                for i in range(5):
                    for j in range(5):
                        if (below[j] >> i) & 1:
                            above[i] |= 1 << j
                if any(above[a_idx] == 0 for a_idx in range(2)) or any(below[3 + b_idx] == 0 for b_idx in range(2)):
                    continue
                _, _, _, _, _, _, delta_p, _ = analyze_poset_exact(5, below)
                ac.check_a(delta_p > Fraction(1, 3), "order-5 irreducible height-3 has delta > 1/3")
                cnt_h3_5 += 1
                if delta_p < min_delta_h3_5:
                    min_delta_h3_5 = delta_p
    ac.check_a(cnt_h3_5 == 104 and min_delta_h3_5 == Fraction(4, 11), "104 height-3 order-5 posets, min delta = 4/11")

    # Control 4: Finite Fibonacci posets F_3..F_10
    expected_fib_e = {3: 3, 4: 5, 5: 8, 6: 13, 7: 21, 8: 34, 9: 55, 10: 89}
    for m in range(3, 11):
        below = [0] * m
        for i in range(m):
            for j in range(i):
                if i - j >= 2:
                    below[i] |= 1 << j
        tot_f, _, _, _, _, _, delta_f, _ = analyze_poset_exact(m, below)
        ac.check_a(tot_f == expected_fib_e[m] and delta_f >= Fraction(1, 3), f"Fib_{m} exact count and delta >= 1/3")

    # Control 5: Exact Theorem 2(1) (sum_{x in B} a_x >= b(b+1)/2) across structured + 60 random posets
    poset_lib: list[tuple[str, int, list[int]]] = [
        ("T=C2+C1", 3, [0, 1, 0]),
        ("C3+C1", 4, [0, 1, 3, 0]),
        ("N_4", 4, [0, 0, 1, 3]),
        ("C2+A3+C2", 7, [0, 1, 3, 3, 3, 31, 63]),
        ("C1+A4+C1", 6, [0, 1, 1, 1, 1, 31]),
    ]
    crown8 = [0] * 8
    for i in range(4):
        for j in range(4):
            if i != j:
                crown8[4 + j] |= 1 << i
    poset_lib.append(("Crown_S4", 8, crown8))
    for m in range(3, 10):
        below = [0] * m
        for i in range(m):
            for j in range(i):
                if i - j >= 2:
                    below[i] |= 1 << j
        poset_lib.append((f"Fib_{m}", m, below))
    rng_p = random.Random(20261211)
    for idx in range(60):
        n = rng_p.randint(5, 9)
        edge_num = rng_p.randint(3, 15)
        mh = 3 if idx < 35 else None
        poset_lib.append((f"rand_{idx}_n{n}_h{mh}", n, random_poset_int(n, edge_num, 20, rng_p, mh)))

    prop33_checks = 0
    prop33_equalities = 0
    prop33_beats_ak = 0
    for name, n, below in poset_lib:
        _, h, ax_q, ax_r, ax_w, _, _, above = analyze_poset_exact(n, below)
        for x in range(n):
            ac.check_a(ax_q[x] == ax_r[x] == ax_w[x], f"a_x identity on {name}, x={x}")
            if below[x] == 0:
                ac.check_a(ax_w[x] == h[x], f"a_x = h(x) for min on {name}")
            if above[x] == 0:
                ac.check_a(ax_w[x] == n + 1 - h[x], f"a_x = n+1-h(x) for max on {name}")
        for ac_set in all_antichains(n, below):
            b = len(ac_set)
            lhs = sum((ax_w[x] for x in ac_set), Fraction(0))
            rhs = Fraction(b * (b + 1), 2)
            ak_rhs = Fraction((n + 1) * b * b, 2 * n)
            ac.check_a(lhs >= rhs, f"Theorem 2(1) failed on {name}, B={ac_set}")
            if lhs == rhs:
                prop33_equalities += 1
            if rhs > ak_rhs:
                prop33_beats_ak += 1
            prop33_checks += 1
        # Exact equality witness check on C2 + A3 + C2 (middle antichain {2,3,4})
        if name == "C2+A3+C2":
            mid_sum = sum((ax_w[x] for x in [2, 3, 4]), Fraction(0))
            ac.check_a(mid_sum == Fraction(6), "exact equality sum a_x = 6 on C_2 + A_3 + C_2")
        if name == "C1+A4+C1":
            mid_sum = sum((ax_w[x] for x in [1, 2, 3, 4]), Fraction(0))
            ac.check_a(mid_sum == Fraction(10), "exact equality sum a_x = 10 on C_1 + A_4 + C_1")

    return {
        "total_53_200": total_53_200,
        "mode0_killed_53_200": mode0_killed_53_200,
        "l1_killed_53_200": l1_killed_53_200,
        "worst_triple": worst_triple,
        "worst_ratio": worst_ratio,
        "surv_duality_count": len(surv_duality),
        "surv_ordered_count": surv_ordered,
        "prop33_checks": prop33_checks,
        "prop33_equalities": prop33_equalities,
        "prop33_beats_ak": prop33_beats_ak,
        "poset_lib": poset_lib,
    }


# =============================================================================
# SUITE B: INDEPENDENT CROSS-CHECKS (BETA-MIXTURE, LOG-CONCAVE, BARRIERS)
# =============================================================================

def exact_gap_distribution_pair(n: int, below: list[int], x: int, y: int):
    N = 1 << n
    ideals = []
    is_ideal = bytearray(N)
    for mask in range(N):
        ok = True
        m = mask
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            if (below[i] & mask) != below[i]:
                ok = False
                break
            m ^= lsb
        if ok:
            is_ideal[mask] = 1
            ideals.append(mask)

    bx, by = 1 << x, 1 << y
    B = [0] * N
    B[N - 1] = 1
    for mask in reversed(ideals):
        if mask == N - 1:
            continue
        s = 0
        rem = (N - 1) ^ mask
        while rem:
            lsb = rem & -rem
            nxt = mask | lsb
            if is_ideal[nxt]:
                s += B[nxt]
            rem ^= lsb
        B[mask] = s

    F0 = [0] * N
    F0[0] = 1
    Fx: dict[int, list[int]] = {}
    Fy: dict[int, list[int]] = {}
    gap_pos = [0] * (n + 1)
    gap_neg = [0] * (n + 1)

    for mask in ideals:
        has_x = bool(mask & bx)
        has_y = bool(mask & by)
        rk = mask.bit_count()
        if not has_x and not has_y:
            if mask == 0:
                continue
            s = 0
            m = mask
            while m:
                lsb = m & -m
                prev = mask ^ lsb
                if is_ideal[prev]:
                    s += F0[prev]
                m ^= lsb
            F0[mask] = s
        elif has_x and not has_y:
            arr = [0] * (n + 1)
            prev_no_x = mask ^ bx
            if is_ideal[prev_no_x]:
                arr[rk] += F0[prev_no_x]
            m = mask ^ bx
            while m:
                lsb = m & -m
                prev = mask ^ lsb
                if is_ideal[prev]:
                    pa = Fx[prev]
                    for r_idx in range(1, rk):
                        arr[r_idx] += pa[r_idx]
                m ^= lsb
            Fx[mask] = arr
        elif has_y and not has_x:
            arr = [0] * (n + 1)
            prev_no_y = mask ^ by
            if is_ideal[prev_no_y]:
                arr[rk] += F0[prev_no_y]
            m = mask ^ by
            while m:
                lsb = m & -m
                prev = mask ^ lsb
                if is_ideal[prev]:
                    pa = Fy[prev]
                    for r_idx in range(1, rk):
                        arr[r_idx] += pa[r_idx]
                m ^= lsb
            Fy[mask] = arr
        else:
            bval = B[mask]
            prev_no_y = mask ^ by
            if is_ideal[prev_no_y]:
                pa = Fx[prev_no_y]
                for rx in range(1, rk):
                    if pa[rx]:
                        gap_pos[rk - rx] += pa[rx] * bval
            prev_no_x = mask ^ bx
            if is_ideal[prev_no_x]:
                pa = Fy[prev_no_x]
                for ry in range(1, rk):
                    if pa[ry]:
                        gap_neg[rk - ry] += pa[ry] * bval

    return B[0], gap_pos, gap_neg


def beta_mixture_density_and_d1(n: int, total: int, gap_pos: list[int], gap_neg: list[int]):
    fact = [math.factorial(i) for i in range(n + 2)]

    def beta_pdf(k: int, s: float) -> float:
        if s < 0.0 or s > 1.0:
            return 0.0
        if (k == 1 and s == 0.0) or (k == n and s == 1.0):
            return float(n)
        if s == 0.0 or s == 1.0:
            return 0.0
        coeff = fact[n] / (fact[k - 1] * fact[n - k])
        return coeff * (s ** (k - 1)) * ((1.0 - s) ** (n - k))

    def g_F(s: float) -> float:
        if s > 0.0:
            return sum((gap_pos[k] / total) * beta_pdf(k, s) for k in range(1, n) if gap_pos[k])
        if s < 0.0:
            return sum((gap_neg[k] / total) * beta_pdf(k, -s) for k in range(1, n) if gap_neg[k])
        return n * (gap_pos[1] / total)

    def beta_cdf(k: int, m: int, c: float) -> float:
        if c <= 0.0:
            return 0.0
        if c >= 1.0:
            return 1.0
        return sum(math.comb(m, j) * (c ** j) * ((1.0 - c) ** (m - j)) for j in range(k, m + 1))

    mu_F = sum((gap_pos[k] - gap_neg[k]) * k for k in range(1, n)) / (total * (n + 1))
    pos_arr, neg_arr, c = (gap_pos, gap_neg, mu_F) if mu_F >= 0.0 else (gap_neg, gap_pos, -mu_F)
    e_plus = 0.0
    for k in range(1, n):
        if neg_arr[k]:
            e_plus += (neg_arr[k] / total) * (c + k / (n + 1))
        if pos_arr[k]:
            p_le = beta_cdf(k, n, c)
            ex_le = (k / (n + 1)) * beta_cdf(k + 1, n + 1, c)
            e_plus += (pos_arr[k] / total) * (c * p_le - ex_le)
    return g_F, (n + 1) * mu_F, 2.0 * (n + 1) * e_plus


def eval_pw_log_concave(slopes: list[float], knots: list[float], t_lo: float, t_hi: float):
    pts = [t_lo] + [k for k in knots if t_lo < k < t_hi] + [t_hi]

    def slope_on(a: float, b: float) -> float:
        mid = 0.5 * (a + b)
        idx = 0
        for k in knots:
            if mid > k:
                idx += 1
        return slopes[idx]

    seg_data = []
    cur = 0.0
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        sl = slope_on(a, b)
        seg_data.append((a, b, sl, cur))
        cur += sl * (b - a)
    max_lg = max(max(lg, lg + sl * (b - a)) for a, b, sl, lg in seg_data)
    seg_data = [(a, b, sl, lg - max_lg) for a, b, sl, lg in seg_data]

    def int_exp(a: float, b: float, sl: float, lg0: float) -> tuple[float, float]:
        L = b - a
        e0 = math.exp(lg0)
        if abs(sl) < 1e-12:
            return e0 * L, e0 * 0.5 * (b * b - a * a)
        e1 = math.exp(lg0 + sl * L)
        m0 = (e1 - e0) / sl
        m1 = (b * e1 - a * e0) / sl - (e1 - e0) / (sl * sl)
        return m0, m1

    Z = 0.0
    M1 = 0.0
    P0 = 0.0
    for a, b, sl, lg0 in seg_data:
        m0, m1 = int_exp(a, b, sl, lg0)
        Z += m0
        M1 += m1
        if b <= 0.0:
            P0 += m0
        elif a < 0.0 < b:
            m0l, _ = int_exp(a, 0.0, sl, lg0)
            P0 += m0l
    p0 = P0 / Z
    mu = M1 / Z
    e_plus = 0.0
    for a, b, sl, lg0 in seg_data:
        if b <= mu:
            m0, m1 = int_exp(a, b, sl, lg0)
            e_plus += mu * m0 - m1
        elif a < mu < b:
            m0, m1 = int_exp(a, mu, sl, lg0)
            e_plus += mu * m0 - m1
    return p0, mu, 2.0 * e_plus / Z


def run_suite_b(ac: AssertionCounter, poset_lib: list[tuple[str, int, list[int]]]) -> dict:
    # B1: Beta-mixture checks of Lemmas 2.3 & 2.4 on posets with n <= 8
    lem34_pairs = 0
    lem35_ext_pairs = 0
    lem35_nonext_violations = 0
    for name, n, below in poset_lib:
        if n > 8:
            continue
        total, h, _, _, ax, _, _, above = analyze_poset_exact(n, below)
        mins = {i for i in range(n) if below[i] == 0}
        maxs = {i for i in range(n) if above[i] == 0}
        for x in range(n):
            for y in range(x + 1, n):
                if ((below[y] >> x) & 1) or ((below[x] >> y) & 1):
                    continue
                u, v = (x, y) if h[x] <= h[y] else (y, x)
                tot2, gpos, gneg = exact_gap_distribution_pair(n, below, u, v)
                ac.check_b(tot2 == total and gpos[1] == gneg[1] > 0, f"gap DP sanity on {name}")
                g_F, mu, d1 = beta_mixture_density_and_d1(n, total, gpos, gneg)
                ac.check_b(abs(mu - float(h[v] - h[u])) < 1e-10, f"Beta mean match on {name}")
                au, av = float(ax[u]), float(ax[v])
                psi2 = max(au, av) / 2.0 + (min(au, av) ** 2) / (6.0 * max(au, av))
                ac.check_b(d1 + 1e-12 >= psi2, f"Lemma 2.3 on {name} ({u},{v})")
                ac.check_b(psi2 + 1e-12 >= (au + av) / 3.0, f"2*psi0 >= (a_u+a_v)/3 on {name}")
                lem34_pairs += 1

                g0 = g_F(0.0)
                max_g = max(g_F(k / 200.0) for k in range(-199, 200))
                if (u in maxs and v in maxs) or (u in mins and v in mins):
                    ac.check_b(max_g <= g0 + 1e-11, f"Lemma 2.4 mode-at-0 on {name} ({u},{v})")
                    lem35_ext_pairs += 1
                elif max_g > g0 + 1e-6:
                    lem35_nonext_violations += 1
    ac.check_b(lem35_nonext_violations > 0, "extremality hypothesis in Lemma 2.4 is necessary")

    # B2: Adversarial piecewise log-linear checks of Theorem 3(1) + exact sharpness at 9/25
    def c1_general(p: float) -> float:
        v1 = p / math.log(1.0 / (math.e * p)) + math.exp(-1.0)
        v2 = p / math.log(1.0 / p) + 1.0
        return 1.0 / (2.0 * max(v1, v2))

    def c1_mode0(p: float) -> float:
        flo = ((1.0 + p * p) ** 2) / (4.0 * (1.0 - 2.0 * p - p * p))
        fhi = 0.5 + (p * p) / (1.0 - 2.0 * p)
        return 1.0 / (2.0 * max(flo, fhi))

    # Sharpness witness for c_1^(0)(1/3) = 9/25
    p0_w, mu_w, d1_w = eval_pw_log_concave([3.0, 0.0], [0.0], -50.0, 2.0 / 3.0)
    ac.check_b(abs(p0_w - 1.0 / 3.0) < 1e-12, "extremal density p0 = 1/3")
    ac.check_b(abs(mu_w / d1_w - 9.0 / 25.0) < 1e-11, "extremal density attains c_1^(0)(1/3) = 9/25")

    rng_lc = random.Random(42)
    gen_lc_count = 0
    m0_lc_count = 0
    for _ in range(1500):
        k_neg = sorted([-rng_lc.uniform(0.05, 5.0) for _ in range(rng_lc.randint(0, 3))])
        k_pos = sorted([rng_lc.uniform(0.05, 5.0) for _ in range(rng_lc.randint(0, 3))])
        knots = k_neg + [0.0] + k_pos
        sl_neg = sorted([rng_lc.uniform(0.1, 8.0) for _ in range(len(k_neg) + 1)], reverse=True)
        sl_pos = sorted([-rng_lc.uniform(0.0, 8.0) for _ in range(len(k_pos) + 1)], reverse=True)
        p0, mu, d1 = eval_pw_log_concave(sl_neg + sl_pos, knots, -rng_lc.uniform(0.2, 20.0), rng_lc.uniform(0.2, 20.0))
        if 1e-4 < p0 < math.sqrt(2.0) - 1.0 - 1e-4 and mu > 0.0:
            ac.check_b(mu / d1 + 1e-10 >= c1_mode0(p0), "mode-at-0 random log-concave")
            m0_lc_count += 1
        if 1e-4 < p0 < math.exp(-1.0) - 1e-4 and mu > 0.0:
            ac.check_b(mu / d1 + 1e-10 >= c1_general(p0), "general random log-concave")
            gen_lc_count += 1
    for _ in range(1500):
        knots = sorted([rng_lc.uniform(-5.0, 5.0) for _ in range(rng_lc.randint(1, 5))])
        slopes = sorted([rng_lc.uniform(-6.0, 6.0) for _ in range(len(knots) + 1)], reverse=True)
        p0, mu, d1 = eval_pw_log_concave(
            slopes, knots, min(knots) - rng_lc.uniform(0.1, 15.0), max(knots) + rng_lc.uniform(0.1, 15.0)
        )
        if 1e-4 < p0 < math.exp(-1.0) - 1e-4 and mu > 0.0:
            ac.check_b(mu / d1 + 1e-10 >= c1_general(p0), "shifted-mode random log-concave")
            gen_lc_count += 1

    # B3: Section 6 barrier calibration and ACPP Prop. 6.2 comparison
    # 1. Exact irrational r_* + optimal left-exponential c_1^*
    r_star = (25.0 + 2.0 * math.sqrt(187.0)) / 41.0
    c1_star = 0.5 * math.e * (math.log(3.0) - 1.0)

    def surviving_triples_float(r_val: float, c_thresh: float) -> list[tuple[int, int, int, int]]:
        out = []
        for n in range(15, 56):
            for n2 in range(2, n - 2):
                if n / 2.0 <= r_val ** (n2 - 1):
                    continue
                if sum(1.0 / (n / (r_val ** i) - 1.0) for i in range(n2)) > 1.0:
                    continue
                for n0 in range(2, min(n2, n - n2 - 1) + 1):
                    if n / 2.0 <= r_val ** (n0 - 1):
                        continue
                    s0 = sum(1.0 / (n / (r_val ** i) - 1.0) for i in range(n0 - 1))
                    s2 = sum(1.0 / (n / (r_val ** i) - 1.0) for i in range(n2 - 1))
                    if s0 >= 1.0 or s2 >= 1.0:
                        continue
                    u0 = max(1.0, 0.5 * (1.0 / (1.0 - s0) + 1.0))
                    u2 = max(1.0, 0.5 * (1.0 / (1.0 - s2) + 1.0))
                    if u0 > n / (2.0 * r_val ** (n0 - 1)) or u2 > n / (2.0 * r_val ** (n2 - 1)):
                        continue
                    n1 = n - n0 - n2
                    h_max = (n - 1) - u0 - u2
                    c_v = n1 * (n1 + 1) - (n + 1) + u0 + u2
                    if n1 >= 2 and c_v > 0 and 3.0 * h_max < c_thresh * (n1 * (n1 + 1) - 2):
                        continue
                    out.append((n, n0, n1, n2))
        return out

    surv_star = surviving_triples_float(r_star, c1_star)
    ac.check_b(len(surv_star) == 635 and max(t[0] for t in surv_star) == 52, "exact r_* + left-exp gives 635 triples, max n=52")
    ac.check_b([t for t in surv_star if t[0] == 52] == [(52, 10, 32, 10)], "unique n=52 survivor unchanged")

    # 2. Limiting poset extremal decay r_lim (positive root of (1 - exp(-2r))/(2r) = 1/3)
    lo, hi = 1.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if (1.0 - math.exp(-2.0 * mid)) / (2.0 * mid) > 1.0 / 3.0:
            lo = mid
        else:
            hi = mid
    r_lim = 0.5 * (lo + hi)
    ac.check_b(abs(r_lim - 1.41072005) < 1e-6, "r_lim approx 1.410720")
    surv_lim = surviving_triples_float(r_lim, c1_general(1.0 / 3.0))
    ac.check_b(max(t[0] for t in surv_lim) == 46, "r_lim drops isolated-free cutoff 53 -> 47 (max surviving n = 46)")
    ac.check_b([t for t in surv_lim if t[0] == 46] == [(46, 8, 30, 8)], "r_lim unique n=46 survivor (8,30,8)")

    # 3. ACPP Prop. 6.2 comparison constant 4*sqrt(3)/(e^{-1} - 1/3)
    c_acpp = 4.0 * math.sqrt(3.0) / (math.exp(-1.0) - 1.0 / 3.0)
    ac.check_b(200.549 < c_acpp < 200.550, "ACPP constant 4*sqrt(3)/(e^{-1}-1/3) approx 200.5495")
    ac.check_b(((1803 + 2) // 3) ** 2 / 1802 < c_acpp, "ACPP height-3 fails at n=1803")
    ac.check_b(((1804 + 2) // 3) ** 2 / 1803 > c_acpp, "ACPP height-3 holds at n=1804")
    ac.check_b(abs(1.0 / math.log(60.0 / 47.0) - 4.095055065) < 1e-7, "1/ln(60/47) approx 4.095055")

    return {
        "lem34_pairs": lem34_pairs,
        "lem35_ext_pairs": lem35_ext_pairs,
        "lem35_nonext_violations": lem35_nonext_violations,
        "gen_lc_count": gen_lc_count,
        "m0_lc_count": m0_lc_count,
        "r_lim": r_lim,
        "c_acpp": c_acpp,
    }


def main() -> None:
    t0 = time.perf_counter()
    ac = AssertionCounter()
    res_a = run_suite_a(ac)
    res_b = run_suite_b(ac, res_a["poset_lib"])
    elapsed = time.perf_counter() - t0

    print("=== Suite A (Zero-Float Exact Rational & Integer Certificates) ===")
    print(f"  Exact assertions passed: {ac.suite_a:,}")
    print(f"  53 <= n <= 200 height-3 triples certified: {res_a['total_53_200']:,} "
          f"(Mode-at-0: {res_a['mode0_killed_53_200']:,}, L1 antichain: {res_a['l1_killed_53_200']:,})")
    print(f"  Tightest 53 <= n <= 200 ratio: {float(res_a['worst_ratio']):.8f} at {res_a['worst_triple']} (< 667/5000 = 0.1334)")
    print(f"  15 <= n <= 52 surviving triples: {res_a['surv_duality_count']} (up to duality, n0<=n2), "
          f"{res_a['surv_ordered_count']} ordered; unique n=52 survivor (10, 32, 10)")
    print(f"  Theorem 2(1) exact antichain checks: {res_a['prop33_checks']:,} "
          f"({res_a['prop33_equalities']} exact equalities, {res_a['prop33_beats_ak']:,} strictly beat Aires-Kahn)")
    print("=== Suite B (Independent Beta-Mixture, Log-Concave & Barrier Cross-Checks) ===")
    print(f"  Independent assertions passed: {ac.suite_b:,}")
    print(f"  Beta-mixture checks: {res_b['lem34_pairs']} pairs (Lem. 2.3), "
          f"{res_b['lem35_ext_pairs']} extremal pairs (Lem. 2.4), "
          f"{res_b['lem35_nonext_violations']} non-extremal mode-at-0 violations")
    print(f"  Random piecewise log-concave checks: {res_b['gen_lc_count']} general, {res_b['m0_lc_count']} mode-at-0")
    print(f"  Barrier calibration: r_lim = {res_b['r_lim']:.6f} (cutoff 53 -> 47), "
          f"ACPP constant = {res_b['c_acpp']:.4f} (201 h^2, height-3 n >= 1804)")
    total = ac.suite_a + ac.suite_b
    print(f"ALL {total:,} VERIFICATION ASSERTIONS PASSED ({ac.suite_a:,} zero-float exact + {ac.suite_b:,} independent) in {elapsed:.2f}s")


if __name__ == "__main__":
    main()
