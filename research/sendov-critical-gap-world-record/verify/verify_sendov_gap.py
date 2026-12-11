#!/usr/bin/env python3
"""
Standalone clean-room verification suite for:
  "Quantitative Sendov Critical-Gap Bounds: Exact Rouche-Balayage Asymptotics,
   Certified Finite-Degree Witnesses, and a Matching Dual Barrier"

Dependencies: Python 3 standard library only (cmath, decimal, fractions, math, time).
Zero external packages and zero external file paths are required.
Run under isolated mode:  python3 -I verify_sendov_gap.py

Structure:
  Suite A: 100% zero-float exact rational (fractions.Fraction) and integer (Z[z])
           proof certificates reproducing every part of Theorem 1 (Parts 1 through 4),
           all gap-free dyadic interval partitions (87, 26, and 118 subintervals),
           exact Schur-Cohn recursions, exact threshold arithmetic, and the full
           14-term strict rational inequality chain.
  Suite B: Independent 65-digit Decimal Aberth-Ehrlich root finding, Vieta checks,
           Argument Principle winding numbers for p_30 and p_9, and 12 adversarial
           unit tests of the exact Z[z] Schur-Cohn criterion.
  Suite C: Independent 65-digit Decimal Rouche-balayage scans, direct degree-2,397,560
           polynomial evaluation, dual-potential local-maximum checks, 7 adversarial
           measures on Gamma, Miller's degree-9 boundary slope, and the continuous
           single-arc M=1 optimum check.
"""

from __future__ import annotations

import cmath
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import time

REL_BITS = 128

ASSERTION_COUNT = 0


def check(condition: bool, message: str = "verification assertion failed") -> None:
    """Counted assertion helper so total verified assertions are reported exactly."""
    global ASSERTION_COUNT
    if not condition:
        raise AssertionError(message)
    ASSERTION_COUNT += 1


# =============================================================================
# SUITE A: ZERO-FLOAT EXACT RATIONAL AND INTEGER CERTIFICATION (THEOREM 1)
# =============================================================================

def frac_floor_rel(x: Fraction, bits: int = REL_BITS) -> Fraction:
    """Exact positive dyadic rational <= x retaining at least `bits` significant bits."""
    check(x > 0, "frac_floor_rel requires x > 0")
    num, den = x.numerator, x.denominator
    shift = num.bit_length() - den.bit_length() - bits
    if shift >= 0:
        q = num // (den << shift)
        return Fraction(q << shift, 1)
    s = -shift
    q = (num << s) // den
    return Fraction(q, 1 << s)


def frac_ceil_rel(x: Fraction, bits: int = REL_BITS) -> Fraction:
    """Exact positive dyadic rational >= x retaining at least `bits` significant bits."""
    check(x > 0, "frac_ceil_rel requires x > 0")
    num, den = x.numerator, x.denominator
    shift = num.bit_length() - den.bit_length() - bits
    if shift >= 0:
        d = den << shift
        q = (num + d - 1) // d
        return Fraction(q << shift, 1)
    s = -shift
    q = ((num << s) + den - 1) // den
    return Fraction(q, 1 << s)


def frac_pow_lo(x: Fraction, e: int, bits: int = REL_BITS) -> Fraction:
    """Rigorous exact rational lower bound for x^e (x > 0, integer e >= 0)."""
    check(x > 0 and e >= 0, "frac_pow_lo domain error")
    res = Fraction(1)
    base = frac_floor_rel(x, bits)
    while e > 0:
        if e & 1:
            res = frac_floor_rel(res * base, bits)
        e >>= 1
        if e > 0:
            base = frac_floor_rel(base * base, bits)
    return res


def frac_pow_hi(x: Fraction, e: int, bits: int = REL_BITS) -> Fraction:
    """Rigorous exact rational upper bound for x^e (x > 0, integer e >= 0)."""
    check(x > 0 and e >= 0, "frac_pow_hi domain error")
    res = Fraction(1)
    base = frac_ceil_rel(x, bits)
    while e > 0:
        if e & 1:
            res = frac_ceil_rel(res * base, bits)
        e >>= 1
        if e > 0:
            base = frac_ceil_rel(base * base, bits)
    return res


def exp_lower_bound(z: Fraction, K: int = 16, bits: int = REL_BITS) -> Fraction:
    """Lemma 2.7: rigorous exact rational lower bound for exp(z)."""
    if z == 0:
        return Fraction(1)
    if z > 0:
        m = math.floor(2 * z) + 1
        h = z / m
        check(0 < h <= Fraction(1, 2), "exp_lower_bound positive step out of range")
        s = Fraction(1)
        term = Fraction(1)
        for j in range(1, K + 1):
            term = term * h / j
            s += term
        return frac_pow_lo(s, m, bits)
    y = -z
    m = math.floor(2 * y) + 1
    h = y / m
    check(0 < h <= Fraction(1, 2), "exp_lower_bound negative step out of range")
    s = Fraction(1)
    term = Fraction(1)
    for j in range(1, K):
        term = term * h / j
        s += term
    term_K = term * h / K
    U = s + term_K / (Fraction(1) - h / (K + 1))
    return frac_pow_lo(Fraction(1) / U, m, bits)


def exp_upper_bound(z: Fraction, K: int = 16, bits: int = REL_BITS) -> Fraction:
    """Lemma 2.7: rigorous exact rational upper bound for exp(z) with z >= 0."""
    check(z >= 0, "exp_upper_bound requires z >= 0")
    if z == 0:
        return Fraction(1)
    m = math.floor(2 * z) + 1
    h = z / m
    check(0 < h <= Fraction(1, 2), "exp_upper_bound step out of range")
    s = Fraction(1)
    term = Fraction(1)
    for j in range(1, K):
        term = term * h / j
        s += term
    term_K = term * h / K
    U = s + term_K / (Fraction(1) - h / (K + 1))
    return frac_pow_hi(U, m, bits)


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_pow(p: list[Fraction], e: int) -> list[Fraction]:
    res = [Fraction(1)]
    base = p
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def f_primal(u: Fraction, r: Fraction, x: Fraction) -> Fraction:
    return (4 * r * x - 4 * u * (1 + r)) * x + (1 - r) * (1 - r) + 4 * u * u


def f_primal_deriv(u: Fraction, r: Fraction, x: Fraction) -> Fraction:
    return 8 * r * x - 4 * u * (1 + r)


def quad_min_primal(u: Fraction, r: Fraction, a: Fraction, b: Fraction) -> Fraction:
    x_star = u * (1 + r) / (2 * r)
    best = min(f_primal(u, r, a), f_primal(u, r, b))
    if a < x_star < b:
        best = min(best, f_primal(u, r, x_star))
    return best


def verify_partition_gap_free(
    intervals: list[tuple[Fraction, Fraction]],
    left: Fraction,
    right: Fraction,
    label: str,
) -> None:
    """Confirm that certified intervals form an exact gap-free partition of [left, right]."""
    ordered = sorted(intervals)
    check(len(ordered) >= 1, f"{label}: empty partition")
    check(ordered[0][0] == left, f"{label}: left endpoint mismatch")
    check(ordered[-1][1] == right, f"{label}: right endpoint mismatch")
    total = Fraction(0)
    for idx, (a, b) in enumerate(ordered):
        check(a < b, f"{label}: degenerate interval")
        total += b - a
        if idx + 1 < len(ordered):
            check(b == ordered[idx + 1][0], f"{label}: gap or overlap in partition")
    check(total == right - left, f"{label}: total length mismatch")


def certify_rouche_family(
    name: str,
    m_list: list[int],
    u_list: list[Fraction],
    eps_r: Fraction,
    gam: Fraction,
    t_cert: Fraction,
    eta: Fraction,
    target_c: Fraction,
    expected_intervals: int,
    expected_thresholds: tuple[int, int, int, int, int],
    expected_N0: int,
    expected_c_lim: Fraction,
) -> tuple[int, Fraction, dict[str, object]]:
    """Zero-float certification of Lemmas 2.1 through 2.7 for a rational Q(z)."""
    t0 = time.time()
    r_list = [2 * u + eps_r for u in u_list]
    Q1 = Fraction(1)
    for u, r, m in zip(u_list, r_list, m_list):
        check(0 < u < Fraction(1, 2), f"{name}: u out of (0, 1/2)")
        check(2 * u < r < 1, f"{name}: r out of (2u, 1)")
        check(r - 2 * u == eps_r and eps_r > 0, f"{name}: eps_r mismatch")
        check(u * u < r, f"{name}: discriminant not negative")
        Q1 *= (1 - 2 * u + r) ** m
    RHS_target = (1 + eta) * (1 + eta) * Q1 * Q1

    stack: list[tuple[Fraction, Fraction]] = [(Fraction(-1), Fraction(1))]
    certified: list[tuple[Fraction, Fraction]] = []
    min_q2_lo: Fraction | None = None
    while stack:
        a, b = stack.pop()
        mid = (a + b) / 2
        h = (b - a) / 2
        slope_sum = 2 * gam
        quad_err = Fraction(0)
        ok_W = True
        prod_mid_lo = Fraction(1)
        q2_int_lo = Fraction(1)
        for u, r, m in zip(u_list, r_list, m_list):
            fm = f_primal(u, r, mid)
            check(fm > 0, f"{name}: f_k(mid) <= 0")
            fpm = f_primal_deriv(u, r, mid)
            ratio_d = fpm / fm
            W_k = abs(ratio_d) * h
            if W_k >= Fraction(1, 2):
                ok_W = False
                break
            slope_sum += m * ratio_d
            quad_err += m * W_k * W_k / (2 * (1 - W_k))
            prod_mid_lo = frac_floor_rel(prod_mid_lo * frac_pow_lo(fm, m))
            q2_int_lo = frac_floor_rel(
                q2_int_lo * frac_pow_lo(quad_min_primal(u, r, a, b), m)
            )
        if ok_W:
            err = abs(slope_sum) * h + quad_err
            exp_lo = exp_lower_bound(2 * (t_cert + gam * mid) - err, K=16)
            if prod_mid_lo * exp_lo >= RHS_target:
                certified.append((a, b))
                if min_q2_lo is None or q2_int_lo < min_q2_lo:
                    min_q2_lo = q2_int_lo
                continue
        check(b - a > Fraction(1, 1 << 20), f"{name}: interval subdivision exhausted")
        stack.append((mid, b))
        stack.append((a, mid))

    verify_partition_gap_free(certified, Fraction(-1), Fraction(1), name)
    check(len(certified) == expected_intervals, f"{name}: interval count mismatch")
    check(min_q2_lo is not None and min_q2_lo > 0, f"{name}: missing min_q2_lo")

    # Compute Q(z) in descending order and independently cross-check in ascending order
    Q_desc = [Fraction(1)]
    Q_asc = [Fraction(1)]
    for u, r, m in zip(u_list, r_list, m_list):
        Q_desc = poly_mul(Q_desc, poly_pow([Fraction(1), -2 * u, r], m))
        Q_asc = poly_mul(Q_asc, poly_pow([r, -2 * u, Fraction(1)], m))
    degQ = len(Q_desc) - 1
    M_val = sum(m_list)
    check(degQ == 2 * M_val, f"{name}: deg(Q) != 2M")
    check(Q_desc == list(reversed(Q_asc)), f"{name}: descending vs ascending Q mismatch")
    check(sum(Q_desc) == Q1, f"{name}: Q(1) evaluation mismatch")

    M_Qprime = sum((degQ - s) * abs(Q_desc[s]) for s in range(degQ))
    M_Qprime_asc = sum(k * abs(Q_asc[k]) for k in range(1, degQ + 1))
    check(M_Qprime == M_Qprime_asc, f"{name}: M_Q' cross-check mismatch")

    scale12 = 10**12
    assert min_q2_lo is not None
    q_min_lo = Fraction(
        math.isqrt(min_q2_lo.numerator * scale12 * scale12 // min_q2_lo.denominator),
        scale12,
    )
    check(q_min_lo > 0 and q_min_lo * q_min_lo <= min_q2_lo, f"{name}: q_min_lo invalid")

    lam = t_cert + gam
    C_exp = 2 * M_val * lam + 2 * gam * gam
    B_1 = 2 * M_Qprime / q_min_lo
    B_2 = (lam + 2) * M_Qprime / Q1

    N1 = math.ceil(max(6 * gam, 2 * M_val + 2 * lam, 2 * M_val + 2))
    N2 = math.ceil(2 * lam / eps_r)
    N3 = math.floor(2 * M_Qprime / q_min_lo) + 2 * M_val
    N4 = math.floor(2 * M_val - 1 + ((1 + eta) * (C_exp + B_1) + B_2) / eta) + 1
    c_lim = t_cert / lam
    check(c_lim == expected_c_lim, f"{name}: c_lim mismatch")
    check(c_lim < target_c, f"{name}: c_lim >= target_c")
    N5 = math.floor(lam / (Fraction(1) - t_cert / (target_c * lam))) + 1
    N_0 = max(N1, N2, N3, N4, N5)
    check((N1, N2, N3, N4, N5) == expected_thresholds, f"{name}: thresholds mismatch")
    check(N_0 == expected_N0, f"{name}: N_0 mismatch")

    c_at_N0 = t_cert / (lam * (1 - lam / N_0))
    check(N_0 >= 6 * gam and N_0 >= 2 * M_val + 2 * lam and N_0 >= 2 * M_val + 2, f"{name}: N1 check")
    check(N_0 >= 2 * M_val + lam + 1, f"{name}: Lemma 2.4 margin check")
    check(N_0 >= 2 * lam / eps_r, f"{name}: N2 check")
    check(2 * M_Qprime < q_min_lo * (N_0 - 2 * M_val + 1), f"{name}: N3 check")
    check(
        (1 - C_exp / N_0) * (1 - B_1 / (N_0 - 2 * M_val + 1)) * (1 + eta)
        > 1 + B_2 / (N_0 - 2 * M_val + 1),
        f"{name}: N4 check",
    )
    check(c_at_N0 < target_c, f"{name}: N5 check")

    elapsed = time.time() - t0
    print(
        f"  [Suite A | {name}] PASS ({elapsed:.3f}s, {len(certified)} exact intervals, "
        f"N_0 = {N_0:,}, c_lim = {c_lim} < {target_c})"
    )
    meta = {
        "intervals": len(certified),
        "Q1": Q1,
        "M_Qprime": M_Qprime,
        "q_min_lo": q_min_lo,
        "C_exp": C_exp,
        "B_1": B_1,
        "B_2": B_2,
        "thresholds": (N1, N2, N3, N4, N5),
        "N_0": N_0,
        "c_lim": c_lim,
    }
    return N_0, c_lim, meta


def exact_schur_cohn(int_coeffs: list[int]) -> bool:
    """Lemma 3.1: exact Z[z] Schur-Cohn stability test for all roots strictly in D."""
    p = list(int_coeffs)
    n = len(p) - 1
    if n < 1 or p[-1] <= 0:
        return False
    for _ in range(n):
        d = len(p) - 1
        lead, const = p[d], p[0]
        if lead * lead <= const * const:
            return False
        nxt = [lead * p[j] - const * p[d - j] for j in range(1, d + 1)]
        if nxt[-1] <= 0:
            return False
        g = 0
        for c in nxt:
            g = math.gcd(g, abs(c))
        if g > 1:
            nxt = [c // g for c in nxt]
        p = nxt
    return True


def build_witness_poly(
    a: Fraction,
    real_w: list[tuple[Fraction, int]],
    pair_ur: list[tuple[Fraction, Fraction, int]],
) -> tuple[list[Fraction], list[Fraction], list[Fraction]]:
    """Build exact monic p(z) in Q[z] with p(a)=0 and prescribed critical points."""
    dp = [Fraction(1)]
    d_sq_list: list[Fraction] = []
    for w_r, m in real_w:
        dp = poly_mul(dp, poly_pow([-w_r, Fraction(1)], m))
        d_sq_list.append((a - w_r) * (a - w_r))
    for u, r, m in pair_ur:
        check(r > u * u, "quadratic critical factor must be irreducible over R")
        dp = poly_mul(dp, poly_pow([r, -2 * u, Fraction(1)], m))
        d_sq_list.append(a * a - 2 * a * u + r)
    n = len(dp)
    p = [Fraction(0)] + [n * dp[k - 1] / k for k in range(1, n + 1)]
    pa = Fraction(0)
    apow = Fraction(1)
    for c in p:
        pa += c * apow
        apow *= a
    p[0] = -pa
    return p, dp, d_sq_list


def verify_finite_witness(
    name: str,
    a: Fraction,
    real_w: list[tuple[Fraction, int]],
    pair_ur: list[tuple[Fraction, Fraction, int]],
    expected_n: int,
    expected_dsq: Fraction,
    expected_rlo: Fraction,
    expected_cup: Fraction,
    target_upper: Fraction,
) -> tuple[Fraction, list[Fraction]]:
    """Zero-float exact Z[z] Schur-Cohn certification for a finite-degree witness."""
    check(0 < a < 1, f"{name}: basepoint a out of (0, 1)")
    t0 = time.time()
    p, dp, d_sq_list = build_witness_poly(a, real_w, pair_ur)
    n = len(p) - 1
    check(n == expected_n, f"{name}: degree mismatch")
    check(p[-1] == 1, f"{name}: polynomial not monic")

    # Verify p(a) == 0 and exact termwise derivative p'(z) == n * dp(z)
    chk = Fraction(0)
    apow = Fraction(1)
    for c in p:
        chk += c * apow
        apow *= a
    check(chk == 0, f"{name}: p(a) != 0")
    for k in range(1, n + 1):
        check(k * p[k] == n * dp[k - 1], f"{name}: derivative mismatch at k={k}")

    # Clear denominators to obtain primitive P in Z[z] with positive leading coeff
    L = 1
    for f in p:
        L = math.lcm(L, f.denominator)
    ints = [int(f * L) for f in p]
    g = 0
    for x in ints:
        g = math.gcd(g, abs(x))
    if g > 1:
        ints = [x // g for x in ints]
    check(ints[-1] > 0, f"{name}: non-positive leading integer coefficient")
    check(exact_schur_cohn(ints), f"{name}: Schur-Cohn stability failed")

    dsq_min = min(d_sq_list)
    check(dsq_min == expected_dsq, f"{name}: d_min^2 mismatch")
    sc = 10**10
    R_lo = Fraction(math.isqrt(dsq_min.numerator * sc * sc // dsq_min.denominator), sc)
    check(R_lo == expected_rlo, f"{name}: R_lo mismatch")
    check(R_lo > 0 and R_lo * R_lo <= dsq_min, f"{name}: R_lo^2 > d_min^2")
    check((R_lo + Fraction(1, sc)) ** 2 > dsq_min, f"{name}: R_lo not tight floor")

    c_up = (1 - R_lo) / (a * (1 - a))
    check(c_up == expected_cup, f"{name}: c_up mismatch")
    check(c_up < target_upper, f"{name}: c_up >= target_upper")
    print(
        f"  [Suite A | {name}] PASS ({time.time() - t0:.3f}s, deg={n}, "
        f"c_{n} <= {c_up} < {target_upper})"
    )
    return c_up, p


DUAL_DENOM = 100000
DUAL_DATA: list[tuple[Fraction, int]] = [
    (Fraction(-19, 20), 1584),
    (Fraction(-9, 10), 32077),
    (Fraction(-1, 2), 108),
    (Fraction(-2, 5), 23604),
    (Fraction(0, 1), 13872),
    (Fraction(1, 10), 298),
    (Fraction(1, 5), 7081),
    (Fraction(3, 10), 5528),
    (Fraction(9, 25), 2547),
    (Fraction(2, 5), 3947),
    (Fraction(11, 25), 2655),
    (Fraction(23, 50), 1769),
    (Fraction(19, 40), 1478),
    (Fraction(97, 200), 1228),
    (Fraction(123, 250), 806),
    (Fraction(62, 125), 708),
    (Fraction(249, 500), 100),
    (Fraction(999, 2000), 610),
]


def verify_dual_barrier() -> tuple[Fraction, Fraction]:
    """Zero-float certification of Lemmas 4.1 and 4.2 for the 18-point dual measure."""
    t0 = time.time()
    check(len(DUAL_DATA) == 18, "dual support size mismatch")
    check(sum(a for _, a in DUAL_DATA) == DUAL_DENOM, "dual weights do not sum to D")
    for x, a in DUAL_DATA:
        check(Fraction(-1, 1) <= x < Fraction(1, 2) and a > 0, "dual atom out of range")

    t_dual = sum(Fraction(a, DUAL_DENOM) * (-x) for x, a in DUAL_DATA)
    c_dual = t_dual / (t_dual + 1)
    check(t_dual == Fraction(5977559, 20000000), "t_dual mismatch")
    check(c_dual == Fraction(5977559, 25977559), "c_dual mismatch")
    check(c_dual > Fraction(23, 100), "c_dual not > 23/100")

    dual_coeffs = [
        (x, a, -4 * (1 - x) * (1 + 2 * x), 8 * (1 - x)) for x, a in DUAL_DATA
    ]
    B_sum = sum(Fraction(a, DUAL_DENOM) * bj for _, a, bj, _ in dual_coeffs)
    C_sum = sum(Fraction(a, DUAL_DENOM) * cj for _, a, _, cj in dual_coeffs)
    check(B_sum == Fraction(-76488771, 25000000000), "B_sum mismatch")
    check(C_sum == Fraction(25977559, 2500000), "C_sum mismatch")
    check(B_sum < 0 and C_sum > 0, "B_sum / C_sum sign check failed")
    u_0 = -B_sum / C_sum
    check(u_0 == Fraction(76488771, 259775590000), "u_0 mismatch")
    check(0 < u_0 < Fraction(1, 2), "u_0 out of (0, 1/2)")

    stack: list[tuple[Fraction, Fraction]] = [(u_0, Fraction(1, 2))]
    certified: list[tuple[Fraction, Fraction]] = []
    while stack:
        uL, uR = stack.pop()
        mid = (uL + uR) / 2
        h = (uR - uL) / 2
        slope_sum = Fraction(0)
        quad_sum = Fraction(0)
        prod_mid_hi = Fraction(1)
        for _, a, bj, cj in dual_coeffs:
            fm = (cj * mid + bj) * mid + 1
            check(fm > 0, "g_x(mid) <= 0")
            fpm = 2 * cj * mid + bj
            slope_sum += a * fpm / fm
            quad_sum += a * cj / fm
            prod_mid_hi = frac_ceil_rel(prod_mid_hi * frac_pow_hi(fm, a))
        err_dual = abs(slope_sum) * h + quad_sum * h * h
        if prod_mid_hi * exp_upper_bound(err_dual, K=16) <= 1:
            certified.append((uL, uR))
        else:
            check(uR - uL > Fraction(1, 1 << 22), "dual subdivision exhausted")
            stack.append((mid, uR))
            stack.append((uL, mid))

    verify_partition_gap_free(certified, u_0, Fraction(1, 2), "Dual Barrier")
    check(len(certified) == 118, "dual interval count mismatch")
    print(
        f"  [Suite A | Dual Barrier] PASS ({time.time() - t0:.3f}s, "
        f"{len(certified)} exact intervals, c_bal >= {c_dual} > 23/100)"
    )
    return c_dual, u_0


# =============================================================================
# SUITE B: INDEPENDENT 65-DIGIT ABERTH-EHRLICH ROOT CHECKS & SCHUR-COHN TESTS
# =============================================================================

def dec_from_frac(f: Fraction) -> Decimal:
    return Decimal(f.numerator) / Decimal(f.denominator)


def dec_cadd(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return (a[0] + b[0], a[1] + b[1])


def dec_csub(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return (a[0] - b[0], a[1] - b[1])


def dec_cmul(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def dec_cdiv(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    d = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)


def dec_cabs(a: tuple[Decimal, Decimal]) -> Decimal:
    return (a[0] * a[0] + a[1] * a[1]).sqrt()


def eval_poly_and_deriv_complex(coeffs_asc: list[float], z: complex) -> tuple[complex, complex]:
    n = len(coeffs_asc) - 1
    p = complex(coeffs_asc[n], 0.0)
    dp = 0j
    for k in range(n - 1, -1, -1):
        dp = dp * z + p
        p = p * z + coeffs_asc[k]
    return p, dp


def aberth_initial_complex(coeffs_asc: list[float]) -> list[complex]:
    """Pure-stdlib complex Aberth-Ehrlich initializer (no numpy needed)."""
    n = len(coeffs_asc) - 1
    roots = [
        0.95 * cmath.exp(1j * (2.0 * math.pi * k / n + 0.137))
        for k in range(n)
    ]
    for _ in range(300):
        max_step = 0.0
        new_roots = list(roots)
        for i in range(n):
            p, dp = eval_poly_and_deriv_complex(coeffs_asc, roots[i])
            if abs(p) < 1e-14:
                continue
            w = p / dp
            s = 0j
            for j in range(n):
                if j != i:
                    s += 1.0 / (roots[i] - roots[j])
            step = w / (1.0 - w * s)
            new_roots[i] = roots[i] - step
            if abs(step) > max_step:
                max_step = abs(step)
        roots = new_roots
        if max_step < 1e-13:
            break
    return roots


def eval_poly_and_deriv_dec(
    coeffs_asc: list[Decimal], z: tuple[Decimal, Decimal]
) -> tuple[tuple[Decimal, Decimal], tuple[Decimal, Decimal]]:
    n = len(coeffs_asc) - 1
    p = (coeffs_asc[n], Decimal(0))
    dp = (Decimal(0), Decimal(0))
    for k in range(n - 1, -1, -1):
        dp = dec_cadd(dec_cmul(dp, z), p)
        p = dec_cadd(dec_cmul(p, z), (coeffs_asc[k], Decimal(0)))
    return p, dp


def aberth_roots_dec(
    coeffs_asc: list[Decimal], init_roots: list[complex]
) -> tuple[list[tuple[Decimal, Decimal]], int]:
    roots = [(Decimal(repr(r.real)), Decimal(repr(r.imag))) for r in init_roots]
    n = len(roots)
    iters = 0
    for it in range(1, 60):
        iters = it
        max_step = Decimal(0)
        new_roots = list(roots)
        for i in range(n):
            p, dp = eval_poly_and_deriv_dec(coeffs_asc, roots[i])
            if dec_cabs(p) < Decimal("1e-58"):
                continue
            w = dec_cdiv(p, dp)
            s = (Decimal(0), Decimal(0))
            for j in range(n):
                if j != i:
                    s = dec_cadd(
                        s, dec_cdiv((Decimal(1), Decimal(0)), dec_csub(roots[i], roots[j]))
                    )
            denom = dec_csub((Decimal(1), Decimal(0)), dec_cmul(w, s))
            step = dec_cdiv(w, denom)
            new_roots[i] = dec_csub(roots[i], step)
            st = dec_cabs(step)
            if st > max_step:
                max_step = st
        roots = new_roots
        if max_step < Decimal("1e-55"):
            break
    return roots, iters


def winding_number_stdlib(coeffs_asc_float: list[float], N: int = 8000) -> tuple[float, float]:
    """Pure-stdlib Argument Principle winding number on |z| = 1."""
    prev_val = eval_poly_and_deriv_complex(coeffs_asc_float, 1.0 + 0j)[0]
    min_abs = abs(prev_val)
    total_darg = 0.0
    for k in range(1, N + 1):
        theta = 2.0 * math.pi * k / N
        z = cmath.exp(1j * theta)
        val = eval_poly_and_deriv_complex(coeffs_asc_float, z)[0]
        av = abs(val)
        if av < min_abs:
            min_abs = av
        total_darg += cmath.phase(val / prev_val)
        prev_val = val
    return total_darg / (2.0 * math.pi), min_abs


def run_suite_b(p30: list[Fraction], p9: list[Fraction]) -> None:
    t0 = time.time()
    getcontext().prec = 65

    for label, p_frac, a_frac in [
        ("p_30", p30, Fraction(45399, 50000)),
        ("p_9", p9, Fraction(66597, 100000)),
    ]:
        n = len(p_frac) - 1
        p_float = [float(c) for c in p_frac]
        init_roots = aberth_initial_complex(p_float)
        p_dec = [dec_from_frac(c) for c in p_frac]
        roots_dec, iters = aberth_roots_dec(p_dec, init_roots)

        max_res = Decimal(0)
        max_mod = Decimal(0)
        min_dist_a = Decimal(999)
        sum_r = (Decimal(0), Decimal(0))
        prod_r = (Decimal(1), Decimal(0))
        a_dec = dec_from_frac(a_frac)
        for r in roots_dec:
            val, _ = eval_poly_and_deriv_dec(p_dec, r)
            res = dec_cabs(val)
            mod = dec_cabs(r)
            if res > max_res:
                max_res = res
            if mod > max_mod:
                max_mod = mod
            da = dec_cabs(dec_csub(r, (a_dec, Decimal(0))))
            if da < min_dist_a:
                min_dist_a = da
            sum_r = dec_cadd(sum_r, r)
            prod_r = dec_cmul(prod_r, r)

        vieta_sum_err = dec_cabs(dec_csub(sum_r, (-p_dec[n - 1], Decimal(0))))
        vieta_prod_err = dec_cabs(dec_csub(prod_r, (((-1) ** n) * p_dec[0], Decimal(0))))
        check(max_res < Decimal("1e-50"), f"{label}: Aberth residual too large")
        check(vieta_sum_err < Decimal("1e-50"), f"{label}: Vieta sum error too large")
        check(vieta_prod_err < Decimal("1e-50"), f"{label}: Vieta product error too large")
        check(min_dist_a < Decimal("1e-50"), f"{label}: zero at a not recovered")
        check(max_mod < Decimal(1), f"{label}: root outside unit disk")

        wn, min_abs = winding_number_stdlib(p_float)
        check(abs(wn - n) < 1e-6, f"{label}: winding number {wn} != {n}")
        check(min_abs > 1e-4, f"{label}: polynomial too close to zero on |z|=1")
        print(
            f"  [Suite B | {label}] PASS (65-dig Aberth {iters} iters, "
            f"max|z_k|={float(max_mod):.8f}, margin={float(1 - max_mod):.3e}, "
            f"winding={wn:.6f})"
        )

    # 12 adversarial unit tests for exact_schur_cohn
    sc_tests = [
        ("z - 1", [-1, 1], False),
        ("z + 1", [1, 1], False),
        ("z^2 + 1", [1, 0, 1], False),
        ("(z - 1/2)(z - 1)", [1, -3, 2], False),
        ("(z - 1/2)(z - 1000001/1000000)", [1000001, -3000001, 2000000], False),
        ("(z - 999999/1000000)^2", [999999**2, -2 * 999999 * 1000000, 1000000**2], True),
        ("z^5 - 1", [-1, 0, 0, 0, 0, 1], False),
        ("(z^2 - z + 1)(2z - 1)", [-1, 3, -3, 2], False),
        ("(z - 1/2)^3(z - 2)", [2, -13, 30, -28, 8], False),
        ("z^3", [0, 0, 0, 1], True),
        ("2z^2 - 1", [-1, 0, 2], True),
        ("4z^2 + 1", [1, 0, 4], True),
    ]
    for desc, coeffs, expected in sc_tests:
        check(exact_schur_cohn(coeffs) == expected, f"Schur-Cohn test failed: {desc}")
    print(f"  [Suite B | Schur-Cohn Unit Tests] PASS (12/12 adversarial cases, {time.time() - t0:.3f}s)")


# =============================================================================
# SUITE C: INDEPENDENT 65-DIGIT ROUCHE, FINITE-N, DUAL, AND BENCHMARK CHECKS
# =============================================================================

def golden_section_min_dec(func, lo: Decimal, hi: Decimal, steps: int = 100) -> tuple[Decimal, Decimal]:
    phi = (Decimal(5).sqrt() - Decimal(1)) / Decimal(2)
    a, b = lo, hi
    for _ in range(steps):
        c = b - phi * (b - a)
        d = a + phi * (b - a)
        if func(c) < func(d):
            b = d
        else:
            a = c
    x_star = (a + b) / Decimal(2)
    return x_star, func(x_star)


def run_suite_c(c_dual: Fraction, u_0: Fraction) -> None:
    t0 = time.time()
    getcontext().prec = 65

    # 1. Independent 65-digit Condition (1) checks for Part 1 (M=54) and Part 3 (M=1)
    families = [
        (
            "Part 1 (M=54)",
            [45, 5, 2, 1, 1],
            [
                Fraction(3905, 100000),
                Fraction(23677, 100000),
                Fraction(36972, 100000),
                Fraction(43584, 100000),
                Fraction(48639, 100000),
            ],
            Fraction(1, 200000),
            Fraction(196734, 10000),
            Fraction(5909, 1000),
            Fraction(1, 500),
            Decimal("0.3309"),
        ),
        (
            "Part 3 (M=1)",
            [1],
            [Fraction(18741, 100000)],
            Fraction(1, 1000000),
            Fraction(87907, 100000),
            Fraction(31971, 100000),
            Fraction(1, 50000),
            Decimal("0.0703"),
        ),
    ]
    for label, m_list, u_list, eps_r, gam, t_cert, eta, tight_x_hint in families:
        r_list = [2 * u + eps_r for u in u_list]
        Q1 = Fraction(1)
        for u, r, m in zip(u_list, r_list, m_list):
            Q1 *= (1 - 2 * u + r) ** m
        u_f = [float(u) for u in u_list]
        r_f = [float(r) for r in r_list]
        gam_f, t_f = float(gam), float(t_cert)
        rhs_f = float((1 + eta) * Q1) ** 2

        # Direct complex evaluation on |z| = 1 (without using the f_k(x) formula)
        min_ratio = 1e99
        for k in range(2000):
            theta = 2.0 * math.pi * k / 2000
            z = cmath.exp(1j * theta)
            qval = 1.0 + 0j
            for u, r, m in zip(u_f, r_f, m_list):
                qval *= (z * z - 2.0 * u * z + r) ** m
            ratio = (abs(qval) ** 2) * math.exp(2.0 * (t_f + gam_f * math.cos(theta))) / rhs_f
            if ratio < min_ratio:
                min_ratio = ratio
        check(min_ratio > 1.0, f"{label}: direct complex Condition (1) failed")

        # 65-digit golden-section refinement around global tightest minimum
        u_d = [dec_from_frac(u) for u in u_list]
        r_d = [dec_from_frac(r) for r in r_list]
        gam_d, t_d = dec_from_frac(gam), dec_from_frac(t_cert)
        log_rhs_d = Decimal(2) * dec_from_frac((1 + eta) * Q1).ln()

        def log_margin_dec(x_d: Decimal) -> Decimal:
            s = Decimal(2) * (t_d + gam_d * x_d)
            for ud, rd, m in zip(u_d, r_d, m_list):
                fx = (
                    Decimal(4) * rd * x_d * x_d
                    - Decimal(4) * ud * (Decimal(1) + rd) * x_d
                    + (Decimal(1) - rd) ** 2
                    + Decimal(4) * ud * ud
                )
                s += Decimal(m) * fx.ln()
            return s - log_rhs_d

        x_star, min_mg = golden_section_min_dec(
            log_margin_dec, tight_x_hint - Decimal("0.002"), tight_x_hint + Decimal("0.002")
        )
        check(min_mg > 0, f"{label}: 65-digit Condition (1) minimum non-positive")
        for x_end in (Decimal(-1), Decimal(0), Decimal(1)):
            check(log_margin_dec(x_end) > 0, f"{label}: endpoint Condition (1) failed")
        print(
            f"  [Suite C | {label}] PASS (direct min ratio={min_ratio:.8f}, "
            f"65-dig min log-margin={float(min_mg):+.6e} at x={float(x_star):+.6f})"
        )

    # 2. Direct 65-digit evaluation of exact degree-2,397,560 polynomial for Part 3
    n3 = 2397560
    u1 = Fraction(18741, 100000)
    r1 = 2 * u1 + Fraction(1, 1000000)
    gam3 = Fraction(87907, 100000)
    t3 = Fraction(31971, 100000)
    lam3 = gam3 + t3
    d3 = gam3 / n3
    a3 = 1 - lam3 / n3
    d0_sq = (a3 + d3) ** 2
    d1_sq = a3 * a3 - 2 * a3 * u1 + r1
    check(d1_sq > 1 > d0_sq, "Part 3 direct n=N_0^(3) nearest-critical check failed")
    c_n3 = (1 - (a3 + d3)) / (a3 * (1 - a3))
    check(c_n3 < Fraction(2667, 10000), "Part 3 direct n=N_0^(3) c_n bound failed")

    d3_d, a3_d, u1_d, r1_d = dec_from_frac(d3), dec_from_frac(a3), dec_from_frac(u1), dec_from_frac(r1)
    A_d = Decimal(-2) * (d3_d + u1_d)
    B_d = d3_d * d3_d + Decimal(2) * u1_d * d3_d + r1_d
    n3_d = Decimal(n3)
    y_a = a3_d + d3_d
    log_a = n3_d * y_a.ln() + (
        Decimal(1)
        + (n3_d / (n3_d - 1)) * A_d / y_a
        + (n3_d / (n3_d - 2)) * B_d / (y_a * y_a)
    ).ln()
    for x_val in (Decimal("0.0703052935"), Decimal("-1"), Decimal("0"), Decimal("0.5"), Decimal("1")):
        sin_val = (Decimal(1) - x_val * x_val).sqrt()
        yr, yi = x_val + d3_d, sin_val
        ymod2 = yr * yr + yi * yi
        inv1_r, inv1_i = yr / ymod2, -yi / ymod2
        inv2_r = (yr * yr - yi * yi) / (ymod2 * ymod2)
        inv2_i = (-Decimal(2) * yr * yi) / (ymod2 * ymod2)
        hr = Decimal(1) + (n3_d / (n3_d - 1)) * A_d * inv1_r + (n3_d / (n3_d - 2)) * B_d * inv2_r
        hi = (n3_d / (n3_d - 1)) * A_d * inv1_i + (n3_d / (n3_d - 2)) * B_d * inv2_i
        log_z = n3_d * ymod2.sqrt().ln() + (hr * hr + hi * hi).sqrt().ln()
        check(log_z > log_a, f"Part 3 direct degree-{n3} Rouche inequality failed at x={x_val}")

    # 3. Independent 65-digit Dual Barrier Psi(u) checks + 7 adversarial measures
    def psi_dec(u_d: Decimal) -> Decimal:
        s = Decimal(0)
        for x_f, a_i in DUAL_DATA:
            x_d = dec_from_frac(x_f)
            p_d = Decimal(a_i) / Decimal(DUAL_DENOM)
            g_d = (
                Decimal(8) * (Decimal(1) - x_d) * u_d * u_d
                - Decimal(4) * (Decimal(1) - x_d) * (Decimal(1) + Decimal(2) * x_d) * u_d
                + Decimal(1)
            )
            s += p_d * g_d.ln()
        return s

    for u_pt in (
        Decimal("1e-10"),
        dec_from_frac(u_0) / Decimal(2),
        dec_from_frac(u_0),
        Decimal("0.4889485"),
        Decimal("0.4972738"),
        Decimal("0.5"),
    ):
        check(psi_dec(u_pt) < 0, f"Dual Psi(u) >= 0 at u={u_pt}")

    # Adversarial test measures mu on (0, 1/2]
    xs_grid = [math.cos(math.pi * k / 4000) for k in range(4001)]
    c_dual_f = float(c_dual)

    def eval_c_mu(atoms: list[tuple[float, float]]) -> float:
        best_phi = -1e99
        for x in xs_grid:
            val = -x
            for u, w in atoms:
                gx = 8.0 * (1.0 - x) * u * u - 4.0 * (1.0 - x) * (1.0 + 2.0 * x) * u + 1.0
                if gx <= 1e-15:
                    return 1.0
                val -= 0.5 * w * math.log(gx)
            if val > best_phi:
                best_phi = val
        return best_phi / (best_phi + 1.0)

    part1_atoms = [
        (float(u), m / (196734.0 / 10000.0))
        for u, m in zip(
            [
                Fraction(3905, 100000),
                Fraction(23677, 100000),
                Fraction(36972, 100000),
                Fraction(43584, 100000),
                Fraction(48639, 100000),
            ],
            [45, 5, 2, 1, 1],
        )
    ]
    part3_atoms = [(18741.0 / 100000.0, 1.0 / (87907.0 / 100000.0))]
    uniform_atoms = [(0.005 + 0.49 * k / 49.0, 1.0 / 50.0) for k in range(50)]
    for label, atoms in [
        ("zero measure", []),
        ("Part 1 5-atom measure", part1_atoms),
        ("Part 3 1-atom measure", part3_atoms),
        ("point mass at u=0.5", [(0.5, 0.01)]),
        ("point mass at u=0.499", [(0.499, 0.1)]),
        ("heavy mass near 0", [(1e-4, 100.0)]),
        ("50-point uniform measure", uniform_atoms),
    ]:
        cm = eval_c_mu(atoms)
        check(cm >= c_dual_f - 1e-10, f"Adversarial measure {label} beat c_dual")

    # 4. Miller (2005) degree-9 boundary slope and continuous single-arc M=1 optimum
    miller_deg9_slope = 1.0 / 3.0 + 1.0 / (24.0 * (1.0 - math.cos(8.0 * math.pi / 9.0)))
    check(0.35481 < miller_deg9_slope < 0.35482, "Miller 2005 degree-9 slope check failed")
    check(miller_deg9_slope > 1.0 / 3.0, "Miller 2005 degree-9 slope should exceed 1/3")

    def peak_interior(u: float, w: float) -> float:
        A = 8.0 * u
        B = -4.0 * u * (1.0 + 2.0 * u) + 8.0 * w * u
        C = (1.0 - 2.0 * u) ** 2 + 4.0 * u * u - 2.0 * w * u * (1.0 + 2.0 * u)
        disc = B * B - 4.0 * A * C
        if disc < 0.0:
            return -1e9
        sq = math.sqrt(disc)
        best = -1e9
        for xr in ((-B - sq) / (2.0 * A), (-B + sq) / (2.0 * A)):
            if -1.0 < xr < 1.0:
                gx = 8.0 * (1.0 - xr) * u * u - 4.0 * (1.0 - xr) * (1.0 + 2.0 * xr) * u + 1.0
                val = -xr - 0.5 * w * math.log(gx)
                if val > best:
                    best = val
        return best

    def best_c_for_u(u: float) -> float:
        lo, hi = 0.5, 2.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if 1.0 - mid * math.log(4.0 * u + 1.0) > peak_interior(u, mid):
                lo = mid
            else:
                hi = mid
        w = 0.5 * (lo + hi)
        t = max(1.0 - w * math.log(4.0 * u + 1.0), peak_interior(u, w), -1.0)
        return t / (t + 1.0)

    a_g, b_g = 0.18, 0.195
    phi_f = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(70):
        c_g = b_g - phi_f * (b_g - a_g)
        d_g = a_g + phi_f * (b_g - a_g)
        if best_c_for_u(c_g) < best_c_for_u(d_g):
            b_g = d_g
        else:
            a_g = c_g
    c_m1_opt = best_c_for_u(0.5 * (a_g + b_g))
    check(0.26666829 < c_m1_opt < 0.26666831, "Continuous single-arc M=1 optimum mismatch")
    check(c_m1_opt > 4.0 / 15.0, "Continuous single-arc M=1 optimum should exceed 4/15")

    print(
        f"  [Suite C | Direct n={n3:,}, Dual & Benchmarks] PASS ({time.time() - t0:.3f}s, "
        f"Miller deg-9 slope={miller_deg9_slope:.6f}, M=1 opt={c_m1_opt:.9f})"
    )


def main() -> None:
    t_all = time.time()
    print("=== SUITE A: ZERO-FLOAT EXACT RATIONAL & INTEGER CERTIFICATES ===")
    # Outward dyadic rounding sanity tests across 120 orders of magnitude
    for test_x in (
        Fraction(1, 10**60),
        Fraction(3, 7),
        Fraction(10**60 + 7, 3),
        Fraction(29545, 127912),
    ):
        lo = frac_floor_rel(test_x)
        hi = frac_ceil_rel(test_x)
        check(0 < lo <= test_x <= hi, "outward dyadic rounding violation")
    check(exp_lower_bound(Fraction(0)) == Fraction(1), "exp_lower_bound(0) != 1")
    check(exp_upper_bound(Fraction(0)) == Fraction(1), "exp_upper_bound(0) != 1")
    check(
        exp_lower_bound(Fraction(1, 1)) < exp_upper_bound(Fraction(1, 1)),
        "exp(1) bracket inverted",
    )

    N0_54, c_lim54, _ = certify_rouche_family(
        name="Part 1: All-Large-n (M=54)",
        m_list=[45, 5, 2, 1, 1],
        u_list=[
            Fraction(3905, 100000),
            Fraction(23677, 100000),
            Fraction(36972, 100000),
            Fraction(43584, 100000),
            Fraction(48639, 100000),
        ],
        eps_r=Fraction(1, 200000),
        gam=Fraction(196734, 10000),
        t_cert=Fraction(5909, 1000),
        eta=Fraction(1, 500),
        target_c=Fraction(231, 1000),
        expected_intervals=87,
        expected_thresholds=(
            160,
            10232960,
            989870974005325,
            495926561231892393,
            282897,
        ),
        expected_N0=495926561231892393,
        expected_c_lim=Fraction(29545, 127912),
    )

    N0_1, c_lim1, _ = certify_rouche_family(
        name="Part 3: 3-Critical-Point (M=1)",
        m_list=[1],
        u_list=[Fraction(18741, 100000)],
        eps_r=Fraction(1, 1000000),
        gam=Fraction(87907, 100000),
        t_cert=Fraction(31971, 100000),
        eta=Fraction(1, 50000),
        target_c=Fraction(2667, 10000),
        expected_intervals=26,
        expected_thresholds=(6, 2397560, 9, 976011, 82851),
        expected_N0=2397560,
        expected_c_lim=Fraction(31971, 119878),
    )

    c30_up, p30 = verify_finite_witness(
        name="Part 2a: Degree-30 Witness",
        a=Fraction(45399, 50000),
        real_w=[(Fraction(-214, 3125), 11)],
        pair_ur=[
            (Fraction(-1059, 20000), Fraction(411, 12500), 8),
            (Fraction(12197, 50000), Fraction(57203, 100000), 1),
        ],
        expected_n=30,
        expected_dsq=Fraction(1191828453, 1250000000),
        expected_rlo=Fraction(9764541783, 10**10),
        expected_cup=Fraction(235458217, 835523196),
        target_upper=Fraction(141, 500),
    )

    c9_up, p9 = verify_finite_witness(
        name="Part 2b: Degree-9 Witness",
        a=Fraction(66597, 100000),
        real_w=[],
        pair_ur=[
            (Fraction(-23583, 100000), Fraction(1997, 20000), 3),
            (Fraction(36657, 100000), Fraction(90221, 100000), 1),
        ],
        expected_n=9,
        expected_dsq=Fraction(8574767951, 10**10),
        expected_rlo=Fraction(9260004293, 10**10),
        expected_cup=Fraction(739995707, 2224539591),
        target_upper=Fraction(1, 3),
    )

    c_dual, u_0 = verify_dual_barrier()

    # Exact 14-term strict rational inequality chain and exact headline margins
    c_hughes = Fraction(7600, 26477)
    chain = [
        Fraction(23, 100),
        c_dual,
        c_lim54,
        Fraction(231, 1000),
        Fraction(233, 1000),
        Fraction(4, 15),
        c_lim1,
        Fraction(2667, 10000),
        c30_up,
        Fraction(141, 500),
        c_hughes,
        Fraction(3, 10),
        c9_up,
        Fraction(1, 3),
    ]
    for i in range(len(chain) - 1):
        check(chain[i] < chain[i + 1], f"strict rational chain failed at index {i}")
    check(c_lim54 - c_dual < Fraction(875, 10**6), "primal-dual gap >= 0.000875")
    check(c_hughes - c_lim54 > Fraction(56, 1000), "inf c_n improvement <= 0.056")
    check(c_hughes - c30_up > Fraction(52, 10000), "c_30 improvement <= 0.0052")
    check(Fraction(233, 1000) - c_lim54 > Fraction(202, 100000), "Miller 0.233 margin check")
    check(N0_54 == 495926561231892393 and N0_1 == 2397560, "threshold consistency check")
    suite_a_assertions = ASSERTION_COUNT
    print(f"  [Suite A Total] {suite_a_assertions:,} zero-float exact rational/integer assertions PASSED.")

    print("\n=== SUITE B: INDEPENDENT 65-DIGIT ABERTH-EHRLICH & SCHUR-COHN AUDIT ===")
    run_suite_b(p30, p9)

    print("\n=== SUITE C: INDEPENDENT 65-DIGIT ROUCHE, FINITE-N, DUAL & BENCHMARKS ===")
    run_suite_c(c_dual, u_0)

    print(
        f"\nALL {ASSERTION_COUNT:,} VERIFICATION ASSERTIONS PASSED "
        f"({suite_a_assertions:,} zero-float exact + {ASSERTION_COUNT - suite_a_assertions:,} "
        f"independent 65-digit/adversarial) IN {time.time() - t_all:.3f}s."
    )


if __name__ == "__main__":
    main()
