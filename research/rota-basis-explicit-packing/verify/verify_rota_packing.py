#!/usr/bin/env python3
"""
Standalone clean-room exact verifier for:
  "Explicit All-Rank Packing Bounds for Rota's Basis Conjecture
   via Exponential-Potential Konig-Bucket Transfer"

Uses only the Python standard library (fractions.Fraction, itertools, random,
exact arbitrary-precision integers). No floating-point arithmetic enters any
mathematical assertion.

Modules:
  1. Exact algebraic identities and rational interval certification (Parts 1-3)
  2. Lemma 7 exhaustive check (3,540 pairs), optimal Part 4 table, and baselines
  3. Non-representable, graphic, regular, coloop, rational, and binary matroids
  4. Engineered live depth-2 cascades and live Lemma 5 swap + Lemma 6 transfer
  5. Sharpness in Q^5, signed Latin squares, and repaired U_1 = I_5 witness
"""

from fractions import Fraction
import itertools
import random

CHECKS = 0


def check(cond: bool, msg: str = "Assertion failed") -> None:
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


# ==============================================================================
# EXACT RATIONAL INTERVAL ARITHMETIC (ZERO FLOATS)
# ==============================================================================

def ln_rational_bounds(x: Fraction, terms: int = 25):
    """Provable rational bounds (lo, hi) with lo < ln(x) < hi for rational x > 1."""
    check(x > 1, "ln_rational_bounds requires x > 1")

    def ln_near_one(r: Fraction, t_count: int):
        if r == 1:
            return Fraction(0), Fraction(0)
        u = (r - 1) / (r + 1)
        check(0 < u <= Fraction(1, 3), "Range reduction failed")
        s = Fraction(0)
        u_pow = u
        u2 = u * u
        for m in range(t_count):
            s += u_pow / (2 * m + 1)
            u_pow *= u2
        rem_hi = (u_pow / (2 * t_count + 1)) / (1 - u2)
        return 2 * s, 2 * (s + rem_hi)

    ln2_lo, ln2_hi = ln_near_one(Fraction(2), terms)
    k = 0
    r = x
    while r >= 2:
        r /= 2
        k += 1
    r_lo, r_hi = ln_near_one(r, terms)
    return k * ln2_lo + r_lo, k * ln2_hi + r_hi


def fourth_root_rational_bounds(x: Fraction, prec_bits: int = 80):
    """Exact rational bounds (lo, hi) with lo <= x^(1/4) < hi via integer bisection."""
    check(x > 0, "fourth_root_rational_bounds requires x > 0")
    scale = 1 << prec_bits
    target = x.numerator * (scale ** 4)
    den = x.denominator
    lo, hi = 0, 1
    while (hi ** 4) * den <= target:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** 4) * den <= target:
            lo = mid
        else:
            hi = mid
    return Fraction(lo, scale), Fraction(hi, scale)


def isqrt_ceil_minus_one(n: int) -> int:
    """Exact integer evaluation of ceil(sqrt(n) - 1) without floats."""
    # ceil(sqrt(n) - 1) = ceil(sqrt(n)) - 1.
    # For n >= 1, let r = floor(sqrt(n)); ceil(sqrt(n)) = r if r*r == n else r + 1.
    lo, hi = 0, n
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    c_sqrt = lo if lo * lo == n else lo + 1
    return c_sqrt - 1


def ceil_ln_int(n: int) -> int:
    """Exact integer evaluation of ceil(ln(n)) for integer n >= 2 without floats."""
    lo, hi = ln_rational_bounds(Fraction(n), 25)
    # Since e^k is transcendental for integer k >= 1, lo and hi bracket the same integer.
    c_lo = lo.numerator // lo.denominator + (1 if lo.numerator % lo.denominator else 0)
    c_hi = hi.numerator // hi.denominator + (1 if hi.numerator % hi.denominator else 0)
    check(c_lo == c_hi, f"Ambiguous ceil(ln({n}))")
    return c_lo


# ==============================================================================
# MODULE 1: ALGEBRAIC IDENTITIES & ANALYTIC RATIONAL CERTIFICATION (PARTS 1-3)
# ==============================================================================

def run_module_1():
    # 1A. Part 1 polynomial identities for Delta_2(f, g)
    for f in range(-4, 20):
        for g in range(-4, 20):
            lhs = (2 * f + 3 * g - 3) * (g ** 2) - (f - 2) * (2 * f + g) * (f + 2 * g - 2)
            rhs = (
                3 * (g ** 3) + (g ** 2) - 5 * (f ** 2) * g - 2 * (f ** 3)
                + 8 * (f ** 2) + 12 * f * g - 8 * f - 4 * g
            )
            check(lhs == rhs, f"Delta_2 mismatch at f={f}, g={g}")
            if g == 2 * f - 3:
                dg = 9 * (g ** 2) + 2 * g - 5 * (f ** 2) + 12 * f - 4
                check(dg == 31 * (f ** 2) - 92 * f + 71, "dDelta_2/dg expansion mismatch")
                check(dg == 31 * ((f - 3) ** 2) + 94 * (f - 3) + 74, "dDelta_2/dg shifted form mismatch")
                check(lhs == 12 * (f ** 3) - 57 * (f ** 2) + 98 * f - 60, "Boundary Delta_2 mismatch")
                check(
                    lhs == 12 * ((f - 3) ** 3) + 51 * ((f - 3) ** 2) + 80 * (f - 3) + 45,
                    "Boundary Delta_2 shifted form mismatch",
                )

    # 1B. Part 2 Claim 2.1 exact cascade identity
    for f in range(2, 26):
        for r in range(3):
            for l in range(1, f):
                lhs = (3 * l + 2) * (2 * f + r - l) - (l * (3 * f + r) - 1)
                mid = (3 * l + 4) * f - 3 * (l ** 2) - 2 * l + 1 + (2 * l + 2) * r
                rhs_no_r = (3 * l + 4) * (f - l - 1) + 5 * l + 5
                check(lhs == mid, "Claim 2.1 mid mismatch")
                check(mid - (2 * l + 2) * r == rhs_no_r, "Claim 2.1 rhs mismatch")

    # 1C. Concave endpoint checks for Regime II (2 <= n <= 26 and 27 <= n <= 1800)
    ln2_lo, _ = ln_rational_bounds(Fraction(2), 25)
    ln26_lo, _ = ln_rational_bounds(Fraction(26), 25)
    ln27_lo, _ = ln_rational_bounds(Fraction(27), 25)
    ln1800_lo, ln1800_hi = ln_rational_bounds(Fraction(1800), 25)

    check(Fraction(81 * 2, 4096) < ln2_lo, "h_1(2) <= 0")
    check(Fraction(81 * 26, 4096) < ln26_lo, "h_1(26) <= 0")
    check(Fraction((27 + 10) ** 4, 256 * (27 ** 3)) < ln27_lo, "h_2(27) <= 0")
    check(Fraction((1800 + 10) ** 4, 256 * (1800 ** 3)) < ln1800_lo, "h_2(1800) <= 0")

    # 1D. Regime I monotonic certification at n_0 = 1800 for ALL n >= 1800
    ag_lo, ag_hi = fourth_root_rational_bounds(Fraction(3, 8))
    c0_lo, c0_hi = fourth_root_rational_bounds(Fraction(2, 27))
    n0 = Fraction(1800)
    n0_34_lo, n0_34_hi = fourth_root_rational_bounds(n0 ** 3)
    ln1800_14_lo, _ = fourth_root_rational_bounds(ln1800_lo)
    _, ln1800_14_hi = fourth_root_rational_bounds(ln1800_hi)
    S_lo = n0_34_lo * ln1800_14_lo
    S_hi = n0_34_hi * ln1800_14_hi
    g0_lo = ag_lo * S_lo
    g0_hi = ag_hi * S_hi

    check(g0_lo > Fraction(35781, 100), "g0(1800) bound failed")
    check(g0_hi / n0 < Fraction(1988, 10000), "u(1800) bound failed")
    check(g0_hi + 2 < 1800 - 4, "f(1800) feasibility failed")
    check(2 * g0_lo * g0_lo >= 1800 + (g0_hi + 2), "2g^2 >= n+g failed at n=1800")
    # Exact fourth-power identity: (1/(16 a_g^3))^4 = (a_g/6)^4 = (c_0/4)^4
    check(Fraction(8 ** 3, (16 ** 4) * (3 ** 3)) == Fraction(1, 256) * Fraction(2, 27), "a_g/c_0 identity failed")
    check(Fraction(3, 8 * (6 ** 4)) == Fraction(2, 27 * (4 ** 4)), "a_g/6 == c_0/4 identity failed")

    ln_ln1800_lo, _ = ln_rational_bounds(ln1800_lo, 25)
    _, ln_83_hi = ln_rational_bounds(Fraction(8, 3), 25)
    eta_hi = Fraction(1) - Fraction(1, 4) * ln_ln1800_lo + Fraction(1, 4) * ln_83_hi + Fraction(1) / g0_lo
    B1_hi = Fraction(1) + 4 * eta_hi / ln1800_lo + 4 * g0_hi / (n0 * ln1800_lo)
    u_hi = g0_hi / n0
    B2_hi = Fraction(1) + u_hi + 2 * u_hi * u_hi
    C_hi_exact = c0_hi + Fraction(1) / S_lo + Fraction(1, 4) * c0_hi * (B1_hi * B2_hi - 1)
    C2_hi = ln1800_hi * (C_hi_exact - c0_lo)

    check(eta_hi < Fraction(744426, 1000000), "eta(1800) upper bound failed")
    check(B1_hi < Fraction(1503347, 1000000), "B1(1800) upper bound failed")
    check(B2_hi < Fraction(1277823, 1000000), "B2(1800) upper bound failed")
    check(C_hi_exact < Fraction(644004, 1000000) < Fraction(2, 3), "C_hi(1800) < 2/3 failed")
    check(C2_hi < Fraction(916768, 1000000) < Fraction(1), "C2(1800) < 1 failed")

    # 1E. Exhaustive exact rational check for ALL 2 <= n <= 1800
    first_fail_c2_one = None
    max_req_lo = Fraction(-100)
    max_req_hi = Fraction(-100)
    max_req_n = None
    for n in range(2, 1801):
        base = max((n + 3) // 4, n // 3 - 1)
        gap = Fraction(n, 2) - base
        if gap > 0:
            ln_lo, ln_hi = ln_rational_bounds(Fraction(n), 15)
            check(gap ** 4 < Fraction(16, 81) * (n ** 3) * ln_lo, f"C=2/3 failed at n={n}")
            n34_lo, n34_hi = fourth_root_rational_bounds(Fraction(n ** 3))
            ln14_lo, ln14_hi = fourth_root_rational_bounds(ln_lo)
            _, ln14_hi2 = fourth_root_rational_bounds(ln_hi)
            ln34_lo, _ = fourth_root_rational_bounds(ln_lo ** 3)
            _, ln34_hi = fourth_root_rational_bounds(ln_hi ** 3)
            # Certify C_2 = 11/10 holds for ALL 2 <= n <= 1800
            check(
                gap <= n34_lo * (c0_lo * ln14_lo + Fraction(11, 10) / ln34_hi),
                f"Two-term C2=11/10 failed at n={n}",
            )
            # Track exact interval for required C_2(n) = (gap - c0 * n^(3/4) * ln(n)^(1/4)) / (n^(3/4) * ln(n)^(-3/4))
            num_lo = gap - c0_hi * n34_hi * ln14_hi2
            num_hi = gap - c0_lo * n34_lo * ln14_lo
            if num_lo > 0:
                req_lo = (num_lo * ln34_lo) / n34_hi
                req_hi = (num_hi * ln34_hi) / n34_lo
                if req_lo > 1 and first_fail_c2_one is None:
                    first_fail_c2_one = n
                if req_lo > max_req_lo:
                    max_req_lo, max_req_hi, max_req_n = req_lo, req_hi, n
            else:
                if num_hi > 0:
                    req_hi = (num_hi * ln34_hi) / n34_lo
                    check(req_hi < 1, f"Ambiguous C2=1 crossing at n={n}")

    check(first_fail_c2_one == 1748, f"Expected first C2=1 failure at 1748, got {first_fail_c2_one}")
    check(max_req_n == 1799, f"Expected max required C2 at 1799, got {max_req_n}")
    check(Fraction(10340, 10000) < max_req_lo < max_req_hi < Fraction(10341, 10000), "Max C2 range mismatch")
    print(
        f"[PASS-M1] Parts 1-3 exact algebra & rational intervals verified "
        f"(C_hi(1800) < 0.644004 < 2/3, C_2(1800) < 0.916768 < 1, "
        f"first C_2=1 failure n={first_fail_c2_one}, max C_2 at n={max_req_n})."
    )


# ==============================================================================
# MODULE 2: LEMMA 7, OPTIMAL PART 4 BENCHMARKS & BASELINE COMPARISONS
# ==============================================================================

def cascade_E_ok(n: int, f: int, E: int) -> bool:
    if f <= 1:
        return True
    Q = E * (n - f + 1)
    if Q > (f - 1) * n:
        return True
    for l in range(1, f):
        q = (Q + (f - l) - 1) // (f - l)
        if q > n:
            return True
        if n - f - l <= 0:
            return False
        prod = q * (n - f - l)
        if prod > (f - 1) * n - E:
            return True
        Q = prod - (l * n - E)
        if Q > (f - l - 1) * n:
            return True
        if Q <= 0:
            return False
    return False


def cascade_D_ok(n: int, f: int, D: int) -> bool:
    if f <= 1:
        return True
    if D > n:
        return True
    if n - f - 1 <= 0:
        return False
    prod = D * (n - f - 1)
    if prod > (f - 1) * n - 1:
        return True
    Q = prod - (n - 1)
    if Q > (f - 2) * n:
        return True
    if Q <= 0:
        return False
    for l in range(2, f):
        q = (Q + (f - l) - 1) // (f - l)
        if q > n:
            return True
        if n - f - l <= 0:
            return False
        prod = q * (n - f - l)
        if prod > (f - 1) * n - 1:
            return True
        Q = prod - (l * n - 1)
        if Q > (f - l - 1) * n:
            return True
        if Q <= 0:
            return False
    return False


def min_cascade_param(fn, n: int, f: int):
    if fn(n, f, 1):
        return 1
    hi = 2
    while hi < n and not fn(n, f, hi):
        hi *= 2
    hi = min(hi, n)
    if not fn(n, f, hi):
        return None
    lo = hi // 2 + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if fn(n, f, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def part4_bound(n: int, f: int):
    Ec = min_cascade_param(cascade_E_ok, n, f)
    Dc = min_cascade_param(cascade_D_ok, n, f)
    if Ec is None or Dc is None:
        return None
    a, tot, K = 1, 0, 0
    while a < Ec:
        b = min(Ec - 1, (a * (n - f + 1) - 1) // f)
        if b < a:
            return None
        check(b * f < a * (n - f + 1), "Bucket condition violated")
        tot += (f * b * (Dc - 1)) // (a * (n - f + 1))
        a = b + 1
        K += 1
    return f - tot, Ec, Dc, K


def count_buckets(n: int, f: int, E_bound: int) -> int:
    a, K = 1, 0
    while a < E_bound:
        b = min(E_bound - 1, (a * (n - f + 1) - 1) // f)
        check(b >= a and b * f < a * (n - f + 1), "Bucket progression failed")
        a = b + 1
        K += 1
    return K


def run_module_2():
    # 2A. Exhaustive Lemma 7(1)-(3) across ALL 3,540 valid pairs (3 <= n <= 120)
    pairs = 0
    for n in range(3, 121):
        for f in range(1, (n - 1) // 2 + 1):
            g = n - 2 * f
            check(g >= 1, "g < 1")
            E_star = (f * n + g * g - 1) // (g * g)
            num_D = (n - 1) * g * g + f * n * (2 * n - 3 * f)
            den_D = g * g * (n - f - 1)
            D_star = (num_D + den_D - 1) // den_D
            Ec = min_cascade_param(cascade_E_ok, n, f)
            Dc = min_cascade_param(cascade_D_ok, n, f)
            check(Ec is not None and Dc is not None, f"Missing Ec/Dc at ({n}, {f})")
            check(Ec <= E_star and Dc <= D_star and D_star >= 2, f"Lemma 7(1) failed at ({n}, {f})")
            # Verify monotonicity of cascade predicates
            for d_off in range(1, 4):
                if Ec + d_off <= n:
                    check(cascade_E_ok(n, f, Ec + d_off), "cascade_E_ok not monotone")
                if Dc + d_off <= n:
                    check(cascade_D_ok(n, f, Dc + d_off), "cascade_D_ok not monotone")
            if g >= 2 and 2 * g * g >= n + g:
                check(
                    D_star - 2 < Fraction(n * n, 2 * g * g) + Fraction(n, 2 * g) + 1,
                    f"Lemma 7(2) failed at ({n}, {f})",
                )
            K = count_buckets(n, f, E_star)
            arg = Fraction(n * (g + 1), g * g)
            ln_arg_lo, _ = ln_rational_bounds(arg, 15)
            check(
                Fraction(K) < Fraction(n, 2 * g) * (1 + ln_arg_lo) + Fraction(1, 2),
                f"Lemma 7(3) failed at ({n}, {f})",
            )
            pairs += 1
    check(pairs == 3540, f"Expected 3540 pairs, got {pairs}")

    # 2B. Boundary f = n/2 check for even n = 2..40
    for n in range(2, 42, 2):
        res = part4_bound(n, n // 2)
        if res is not None:
            val, Ec, Dc, _ = res
            check(Ec >= 1 and Dc >= 1 and val <= n // 2, "Even boundary f=n/2 invalid")

    # 2C. Optimal Part 4 benchmark table (including exact improved n = 10^4, 10^5, 10^6 rows)
    # Columns: (n, f_opt, Part4, Part1, Part2, Part3_1term, Part3_2term, GW, DG, BKPS10)
    optimal_benchmarks = [
        (5, 2, 2, 2, 0, 0, -2, 2, 0, 0),
        (9, 3, 3, 3, 2, 1, -1, 2, 0, 0),
        (24, 8, 7, 6, 7, 3, 0, 4, 1, 2),
        (50, 16, 15, 13, 15, 8, 4, 7, 2, 5),
        (100, 33, 32, 25, 32, 20, 15, 9, 3, 10),
        (500, 182, 174, 125, 165, 139, 134, 22, 11, 50),
        (1000, 400, 364, 250, 332, 308, 304, 31, 23, 100),
        (10000, 4286, 4141, 2500, 3332, 3839, 3903, 99, 166, 1000),
        (100000, 46154, 44731, 25000, 33332, 43095, 43697, 316, 1388, 10000),
        (1000000, 476190, 468540, 250000, 333332, 459356, 463782, 999, 11904, 100000),
    ]
    c0_lo, c0_hi = fourth_root_rational_bounds(Fraction(2, 27))

    def ceil_frac(q: Fraction) -> int:
        # Exact ceiling of a rational number q = a / b (b > 0)
        return -((-q.numerator) // q.denominator)

    for n, f_opt, exp_p4, exp_p1, exp_p2, exp_p3_1, exp_p3_2, exp_gw, exp_dg, exp_bkps in optimal_benchmarks:
        res = part4_bound(n, f_opt)
        check(res is not None, f"Part 4 returned None at n={n}, f={f_opt}")
        val, Ec, Dc, K = res
        check(val == exp_p4, f"Part 4 mismatch at n={n}: got {val}, expected {exp_p4}")
        check((n + 3) // 4 == exp_p1, f"Part 1 mismatch at n={n}")
        check(n // 3 - 1 == exp_p2, f"Part 2 mismatch at n={n}")
        check(isqrt_ceil_minus_one(n) == exp_gw, f"GW mismatch at n={n}")
        check(n // (6 * ceil_ln_int(n)) == exp_dg, f"DG mismatch at n={n}")
        check(n // 10 == exp_bkps, f"BKPS10 mismatch at n={n}")
        check(val >= max(exp_p1, exp_p2), f"Part 4 below Parts 1-2 at n={n}")
        # Exact rational interval certification of Part 3 ceiling integers
        ln_lo, ln_hi = ln_rational_bounds(Fraction(n), 25)
        n34_lo, n34_hi = fourth_root_rational_bounds(Fraction(n ** 3))
        ln14_lo, _ = fourth_root_rational_bounds(ln_lo)
        _, ln14_hi = fourth_root_rational_bounds(ln_hi)
        t1_lo = Fraction(n, 2) - Fraction(2, 3) * n34_hi * ln14_hi
        t1_hi = Fraction(n, 2) - Fraction(2, 3) * n34_lo * ln14_lo
        check(ceil_frac(t1_lo) == exp_p3_1 and ceil_frac(t1_hi) == exp_p3_1, f"Part 3 1-term mismatch at n={n}")
        c2 = Fraction(1) if n >= 1800 else Fraction(11, 10)
        ln34_lo, _ = fourth_root_rational_bounds(ln_lo ** 3)
        _, ln34_hi = fourth_root_rational_bounds(ln_hi ** 3)
        t2_lo = Fraction(n, 2) - c0_hi * n34_hi * ln14_hi - c2 * n34_hi / ln34_lo
        t2_hi = Fraction(n, 2) - c0_lo * n34_lo * ln14_lo - c2 * n34_lo / ln34_hi
        check(ceil_frac(t2_lo) == exp_p3_2 and ceil_frac(t2_hi) == exp_p3_2, f"Part 3 2-term mismatch at n={n}")
        # Verify global optimality for n <= 1000 and local optimality window for large n
        if n <= 1000:
            best_v = max(
                (part4_bound(n, f)[0] for f in range(1, n // 2 + 1) if part4_bound(n, f) is not None)
            )
            check(best_v == exp_p4, f"Non-optimal f at n={n}: got {best_v} vs {exp_p4}")
        else:
            for df in range(-25, 26):
                r2 = part4_bound(n, f_opt + df)
                if r2 is not None:
                    check(r2[0] <= exp_p4, f"Better f found near {f_opt} at n={n}")

    # 2D. Exact baseline comparisons (Geelen-Webb, Dong-Geelen, BKPS Remark 2.13)
    gw_ties = []
    for n in range(5, 201):
        p1 = (n + 3) // 4
        p2 = n // 3 - 1
        ours = max(p1, p2)
        gw = isqrt_ceil_minus_one(n)
        dg = n // (6 * ceil_ln_int(n))
        bkps10 = n // 10
        check(ours >= gw, f"Below Geelen-Webb at n={n}")
        check(ours > dg, f"Not strictly above Dong-Geelen at n={n}")
        check(ours > bkps10, f"Not strictly above BKPS Remark 2.13 (n/10) at n={n}")
        if ours == gw:
            gw_ties.append(n)
        if n == 9 or n >= 13:
            check(ours > gw, f"Expected strict win over Geelen-Webb at n={n}")
    check(gw_ties == [5, 6, 7, 8, 10, 11, 12], f"Unexpected Geelen-Webb tie set: {gw_ties}")

    # Verify BKPS Remark 2.13 unmodified recurrence works for ALL 10 <= n <= 200 at f = floor(n/10)
    for n in range(10, 201):
        f = n // 10
        Q = Fraction(n - f)
        for l in range(1, f):
            Q = Q * Fraction(n - f - l, f - l) - (l + 1) * n
            check(Q > 0, f"BKPS unmodified recurrence failed at n={n}, l={l}")
        check(Q > 0, f"BKPS unmodified failed at n={n}")

    print(
        f"[PASS-M2] Lemma 7 (all {pairs} pairs), 10 optimal Part 4 table rows "
        f"(incl. 10^4->4141, 10^5->44731, 10^6->468540), and baseline comparisons verified."
    )


# ==============================================================================
# MODULE 3 & 4: EXACT MATROID ORACLES & LIVE LEMMAS 1-6 AUDIT ENGINE
# ==============================================================================

class BaseMatroid:
    def rank(self, subset) -> int:
        raise NotImplementedError

    def is_independent(self, subset) -> bool:
        s = set(subset)
        return len(s) == len(subset) and self.rank(s) == len(s)

    def in_span(self, subset, elem) -> bool:
        s = set(subset)
        r = self.rank(s)
        return self.rank(s | {elem}) == r


class SparsePavingMatroid(BaseMatroid):
    def __init__(self, m: int, r: int, circuit_hyperplanes):
        self.m = m
        self.r = r
        self.ch = {frozenset(h) for h in circuit_hyperplanes}
        ch_list = list(self.ch)
        for i, h1 in enumerate(ch_list):
            check(len(h1) == r, "Circuit-hyperplane size != r")
            for h2 in ch_list[i + 1:]:
                check(len(h1 & h2) <= r - 2, "Sparse paving overlap violated")

    def rank(self, subset) -> int:
        s = frozenset(subset)
        k = len(s)
        if k < self.r:
            return k
        if k == self.r:
            return self.r - 1 if s in self.ch else self.r
        return self.r


class DirectSumMatroid(BaseMatroid):
    def __init__(self, m1: BaseMatroid, m2: BaseMatroid):
        self.m1 = m1
        self.m2 = m2

    def rank(self, subset) -> int:
        s1 = [e for (tag, e) in subset if tag == 0]
        s2 = [e for (tag, e) in subset if tag == 1]
        return self.m1.rank(s1) + self.m2.rank(s2)


class FreeMatroid(BaseMatroid):
    def __init__(self, n: int):
        self.n = n

    def rank(self, subset) -> int:
        return len(set(subset))


class GraphicMatroid(BaseMatroid):
    def __init__(self, num_v: int, edges: dict):
        self.num_v = num_v
        self.edges = dict(edges)

    def rank(self, subset) -> int:
        parent = list(range(self.num_v))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        r = 0
        for e in set(subset):
            u, v = self.edges[e]
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv
                r += 1
        return r


class BinaryMatroid(BaseMatroid):
    def __init__(self, vectors: dict, dim: int):
        self.vectors = dict(vectors)
        self.dim = dim

    def rank(self, subset) -> int:
        basis = {}
        for elem in set(subset):
            x = self.vectors[elem]
            while x:
                msb = x.bit_length() - 1
                if msb in basis:
                    x ^= basis[msb]
                else:
                    basis[msb] = x
                    break
        return len(basis)


class LinearMatroidQ(BaseMatroid):
    def __init__(self, vectors: dict):
        self.vectors = {k: tuple(Fraction(x) for x in v) for k, v in vectors.items()}
        self.dim = len(next(iter(self.vectors.values())))

    def rank(self, subset) -> int:
        basis = {}
        for elem in set(subset):
            row = list(self.vectors[elem])
            for pcol in sorted(basis.keys()):
                fac = row[pcol]
                if fac != 0:
                    brow = basis[pcol]
                    for j in range(pcol, self.dim):
                        row[j] -= fac * brow[j]
            pcol = next((j for j in range(self.dim) if row[j] != 0), None)
            if pcol is not None:
                inv = Fraction(1) / row[pcol]
                basis[pcol] = [x * inv for x in row]
        return len(basis)


class ParallelExtendedMatroid(BaseMatroid):
    def __init__(self, base_matroid: BaseMatroid):
        self.base = base_matroid

    def rank(self, subset) -> int:
        return self.base.rank({e for (e, _) in subset})


def max_bipartite_matching(left, adj):
    match_r = {}

    def dfs(u, vis):
        for v in adj[u]:
            if v in vis:
                continue
            vis.add(v)
            if v not in match_r or dfs(match_r[v], vis):
                match_r[v] = u
                return True
        return False

    for u in left:
        dfs(u, set())
    return {u: v for v, u in match_r.items()}


def audit_matroid_lemmas(name: str, base_M: BaseMatroid, bases, f: int, init_S=None, prefer_pot: bool = False):
    """Run live cascade and exponential-potential Konig transfer verifying Lemmas 1-6."""
    n = len(bases)
    M = ParallelExtendedMatroid(base_M)
    for c, B in enumerate(bases):
        check(len(B) == n and base_M.is_independent(B), f"{name}: basis {c} invalid")
    B_col = [tuple((e, c) for e in bases[c]) for c in range(n)]

    def is_ris(T):
        return len({c for (_, c) in T}) == len(T) and M.is_independent(T)

    def verify_family(S_list):
        used = set()
        for T in S_list:
            check(is_ris(T), f"{name}: non-RIS encountered")
            check(not (used & T), f"{name}: overlapping RISs encountered")
            used |= T
        return used

    def get_sw_add(S_set, b, F):
        check(b not in {c for (_, c) in S_set}, f"{name}: colour b already in S")
        unused_b = [y for y in B_col[b] if y not in F]
        for y in unused_b:
            if not M.in_span(S_set, y):
                return y, {}, {}
        sw = {}
        for xp in sorted(S_set, key=lambda t: (t[1], str(t[0]))):
            c = xp[1]
            S_minus = S_set - {xp}
            for y in unused_b:
                if not M.in_span(S_minus, y):
                    check(is_ris(S_minus | {y}), f"{name}: invalid swap RIS")
                    sw[c] = (xp, y)
                    break
        check(len(sw) >= len(unused_b), f"{name}: Lemma 1 violated")
        addable = {}
        cols_S = {c for (_, c) in S_set}
        # Direct-addable elements
        for c in range(n):
            if c == b or c in cols_S:
                continue
            for x in B_col[c]:
                if not M.in_span(S_set, x):
                    check(is_ris(S_set | {x}), f"{name}: direct-addable not RIS")
                    addable[x] = None
        # Swap-addable elements
        for c, (xp, y) in sw.items():
            cnt_c = 0
            for x in B_col[c]:
                if not M.in_span(S_set, x):
                    check(is_ris((S_set - {xp}) | {y, x}), f"{name}: Lemma 2 violated")
                    addable[x] = (xp, y)
                    cnt_c += 1
            check(cnt_c >= n - len(S_set), f"{name}: Lemma 2 per-colour bound violated")
        check(len(addable) >= len(unused_b) * (n - len(S_set)), f"{name}: Lemma 2 total bound violated")
        return None, sw, addable

    def phi(S_list):
        return sum(sum((n + 1) ** j for j in range(1, n - len(T) + 1)) for T in S_list)

    def unwind(S_list, chain, extra=None):
        old_vol = sum(len(T) for T in S_list)
        if extra is not None:
            idx, out_x, in_x = extra
            S_list[idx].remove(out_x)
            S_list[idx].add(in_x)
        for (s_idx, out_x, in_x, mode) in chain:
            if out_x is not None:
                S_list[s_idx].remove(out_x)
            if mode is not None:
                xp, y = mode
                S_list[s_idx].remove(xp)
                S_list[s_idx].add(y)
            S_list[s_idx].add(in_x)
        verify_family(S_list)
        check(sum(len(T) for T in S_list) == old_vol + 1, f"{name}: volume did not increase by 1")

    S = [set() for _ in range(f)] if init_S is None else [set(T) for T in init_S]
    stats = {
        "direct": 0, "cascade_1": 0, "cascade_deep": 0, "max_depth": 0,
        "hall_checks": 0, "l4_4_checks": 0, "l5_swaps": 0, "pot_transfers": 0,
    }

    def try_cascade():
        F = verify_family(S)
        for i0 in range(f):
            if len(S[i0]) == n:
                continue
            d0 = n - len(S[i0])
            cols0 = {c for (_, c) in S[i0]}
            b0 = next(c for c in range(n) if c not in cols0)
            y_dir, _, add0 = get_sw_add(S[i0], b0, F)
            if y_dir is not None:
                S[i0].add(y_dir)
                stats["direct"] += 1
                return True
            check(len(add0) >= d0 * (n - f + 1), f"{name}: Lemma 4(3) violated")
            for u, mode in add0.items():
                if u not in F:
                    unwind(S, [(i0, None, u, mode)])
                    stats["cascade_1"] += 1
                    return True
            node_info = {(0, u): (i0, None, mode, (b0,)) for u, mode in add0.items()}
            active_Q = set(add0.keys())
            used_sets = {i0}
            l = 1
            while l < f and active_Q:
                best_j, best_Q = None, []
                for j in range(f):
                    if j not in used_sets:
                        Qj = sorted((u for u in S[j] if u in active_Q), key=lambda t: (t[1], str(t[0])))
                        if len(Qj) > len(best_Q):
                            best_Q, best_j = Qj, j
                if not best_Q:
                    break
                q = len(best_Q)
                S_l = S[best_j]
                C_map = {}
                for u_l in best_Q:
                    c_l = u_l[1]
                    free_cols = node_info[(l - 1, u_l)][3]
                    check(c_l not in free_cols, f"{name}: freeing colour collision")
                    y_dir_l, sw_l, _ = get_sw_add(S_l - {u_l}, c_l, F)
                    if y_dir_l is not None:
                        chain = []
                        cur_d, cur_u = l - 1, u_l
                        while cur_u is not None:
                            p_idx, prev_u, mode, _ = node_info[(cur_d, cur_u)]
                            chain.append((p_idx, prev_u, cur_u, mode))
                            cur_u = prev_u
                            cur_d -= 1
                        unwind(S, chain, extra=(best_j, u_l, y_dir_l))
                        stats["cascade_deep"] += 1
                        stats["max_depth"] = max(stats["max_depth"], l)
                        return True
                    C_u = {c: wit for c, wit in sw_l.items() if c not in free_cols}
                    if n - f - l >= 0:
                        check(len(C_u) >= n - f - l, f"{name}: |C(x_l)| < n-f-l")
                    C_map[u_l] = C_u
                all_c = sorted(set().union(*[set(v.keys()) for v in C_map.values()]))
                P_l = {}
                S_l_sorted = sorted(S_l, key=lambda t: (t[1], str(t[0])))
                for c in all_c:
                    adj = {e: [z for z in B_col[c] if not M.in_span(S_l - {e}, z)] for e in S_l_sorted}
                    matching = max_bipartite_matching(S_l_sorted, adj)
                    stats["hall_checks"] += 1
                    check(len(matching) == len(S_l), f"{name}: Lemma 3(2) Hall injection failed")
                    for u_l in best_Q:
                        if c in C_map[u_l]:
                            x = matching[u_l]
                            check(x not in S_l and x not in P_l, f"{name}: P_l disjointness failed")
                            xp, y = C_map[u_l][c]
                            check(is_ris((S_l - {u_l, xp}) | {y, x}), f"{name}: cascade step RIS failed")
                            P_l[x] = (u_l, (xp, y))
                if n - f - l >= 0:
                    check(len(P_l) >= q * (n - f - l), f"{name}: |P_l| bound violated")
                for x, (u_l, mode_l) in P_l.items():
                    if x not in F:
                        chain = [(best_j, u_l, x, mode_l)]
                        cur_d, cur_u = l - 1, u_l
                        while cur_u is not None:
                            p_idx, prev_u, mode, _ = node_info[(cur_d, cur_u)]
                            chain.append((p_idx, prev_u, cur_u, mode))
                            cur_u = prev_u
                            cur_d -= 1
                        unwind(S, chain)
                        stats["cascade_deep"] += 1
                        stats["max_depth"] = max(stats["max_depth"], l + 1)
                        return True
                if n - f - l >= 0:
                    check(q * (n - f - l) <= (f - 1) * n - d0, f"{name}: Lemma 4(4) upper bound violated")
                used_sets.add(best_j)
                next_Q = set()
                for x, (u_l, mode_l) in P_l.items():
                    if all(x not in S[k] for k in used_sets):
                        free_cols = node_info[(l - 1, u_l)][3]
                        node_info[(l, x)] = (best_j, u_l, mode_l, free_cols + (u_l[1],))
                        next_Q.add(x)
                if n - f - l >= 0:
                    check(len(next_Q) >= q * (n - f - l) - (l * n - d0), f"{name}: Lemma 4(4) growth violated")
                    stats["l4_4_checks"] += 1
                active_Q = next_Q
                l += 1
        return False

    def try_l5_l6():
        if 2 * f > n + 1:
            return False
        used_b, b_map = set(), {}
        for i in range(f):
            if len(S[i]) == n:
                continue
            F = verify_family(S)
            cols_i = {c for (_, c) in S[i]}
            c0 = next(c for c in range(n) if c not in cols_i)
            y_dir, sw, _ = get_sw_add(S[i], c0, F)
            if y_dir is not None:
                S[i].add(y_dir)
                stats["direct"] += 1
                return True
            if c0 not in used_b:
                used_b.add(c0)
                b_map[i] = c0
            else:
                b_pick = next(c for c in sorted(sw) if c not in used_b)
                xp, y = sw[b_pick]
                S[i].remove(xp)
                S[i].add(y)
                used_b.add(b_pick)
                b_map[i] = b_pick
                stats["l5_swaps"] += 1
        F = verify_family(S)
        add_maps = {}
        for i, bi in b_map.items():
            y_dir, _, amap = get_sw_add(S[i], bi, F)
            if y_dir is not None:
                S[i].add(y_dir)
                stats["direct"] += 1
                return True
            add_maps[i] = amap
        old_p = phi(S)
        a = 1
        while a <= n - 1:
            b = min(n - 1, (a * (n - f + 1) - 1) // f)
            if b < a:
                break
            bucket = [i for i in b_map if a <= n - len(S[i]) <= b]
            for sp in range(f):
                left = [i for i in bucket if i != sp]
                sp_sorted = sorted(S[sp], key=lambda t: (t[1], str(t[0])))
                adj = {i: [u for u in sp_sorted if u in add_maps[i]] for i in left}
                matching = max_bipartite_matching(left, adj)
                if len(matching) >= b + 1:
                    for leaf_i, u_move in matching.items():
                        mode = add_maps[leaf_i][u_move]
                        S[sp].remove(u_move)
                        if mode is not None:
                            xp, y = mode
                            S[leaf_i].remove(xp)
                            S[leaf_i].add(y)
                        S[leaf_i].add(u_move)
                    verify_family(S)
                    check(phi(S) > old_p, f"{name}: Lemma 6 potential failed to increase")
                    stats["pot_transfers"] += 1
                    return True
            a = b + 1
        return False

    while True:
        if prefer_pot and try_l5_l6():
            continue
        if try_cascade():
            continue
        if not prefer_pot and try_l5_l6():
            continue
        break

    verify_family(S)
    return sum(1 for T in S if len(T) == n), stats


def find_all_bases(M: BaseMatroid, ground, r: int):
    return [list(c) for c in itertools.combinations(ground, r) if M.rank(c) == r]


def run_module_3():
    rng = random.Random(20261211)

    # 3A. Vamos V_8 (rank 4, non-representable) + coloop (rank 5) and V_8 + V_8 (rank 8)
    V8 = SparsePavingMatroid(8, 4, [{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5}, {0, 1, 6, 7}, {2, 3, 6, 7}])
    V8_bases = find_all_bases(V8, range(8), 4)
    check(len(V8_bases) == 65, "Vamos basis count != 65")

    V9_coloop = DirectSumMatroid(V8, FreeMatroid(1))
    bases_v5 = [[(0, e) for e in rng.choice(V8_bases)] + [(1, 0)] for _ in range(5)]
    tb, _ = audit_matroid_lemmas("Vamos+coloop(rank5)", V9_coloop, bases_v5, f=2)
    check(tb >= 2, "Vamos+coloop failed Part 1")

    V8x2 = DirectSumMatroid(V8, V8)
    bases_v8 = [[(0, e) for e in rng.choice(V8_bases)] + [(1, e) for e in rng.choice(V8_bases)] for _ in range(8)]
    tb, _ = audit_matroid_lemmas("Vamos+Vamos(rank8,f=2)", V8x2, bases_v8, f=2)
    check(tb >= 2, "Vamos+Vamos failed Part 1")

    # 3B. Non-Fano F_7^- + Fano F_7 (rank 6, non-representable over ANY field)
    F7_minus = SparsePavingMatroid(7, 3, [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}])
    F7 = SparsePavingMatroid(7, 3, [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}])
    NF_bases = find_all_bases(F7_minus, range(7), 3)
    F7_bases = find_all_bases(F7, range(7), 3)
    check(len(NF_bases) == 29 and len(F7_bases) == 28, "Fano / non-Fano basis counts wrong")
    NFF7 = DirectSumMatroid(F7_minus, F7)
    bases_nff7 = [[(0, e) for e in rng.choice(NF_bases)] + [(1, e) for e in rng.choice(F7_bases)] for _ in range(6)]
    tb, _ = audit_matroid_lemmas("NonFano+Fano(rank6)", NFF7, bases_nff7, f=2)
    check(tb >= 2, "NonFano+Fano failed Part 1")

    # 3C. Non-Pappus^3 (rank 9, non-representable, f = ceil(9/4) = 3)
    NP = SparsePavingMatroid(
        9, 3, [{0, 1, 2}, {3, 4, 5}, {0, 4, 6}, {1, 3, 6}, {0, 5, 7}, {2, 3, 7}, {1, 5, 8}, {2, 4, 8}]
    )
    NP_bases = find_all_bases(NP, range(9), 3)
    check(len(NP_bases) == 76, "Non-Pappus basis count != 76")
    NP3 = DirectSumMatroid(NP, DirectSumMatroid(NP, NP))
    bases_np9 = [
        [(0, e) for e in rng.choice(NP_bases)]
        + [(1, (0, e)) for e in rng.choice(NP_bases)]
        + [(1, (1, e)) for e in rng.choice(NP_bases)]
        for _ in range(9)
    ]
    tb, _ = audit_matroid_lemmas("NonPappus^3(rank9)", NP3, bases_np9, f=3)
    check(tb >= 3, "NonPappus^3 failed Part 1")

    # 3D. Graphic M(K_6) (rank 5) and M(K_6) + M(K_6) (rank 10)
    edges_k6 = {}
    eid = 0
    for i in range(6):
        for j in range(i + 1, 6):
            edges_k6[eid] = (i, j)
            eid += 1
    MK6 = GraphicMatroid(6, edges_k6)
    K6_bases = find_all_bases(MK6, list(edges_k6.keys()), 5)
    check(len(K6_bases) == 1296, "M(K_6) spanning tree count != 1296")
    for t_idx in range(3):
        tb, _ = audit_matroid_lemmas(f"M(K6)-{t_idx}", MK6, [rng.choice(K6_bases) for _ in range(5)], f=2)
        check(tb >= 2, "M(K_6) failed Part 1")
    MK6x2 = DirectSumMatroid(MK6, MK6)
    bs10 = [[(0, e) for e in rng.choice(K6_bases)] + [(1, e) for e in rng.choice(K6_bases)] for _ in range(10)]
    tb, _ = audit_matroid_lemmas("M(K6)+M(K6)(rank10)", MK6x2, bs10, f=3)
    check(tb >= 3, "M(K_6)+M(K_6) failed Part 1")

    # 3E. Sporadic regular R_10 (rank 5, 162 bases) at f=2 and Lemma 5 boundary f=3
    vecs_r10 = {}
    for idx, comb in enumerate(itertools.combinations(range(5), 3)):
        mask = 0
        for bit in comb:
            mask |= (1 << bit)
        vecs_r10[idx] = mask
    MR10 = BinaryMatroid(vecs_r10, 5)
    R10_bases = find_all_bases(MR10, list(vecs_r10.keys()), 5)
    check(len(R10_bases) == 162, "R_10 basis count != 162")
    for t_idx in range(3):
        tb, _ = audit_matroid_lemmas(f"R10-{t_idx}", MR10, [rng.choice(R10_bases) for _ in range(5)], f=2)
        check(tb >= 2, "R_10 failed Part 1")
    tb_bdy, _ = audit_matroid_lemmas("R10-L5-boundary", MR10, [rng.choice(R10_bases) for _ in range(5)], f=3)
    check(tb_bdy >= 2, "R_10 at f=3 boundary failed")

    # 3F. Identical repeated bases U_{n,n} (maximum parallel multiplicities)
    for n in [1, 2, 3, 4, 5, 6, 9, 12]:
        f_q = (n + 3) // 4
        tb, _ = audit_matroid_lemmas(f"IdenticalFree(n={n})", FreeMatroid(n), [list(range(n)) for _ in range(n)], f=f_q)
        check(tb >= f_q, f"IdenticalFree failed at n={n}")

    # 3G. Rank-5 F_7-ext binary, Rank-9 binary, and Rank-8 linear over Q
    f7_b3 = [
        [0b001, 0b010, 0b100], [0b011, 0b101, 0b111], [0b001, 0b011, 0b111],
        [0b010, 0b110, 0b101], [0b100, 0b111, 0b010],
    ]
    vecs5, bases5, eid = {}, [], 0
    for i in range(5):
        B = []
        for v3 in f7_b3[i]:
            vecs5[eid] = v3
            B.append(eid)
            eid += 1
        for extra in [(1 << 3) ^ (i & 7), (1 << 4) ^ ((2 * i + 1) & 7)]:
            vecs5[eid] = extra
            B.append(eid)
            eid += 1
        bases5.append(B)
    tb5, _ = audit_matroid_lemmas("F7-ext-rank5", BinaryMatroid(vecs5, 5), bases5, f=2)
    check(tb5 == 2, "F7-ext-rank5 failed")

    vecs9, bases9, eid = {}, [], 0
    for c in range(9):
        B = []
        for j in range(9):
            raw = (1 << j) ^ ((1 << (j - 1)) if j >= 1 else 0) ^ ((1 << (j - 3)) if (j >= 3 and c % 2 == 1) else 0)
            vecs9[eid] = ((raw << c) | (raw >> (9 - c))) & ((1 << 9) - 1)
            B.append(eid)
            eid += 1
        bases9.append(B)
    tb9, st9 = audit_matroid_lemmas("Binary-rank9", BinaryMatroid(vecs9, 9), bases9, f=3)
    check(tb9 == 3, "Binary-rank9 failed")

    vecs8, bases8, eid = {}, [], 0
    for c in range(8):
        B = []
        for j in range(8):
            vec = [Fraction(0)] * 8
            vec[(j + c) % 8] = Fraction(1)
            if j >= 1:
                vec[(j - 1 + c) % 8] = Fraction(c + 1, j + 1)
            if j >= 2:
                vec[(j - 2 + c) % 8] = Fraction((-1) ** (c + j), j + 2)
            vecs8[eid] = tuple(vec)
            B.append(eid)
            eid += 1
        bases8.append(B)
    tb8, _ = audit_matroid_lemmas("LinearQ-rank8", LinearMatroidQ(vecs8), bases8, f=2)
    check(tb8 == 2, "LinearQ-rank8 failed")

    # 3H. Exhaustive Lemma 3(1)-(2) verification on all 31 nonempty subsets of a basis in PG(4, 2)
    all_pg42 = {k: k for k in range(1, 32)}
    M_pg42 = BinaryMatroid(all_pg42, 5)
    I_basis = [0b00001, 0b00011, 0b00111, 0b01101, 0b10110]
    Bc = [0b10000, 0b11000, 0b10100, 0b10010, 0b11111]
    check(M_pg42.rank(I_basis) == 5 and M_pg42.rank(Bc) == 5, "PG(4,2) bases invalid")
    for r in range(1, 6):
        for X in itertools.combinations(I_basis, r):
            X_set = set(X)
            rhs = {z for z in all_pg42 if M_pg42.in_span([e for e in I_basis if e not in X_set], z)}
            lhs = set(all_pg42.keys())
            for x in X:
                lhs &= {z for z in all_pg42 if M_pg42.in_span([e for e in I_basis if e != x], z)}
            check(lhs == rhs, "Lemma 3(1) failed on PG(4,2)")
            adj = {x: [b for b in Bc if not M_pg42.in_span([e for e in I_basis if e != x], b)] for x in X}
            check(len(max_bipartite_matching(list(X), adj)) == len(X), "Lemma 3(2) failed on PG(4,2)")

    print("[PASS-M3] Vamos, F_7^-+F_7, non-Pappus^3, M(K_6), R_10, U_{n,n}, binary, Q, and PG(4,2) verified.")


def run_module_4():
    # 4A. Engineered rank-6 binary trap forcing LIVE depth-2 cascade + Hall injections
    vecs_d, bases_d, eid = {}, [], 0
    for c in range(6):
        B = []
        for j in range(5):
            vecs_d[eid] = (1 << j)
            B.append(eid)
            eid += 1
        v_top = (1 << 5) if c == 0 else ((1 << 5) ^ (1 << (c - 1)))
        vecs_d[eid] = v_top
        B.append(eid)
        eid += 1
        bases_d.append(B)
    M_d = BinaryMatroid(vecs_d, 6)
    S0_d = {(bases_d[c][c - 1], c) for c in range(1, 6)}
    S1_d = {
        (bases_d[0][5], 0), (bases_d[1][5], 1), (bases_d[2][5], 2), (bases_d[3][5], 3),
        (bases_d[4][4], 4), (bases_d[5][3], 5),
    }
    S2_d = {
        (bases_d[4][5], 4), (bases_d[5][5], 5),
        (bases_d[0][2], 0), (bases_d[1][1], 1), (bases_d[2][0], 2), (bases_d[3][3], 3),
    }
    tb_d, st_d = audit_matroid_lemmas("DeepCascadeRank6", M_d, bases_d, f=3, init_S=[S0_d, S1_d, S2_d])
    check(
        tb_d == 3 and st_d["direct"] == 0 and st_d["cascade_1"] == 0
        and st_d["hall_checks"] >= 3 and st_d["cascade_deep"] >= 1 and st_d["max_depth"] >= 2,
        f"DeepCascadeRank6 did not trigger depth-2 cascade cleanly: {st_d}",
    )

    # 4B. Engineered rank-12 binary trap forcing multi-step cascade + Lemma 4(4) check
    vecs_t, bases_t, eid = {}, [], 0
    for c in range(12):
        B = []
        for j in range(1, 12):
            v = (1 << j)
            if j > 1 and (c + j) % 3 == 0:
                v ^= (1 << (j - 1))
            vecs_t[eid] = v
            B.append(eid)
            eid += 1
        v_top = 1 if c == 0 else (1 | (1 << (1 + (c % 11))))
        vecs_t[eid] = v_top
        B.append(eid)
        eid += 1
        bases_t.append(B)
    M_t = BinaryMatroid(vecs_t, 12)
    S0_t = {(bases_t[c][c - 1], c) for c in range(1, 12)}
    S1_t = {(bases_t[c][-1], c) for c in [0, 1, 2, 3]}
    S2_t = {(bases_t[c][-1], c) for c in [4, 5, 6, 7]}
    S3_t = {(bases_t[c][-1], c) for c in [8, 9, 10, 11]}
    used_t = S0_t | S1_t | S2_t | S3_t
    for Si in [S1_t, S2_t, S3_t]:
        for c in range(12):
            if any(col == c for (_, col) in Si):
                continue
            for e in bases_t[c]:
                if (e, c) not in used_t and not M_t.in_span([x for (x, _) in Si], e):
                    Si.add((e, c))
                    used_t.add((e, c))
                    break
    tb_t, st_t = audit_matroid_lemmas("DeepCascadeRank12", M_t, bases_t, f=4, init_S=[S0_t, S1_t, S2_t, S3_t])
    check(tb_t == 4 and st_t["cascade_deep"] >= 1, f"DeepCascadeRank12 stats: {st_t}")

    # 4C. Non-regular F_7-extended rank-10 binary matroid triggering LIVE Lemma 5 swap + Lemma 6 transfer
    vecs_nf, bases_nf, eid = {}, [], 0
    f7_b = [
        [0b001, 0b010, 0b100], [0b011, 0b101, 0b111], [0b001, 0b011, 0b111],
        [0b010, 0b110, 0b101], [0b100, 0b111, 0b010],
    ]
    for c in range(10):
        B = []
        for v3 in f7_b[c % 5]:
            vecs_nf[eid] = v3
            B.append(eid)
            eid += 1
        for j in range(3, 10):
            vecs_nf[eid] = (1 << j)
            B.append(eid)
            eid += 1
        bases_nf.append(B)
    M_nf = BinaryMatroid(vecs_nf, 10)

    def complete_set(fixed, rem_cols, forbid_elems, forbid_bit=None):
        cur = set(fixed)

        def bt(idx):
            if idx == len(rem_cols):
                return True
            c = rem_cols[idx]
            cur_e = [x for (x, _) in cur]
            for e in bases_nf[c]:
                if (e, c) in forbid_elems:
                    continue
                if forbid_bit is not None and ((vecs_nf[e] >> forbid_bit) & 1):
                    continue
                if not M_nf.in_span(cur_e, e):
                    cur.add((e, c))
                    if bt(idx + 1):
                        return True
                    cur.remove((e, c))
            return False

        check(bt(0), f"Failed completing {rem_cols}")
        return cur

    used_nf = set()
    S3 = complete_set({(bases_nf[9][9], 9), (bases_nf[7][7], 7)}, [0, 1, 2, 3, 4, 5, 6, 8], used_nf, None)
    used_nf |= S3
    S2 = complete_set({(bases_nf[9][8], 9)}, [0, 1, 2, 3, 4, 5, 6, 8], used_nf, 7)
    used_nf |= S2
    S0 = complete_set({(bases_nf[6][8], 6), (bases_nf[5][7], 5)}, [0, 1, 2, 3, 4, 7, 8], used_nf, 9)
    used_nf |= S0
    S1 = complete_set(set(), [0, 1, 2, 3, 4, 5, 6, 7, 8], used_nf, 8)
    tb_nf, st_nf = audit_matroid_lemmas(
        "NonRegularF7-L5-L6", M_nf, bases_nf, f=4, init_S=[S0, S1, S2, S3], prefer_pot=True
    )
    check(tb_nf == 4 and st_nf["l5_swaps"] >= 1 and st_nf["pot_transfers"] >= 1, f"NonRegularF7 stats: {st_nf}")

    # 4D. Blocked rank-10 parallel-bases matroid (live Lemma 6 transfer)
    vecs10, bases10, eid = {}, [], 0
    for c in range(10):
        B = []
        for j in range(10):
            vecs10[eid] = (1 << j)
            B.append(eid)
            eid += 1
        bases10.append(B)
    S3p = {(bases10[c][c], c) for c in range(10)}
    L0 = [1, 2, 3, 4, 5, 6, 7, 8, 9]
    S0p = {(bases10[L0[i]][L0[(i + 1) % 9]], L0[i]) for i in range(9)}
    L1 = [0, 2, 3, 4, 5, 6, 7, 8, 9]
    S1p = {(bases10[L1[i]][L1[(i + 2) % 9]], L1[i]) for i in range(9)}
    L2 = [0, 1, 3, 4, 5, 6, 7, 8, 9]
    S2p = {(bases10[L2[i]][L2[(i + 4) % 9]], L2[i]) for i in range(9)}
    tb_p, st_p = audit_matroid_lemmas(
        "ParallelRank10-L6", BinaryMatroid(vecs10, 10), bases10, f=4, init_S=[S0p, S1p, S2p, S3p], prefer_pot=True
    )
    check(tb_p == 4 and st_p["pot_transfers"] >= 1, f"ParallelRank10 stats: {st_p}")

    print(
        f"[PASS-M4] Live depth-2 cascade (hall_checks={st_d['hall_checks']}, max_depth={st_d['max_depth']}) "
        f"and live non-regular Lemma 5+6 (l5_swaps={st_nf['l5_swaps']}, pot_transfers={st_nf['pot_transfers']}) verified."
    )


# ==============================================================================
# MODULE 5: SHARPNESS IN Q^5, LATIN SQUARES & REPAIRED U_1 = I_5 WITNESS
# ==============================================================================

def perm_sign(p) -> int:
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return -1 if inv % 2 else 1


def det_exact(M) -> Fraction:
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        for r in range(col + 1, n):
            fac = A[r][col] / A[col][col]
            for c in range(col, n):
                A[r][c] -= fac * A[col][c]
    d = Fraction(sign)
    for i in range(n):
        d *= A[i][i]
    return d


def inv_exact(M):
    n = len(M)
    A = [[Fraction(M[r][c]) for c in range(n)] + [Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def transpose(M):
    return [[M[r][c] for r in range(len(M))] for c in range(len(M[0]))]


def perm_exact(M) -> Fraction:
    n = len(M)
    tot = Fraction(0)
    for p in itertools.permutations(range(n)):
        prod = Fraction(1)
        for i in range(n):
            prod *= M[i][p[i]]
        tot += prod
    return tot


def run_module_5():
    # 5A. Hyperplane collision sharpness in Q^5 (tightness of l*n loss in Lemma 4(4))
    vecs_h, bases_h, S0_h, S1_h, eid = {}, [], [], [], 0
    for c in range(5):
        B = []
        for j in (2, 3, 4):
            v = [Fraction(0)] * 5
            v[j] = Fraction(1)
            vecs_h[eid] = tuple(v)
            B.append(eid)
            eid += 1
        vecs_h[eid] = (
            Fraction(1), Fraction(c + 1), Fraction((c + 1) ** 2), Fraction((c + 1) ** 3), Fraction((c + 1) ** 4)
        )
        B.append(eid)
        S0_h.append(eid)
        eid += 1
        vecs_h[eid] = (
            Fraction(1), Fraction(-(c + 1)), Fraction((c + 2) ** 2), Fraction((c + 2) ** 3), Fraction((c + 2) ** 4)
        )
        B.append(eid)
        S1_h.append(eid)
        eid += 1
        bases_h.append(B)
    M_h = LinearMatroidQ(vecs_h)
    for B in bases_h:
        check(M_h.rank(B) == 5, "Hyperplane sharpness basis rank != 5")
    check(M_h.rank(S0_h) == 5 and M_h.rank(S1_h) == 5, "S0/S1 not transversal bases")
    H_gens = bases_h[0][:3]
    T_union = set(S0_h) | set(S1_h)
    for c in range(5):
        outside = {e for e in bases_h[c] if not M_h.in_span(H_gens, e)}
        check(outside == (set(bases_h[c]) & T_union) and len(outside) == 2, "Hyperplane tightness failed")

    # 5B. Exact signed Latin square counts L(1..4) and reduced order-5 count l(5)
    expected_L = {1: 1, 2: 2, 3: 0, 4: 576}
    for n, exp_val in expected_L.items():
        perms = list(itertools.permutations(range(n)))
        psign = {p: perm_sign(p) for p in perms}
        els = ols = 0

        def bt(row, grid, col_used):
            nonlocal els, ols
            if row == n:
                s = 1
                for r in range(n):
                    s *= psign[grid[r]]
                for c in range(n):
                    s *= psign[tuple(grid[r][c] for r in range(n))]
                if s == 1:
                    els += 1
                else:
                    ols += 1
                return
            for p in perms:
                if all(p[c] not in col_used[c] for c in range(n)):
                    for c in range(n):
                        col_used[c].add(p[c])
                    grid.append(p)
                    bt(row + 1, grid, col_used)
                    grid.pop()
                    for c in range(n):
                        col_used[c].remove(p[c])

        bt(0, [], [set() for _ in range(n)])
        check(els - ols == exp_val, f"L({n}) mismatch")

    perms5 = list(itertools.permutations(range(5)))
    psign5 = {p: perm_sign(p) for p in perms5}
    by_first = {k: [p for p in perms5 if p[0] == k] for k in range(5)}
    re5 = ro5 = 0

    def bt5(row, grid, col_used):
        nonlocal re5, ro5
        if row == 5:
            s = 1
            for r in range(5):
                s *= psign5[grid[r]]
            for c in range(5):
                s *= psign5[tuple(grid[r][c] for r in range(5))]
            if s == 1:
                re5 += 1
            else:
                ro5 += 1
            return
        for p in by_first[row]:
            if all(p[c] not in col_used[c] for c in range(1, 5)):
                for c in range(1, 5):
                    col_used[c].add(p[c])
                grid.append(p)
                bt5(row + 1, grid, col_used)
                grid.pop()
                for c in range(1, 5):
                    col_used[c].remove(p[c])

    bt5(1, [(0, 1, 2, 3, 4)], [{c} for c in range(5)])
    check(re5 == 40 and ro5 == 16 and re5 - ro5 == 24, "Reduced order-5 Latin square count mismatch")

    # 5C. Repaired U_1 = I_5 Aharoni-Loebl (2015) Theorem 5.3 obstruction over Q
    I5 = [[Fraction(1 if r == c else 0) for c in range(5)] for r in range(5)]
    B_base = [
        [1, 0, 0, 0, 0],
        [0, 1, 1, 0, 0],
        [0, 1, -1, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1],
    ]
    B_list = [I5] + [
        [[Fraction(B_base[r][(c + k) % 5]) for c in range(5)] for r in range(5)]
        for k in range(1, 5)
    ]
    U_list = [inv_exact(transpose(Bk)) for Bk in B_list]
    # Verify mandatory Theorem 5.3 normalization hypothesis U_1 = I_5
    check(U_list[0] == I5, "Mandatory normalization U_1 = I_5 violated")
    for k in range(5):
        check(det_exact(U_list[k]) != 0, f"U_{k+1} singular")
        check(transpose(inv_exact(U_list[k])) == B_list[k], f"(U_{k+1}^-1)^T != B_{k+1}")

    # Witness joint ISR j = (1, 1, 1, 1, 1) (0-indexed (0,0,0,0,0))
    U_j0 = [[U_list[k][r][0] for k in range(5)] for r in range(5)]
    B_j0 = [[B_list[k][r][0] for k in range(5)] for r in range(5)]
    check(det_exact(U_j0) == Fraction(-1, 2), "det(U[j0]) != -1/2")
    check(det_exact(B_j0) == Fraction(-2), "det((U^-1)^T[j0]) != -2")
    check(perm_exact(B_j0) == Fraction(0), "per((U^-1)^T[j0]) != 0")

    # Verify explicit decomposition into 5 disjoint transversal bases (columns c = 0..4)
    expected_col_dets = [Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)]
    for c in range(5):
        T_c = [[U_list[k][r][c] for k in range(5)] for r in range(5)]
        check(det_exact(T_c) == expected_col_dets[c], f"Column transversal {c} det mismatch")

    # Exhaustive audit over all 5^5 = 3,125 tuples j in [5]^5
    total_joint, zero_perm, nonzero_perm = 0, 0, 0
    for j in itertools.product(range(5), repeat=5):
        Uj = [[U_list[k][r][j[k]] for k in range(5)] for r in range(5)]
        Bj = [[B_list[k][r][j[k]] for k in range(5)] for r in range(5)]
        if det_exact(Uj) != 0 and det_exact(Bj) != 0:
            total_joint += 1
            if perm_exact(Bj) == 0:
                zero_perm += 1
            else:
                nonzero_perm += 1
    check(total_joint == 168 and zero_perm == 72 and nonzero_perm == 96, "Exhaustive 5^5 joint ISR count mismatch")

    print(
        f"[PASS-M5] Q^5 hyperplane tightness, L(1..4), l(5)=24, and repaired U_1=I_5 "
        f"Aharoni-Loebl witness ({total_joint} joint ISRs: {zero_perm} per=0, {nonzero_perm} per!=0) verified."
    )


def main():
    run_module_1()
    run_module_2()
    run_module_3()
    run_module_4()
    run_module_5()
    print(f"ALL {CHECKS} EXACT RATIONAL, DISCRETE, AND MATROID ASSERTIONS PASSED WITH ZERO FAILURES.")


if __name__ == "__main__":
    main()
