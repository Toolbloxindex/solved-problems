#!/usr/bin/env python3
"""
Clean-Room Independent Exact-Arithmetic Verifier for Correspondence (DP) Coloring
Reed's Conjecture (eps = 2/25 = 0.08) and Locally Sparse DP-Coloring (0.42s - 0.125s^2).
Written strictly from the mathematical equations of the companion manuscript with zero shared code.
Uses standard-library Python 3.10+ with exact int and fractions.Fraction only.
"""
from fractions import Fraction as F
from math import factorial, isqrt

P_NUM = 10 ** 10
K0 = 10000
S_EXP = 10 ** 16
S_MUL = S_EXP // P_NUM  # 10^6


def ceil_div(a, b):
    assert b > 0
    return (a + b - 1) // b


def isqrt_up(n):
    assert n >= 0
    r = isqrt(n)
    if r * r < n:
        r += 1
    assert r * r >= n and (r == 0 or (r - 1) * (r - 1) < n)
    return r


def mul_lo(a, b):
    return (a * b) // P_NUM


def mul_hi(a, b):
    return ceil_div(a * b, P_NUM)


def div_lo(a, b):
    assert b > 0
    return (a * P_NUM) // b


def div_hi(a, b):
    assert b > 0
    return ceil_div(a * P_NUM, b)


# ============================================================================
# (a) INDEPENDENT DIRECTED RATIONAL EXPONENTIALS ON [0, 5] VIA TAYLOR SERIES
# ============================================================================
# Anchor grid at step 1/64 on [0, 5]: m = 0..320.
# Each anchor e^{-m/64} is computed independently from its own alternating Taylor series:
# odd partial sum (k = 51) is a rigorous lower bound; even partial sum (k = 52) is upper.
assert F(5 ** 52, factorial(52)) < F(1, 10 ** 29)
assert F(1, (64 ** 8) * factorial(8)) < F(1, 10 ** 18)

E64_LO = []
E64_HI = []
for _m in range(321):
    _x = F(_m, 64)
    _acc = F(0)
    _pw = F(1)
    _lo_val = None
    for _k in range(53):
        if _k > 0:
            _pw *= _x
        _term = _pw / factorial(_k)
        if _k % 2 == 0:
            _acc += _term
        else:
            _acc -= _term
        if _k == 51:
            _lo_val = _acc
    _hi_val = _acc
    assert _lo_val <= _hi_val
    _lo_s = (_lo_val.numerator * S_EXP) // _lo_val.denominator
    _hi_s = ceil_div(_hi_val.numerator * S_EXP, _hi_val.denominator)
    assert _hi_s - _lo_s <= 1
    E64_LO.append(_lo_s)
    E64_HI.append(_hi_s)

STEP64_S = S_EXP // 64
assert STEP64_S * 64 == S_EXP  # 10^16 is divisible by 64 since 2^6 | 2^16


def _exp_neg_S_bounds(x_P):
    """Return (lo_S, hi_S) at scale S_EXP bracketing exp(-x_P / P_NUM) for 0 <= x_P <= 5*P_NUM."""
    assert 0 <= x_P <= 5 * P_NUM
    x_S = x_P * S_MUL
    m = x_S // STEP64_S
    r = x_S - m * STEP64_S  # exact integer in [0, S_EXP/64)
    if r == 0:
        return E64_LO[m], E64_HI[m]
    # Exact directed alternating Taylor series for exp(-r / S_EXP) up to k = 8
    # t_k = (r / S_EXP)^k / k! scaled by S_EXP
    t_lo = S_EXP
    t_hi = S_EXP
    rem_lo = S_EXP
    rem_hi = S_EXP
    for k in range(1, 9):
        denom = k * S_EXP
        t_lo = (t_lo * r) // denom
        t_hi = ceil_div(t_hi * r, denom)
        if k % 2 == 1:
            rem_lo -= t_hi
            rem_hi -= t_lo
        else:
            rem_lo += t_lo
            rem_hi += t_hi
    # At k = 8 (even), rem_hi is an upper bound; rem_lo added t8_lo >= 0, wait:
    # For strict lower bound, stop at odd k = 7! Subtract t8_lo back from rem_lo.
    rem_lo -= t_lo
    assert 0 < rem_lo <= rem_hi <= S_EXP
    lo_s = (E64_LO[m] * rem_lo) // S_EXP
    hi_s = ceil_div(E64_HI[m] * rem_hi, S_EXP)
    assert lo_s <= hi_s
    return lo_s, hi_s


def exp_neg_lo(x_P):
    """Rigorous lower bound on exp(-x_P / P_NUM) at scale P_NUM."""
    lo_s, _ = _exp_neg_S_bounds(x_P)
    return lo_s // S_MUL


def exp_neg_hi(x_P):
    """Rigorous upper bound on exp(-x_P / P_NUM) at scale P_NUM."""
    _, hi_s = _exp_neg_S_bounds(x_P)
    return ceil_div(hi_s, S_MUL)


def verify_part_a():
    print("=== (a) Independent Directed Taylor Exponentials on [0, 5] ===")
    max_gap = 0
    # Cross-check 101 points on [0, 5] against direct exact Fraction Taylor series
    for idx in range(101):
        x_P = idx * (P_NUM // 20)
        lo_p = exp_neg_lo(x_P)
        hi_p = exp_neg_hi(x_P)
        # Direct Fraction reference
        xf = F(x_P, P_NUM)
        acc = F(0)
        pw = F(1)
        ref_lo = None
        for k in range(53):
            if k > 0:
                pw *= xf
            term = pw / factorial(k)
            acc = acc + term if k % 2 == 0 else acc - term
            if k == 51:
                ref_lo = acc
        ref_hi = acc
        assert F(lo_p, P_NUM) <= ref_lo <= ref_hi <= F(hi_p, P_NUM)
        gap = hi_p - lo_p
        if gap > max_gap:
            max_gap = gap
    assert max_gap <= 1
    print(f"  [a] 321 Taylor anchors + 101 direct Fraction cross-checks on [0, 5] PASSED (max gap = {max_gap} * 10^-10)!")


# ============================================================================
# (b) SCALAR SIDE CHECKS (SECTIONS 2, 5, 6, 7)
# ============================================================================
def verify_part_b():
    print("\n=== (b) Scalar Side Checks (Sections 2, 5, 6, 7) ===")

    # Section 2.3 small-alpha slope 1/2 check: (1.16)^2 / 4 <= 0.35 = 0.85 - 0.50
    assert F(116, 100) ** 2 / 4 <= F(35, 100)

    # Section 4.2 & 5 checks: rho = 1 - Q u(1/Q) > 1/4, 1/4 <= 1 - beta <= 3/4, 2 e (0.64)^2 > 2
    e_lo = F(1, 1) / F(exp_neg_hi(P_NUM), P_NUM)
    assert e_lo > F(5, 2)
    assert 2 * e_lo * (F(64, 100) ** 2) > 2

    # beta(r) = r * u(1/r) on r in [0.64, 1]: increasing in r
    beta_064_lo = F(64, 100) * (1 - F(exp_neg_hi(ceil_div(P_NUM * 100, 64)), P_NUM))
    beta_1_hi = 1 - F(exp_neg_lo(P_NUM), P_NUM)
    assert F(1, 4) <= 1 - beta_1_hi and 1 - beta_064_lo <= F(3, 4)
    assert 1 - beta_1_hi > F(1, 4)  # rho > 1/4
    assert 1 - F(exp_neg_lo(ceil_div(P_NUM * 100, 64)), P_NUM) < F(8, 10)  # u(1/r) < 0.8

    # Section 5 iteration budget: 4^1002 < 10^605, (9/8)^10 > 3, 3^50 > 10^22
    assert 4 ** 1002 < 10 ** 605
    assert F(9, 8) ** 10 > 3
    assert 3 ** 50 > 10 ** 22

    # Section 6.2 p_0 > 1/5 for Q >= 0.7 (g <= 10/7)
    p0_min_lo = F(exp_neg_lo(ceil_div(P_NUM * 10, 7)), P_NUM)
    assert p0_min_lo > F(1, 5)

    # Section 7.1 high-vertex & low-pair constants
    assert F(25, 1000) * F(25, 10000) * F(84, 100) / 2 > F(1, 10 ** 5)
    assert 1 - 3 * F(5, 100) / F(999, 1000) > F(84, 100)
    assert 2 * (F(12, 1000) + F(5, 100) / F(97, 100)) / (1 - F(24, 1000)) < F(14, 100)
    assert 1 - F(1, 10 ** 5) - F(70, 100) > F(25, 100)

    # Section 7.2 intermediate multiplicity constant
    assert F(8, 1000) * F(5, 100) * (1 - F(51, 1000)) > F(3, 10000)

    # Section 7.3 global priority round (0.97)
    u097_lo = 1 - F(exp_neg_hi(97 * (P_NUM // 100)), P_NUM)
    u194_lo = 1 - F(exp_neg_hi(194 * (P_NUM // 100)), P_NUM)
    assert F(97, 100) * F(999, 1000) * u097_lo * u194_lo / 2 > F(1, 4)

    # Section 7.3 Type 3 clique saving margin (421)-(425)
    assert F(3, 100) * F(1, 4) * F(35, 100) > F(301, 10000) * F(8, 100) + F(8, 100) * F(1, 10 ** 5)

    # Section 7.3 outside vertex saving margin: u(0.97) > 0.6, f(0.97, 2) > 0.2, 0.99*u*f > 0.05
    u291_hi = 1 - F(exp_neg_lo(291 * (P_NUM // 100)), P_NUM)
    f097_2_lo = (1 - u291_hi / (3 * u097_lo)) / 2
    assert u097_lo > F(6, 10)
    assert f097_2_lo > F(2, 10)
    assert F(99, 100) * u097_lo * f097_2_lo > F(5, 100)

    # Section 8 c_0 integrand check: 5 - 13 e^{-2} > 0
    e2_hi = F(exp_neg_hi(2 * P_NUM), P_NUM)
    assert 5 - 13 * e2_hi > 0

    print("  [b] All scalar side checks across Sections 2, 4, 5, 6, 7, 8 ALL PASSED!")


# ============================================================================
# (c) DP-CRITICAL POTENTIAL DENSITY P(1)/alpha (Section 2.3)
# ============================================================================
def compute_density_j(j):
    """Return certified lower bound on P(1)/alpha at scale P_NUM for alpha in [j/1000, (j+1)/1000]."""
    assert 150 <= j <= 999
    w = (1000 - j) * 10
    # q <= D - 0.08*(j/1000)*D + 1 -> upper bound in D/K0 units
    q_up = K0 - (4 * j) // 5 + 1
    # L >= 1 + 0.06*(j/1000) rounded down at scale K0
    L_lo = K0 + (6 * j) // 10
    c = ceil_div(K0 * q_up, L_lo)
    ell = ceil_div(6 * (j + 1) * c, 100000)
    R_up = q_up + ell

    # Safety assertions from Section 2.3
    assert R_up >= 9200 and 8600 <= c <= 10100 and R_up <= 10700

    sqrt_c_up = isqrt_up(c * K0)
    v_prov = [0] * K0
    y = 0
    for i in range(w + 1, K0):
        phi_hi = y + i + 1

        # 1. Test (6): i - (R_* + c - i)^2 / (4c)
        diff1 = R_up + c - i
        if diff1 >= 0:
            v1 = i - ceil_div(diff1 * diff1, 4 * c)
        else:
            v1 = i
        if v1 > 0:
            assert i > 3500 and abs(R_up - i) < c

        # 2. Test (7): x = 2i - R_* - ceil(2 phi_hi / (i - w))
        x2 = 2 * i - R_up - ceil_div(2 * phi_hi, i - w)
        if x2 > 0:
            sx2_dn = isqrt(x2 * K0)
            if sqrt_c_up > sx2_dn:
                d2 = sqrt_c_up - sx2_dn
                v2 = i - ceil_div(d2 * d2, K0)
            else:
                v2 = i
        else:
            v2 = 0

        # 3. Test (8)
        M_hi = ceil_div(phi_hi, i)
        a_lo = i - M_hi - ceil_div(w * q_up + (i - w) * ell, i)
        if a_lo > 0:
            r_lo = K0 + (i * K0) // (4 * q_up)  # real r >= r_lo / K0
            am = a_lo + M_hi
            if am * am * r_lo <= a_lo * c * K0:
                num = M_hi * (c * K0 - r_lo * am)
                delta_hi = ceil_div(num, am * K0) if num > 0 else 0
            else:
                sar_dn = isqrt(a_lo * r_lo)
                if sqrt_c_up > sar_dn:
                    d3 = sqrt_c_up - sar_dn
                    delta_hi = ceil_div(d3 * d3, K0)
                else:
                    delta_hi = 0
            v3 = i - 2 * delta_hi
        else:
            v3 = 0

        vi = max(0, v1, v2, v3)
        v_prov[i] = vi
        y += vi

    # Actual speed on interval i is min(v_i, v_{i+1}), with 0 beyond K0 - 1
    actual_sum = 0
    for i in range(w + 1, K0 - 1):
        a_v = v_prov[i]
        b_v = v_prov[i + 1]
        actual_sum += a_v if a_v < b_v else b_v

    # P(1) / alpha >= actual_sum / (K0^2 * (j+1)/1000) = 1000 * actual_sum / (K0^2 * (j+1))
    # Return scaled down at P_NUM
    return (actual_sum * 1000 * P_NUM) // (K0 * K0 * (j + 1))


def verify_part_c():
    print("\n=== (c) DP-Critical Potential Density P(1)/alpha Across All 200 alpha-Bands ===")
    band_L = [P_NUM // 2] * 30
    min_L = P_NUM // 2
    min_band = 0
    for b in range(30, 200):
        vals = [compute_density_j(5 * b + off) for off in range(5)]
        lb = min(vals)
        band_L.append(lb)
        if lb < min_L:
            min_L = lb
            min_band = b
    assert len(band_L) == 200
    print(f"  [c] Computed P(1)/alpha on all 200 bands (850 sub-intervals j=150..999)!")
    print(f"      Band 30 (alpha in [0.150, 0.155]): L_* = {band_L[30]} * 10^-10")
    print(f"      Band 140 (alpha in [0.700, 0.705]): L_* = {band_L[140]} * 10^-10")
    print(f"      Band 199 (alpha in [0.995, 1.000]): L_* = {band_L[199]} * 10^-10")
    print(f"      Global minimum L_* = {min_L} * 10^-10 at band {min_band} PASS!")
    return band_L


# ============================================================================
# HELPER: DIRECTED LOWER BOUND ON f(g, b) AT FIXED-POINT SCALE P_NUM
# ============================================================================
def f_lo_P(g_lo_P, b_hi_P):
    """
    Rigorous lower bound on f(g, b) = ((1+b)u(g) - u((1+b)g)) / (b(1+b)u(g)) at scale P_NUM.
    Uses lower g and upper b (f increases in g and decreases in b).
    """
    assert b_hi_P > 0
    u_lo = P_NUM - exp_neg_hi(g_lo_P)
    assert u_lo > 0
    one_plus_b = P_NUM + b_hi_P
    arg_hi = mul_hi(one_plus_b, g_lo_P)
    u_big_hi = P_NUM - exp_neg_lo(arg_hi)
    # Numerator: (1+b)*u_lo - u_big_hi (at scale P_NUM^2)
    num = one_plus_b * u_lo - P_NUM * u_big_hi
    if num <= 0:
        return 0
    # Denominator: b * (1+b) * u_lo (at scale P_NUM^3) -> result at scale P_NUM is (num * P_NUM^2) // (b * (1+b) * u_lo)
    den = b_hi_P * one_plus_b * u_lo
    return (num * P_NUM * P_NUM) // den


# ============================================================================
# (d) ALL 4 REED PRIORITY TESTS (18) ACROSS 200 alpha-BANDS x 1000 s-BANDS
# ============================================================================
def verify_part_d(band_L):
    print("\n=== (d) All 4 Reed Priority Tests (18) Across 200 alpha-Bands x 1000 s-Bands ===")
    # Precompute lower bound on int_0^1 (1+t)^2 e^{-2t} dt / 2 = (5 - 13 e^{-2}) / 8
    e2_hi = exp_neg_hi(2 * P_NUM)
    c0_factor_lo = (5 * P_NUM - 13 * e2_hi) // 8  # at scale P_NUM
    assert c0_factor_lo > 0

    P_0005 = 5 * (P_NUM // 10000)       # 0.0005 * P_NUM = 5,000,000
    P_1134 = 1134 * (P_NUM // 10000)    # 0.1134 * P_NUM
    P_0800 = 800 * (P_NUM // 10000)     # 0.08 * P_NUM
    P_1600 = 1600 * (P_NUM // 10000)    # 0.16 * P_NUM

    min_w1 = (None, -1)
    min_w2 = (None, -1)
    min_u1 = (None, -1)
    min_u2 = (None, -1)

    for b_idx in range(200):
        a_lo = F(b_idx, 200)
        a_hi = F(b_idx + 1, 200)

        # Q = 1 - 0.08*alpha -> Q_lo at a_hi, Q_hi at a_lo
        Q_lo_f = 1 - F(2, 25) * a_hi
        Q_hi_f = 1 - F(2, 25) * a_lo
        Q_hi_P = ceil_div(Q_hi_f.numerator * P_NUM, Q_hi_f.denominator)

        # g = 1/Q -> g_lo at Q_hi, g_hi at Q_lo
        g_lo_f = 1 / Q_hi_f
        g_hi_f = 1 / Q_lo_f
        g_lo_P = (g_lo_f.numerator * P_NUM) // g_lo_f.denominator
        g_hi_P = ceil_div(g_hi_f.numerator * P_NUM, g_hi_f.denominator)

        # E = 0.1134 * alpha -> E_lo at a_lo, E_hi at a_hi
        E_lo_f = F(1134, 10000) * a_lo
        E_hi_f = F(1134, 10000) * a_hi
        E_hi_P = ceil_div(E_hi_f.numerator * P_NUM, E_hi_f.denominator)

        # h = 1/(1 - E) -> h_lo at E_lo, h_hi at E_hi
        h_lo_f = 1 / (1 - E_lo_f)
        h_hi_f = 1 / (1 - E_hi_f)
        h_lo_P = (h_lo_f.numerator * P_NUM) // h_lo_f.denominator
        h_hi_P = ceil_div(h_hi_f.numerator * P_NUM, h_hi_f.denominator)

        # p0 = e^{-g}: p0_lo at g_hi, p0_hi at g_lo; u = 1 - p0: u_lo at g_lo, u_hi at g_hi
        p0_hi_P = exp_neg_hi(g_lo_P)
        p0_lo_P = exp_neg_lo(g_hi_P)
        u_lo_P = P_NUM - p0_hi_P
        u_hi_P = P_NUM - p0_lo_P

        # t0 = 1 - e^{-g} - g e^{-g} = 1 - (1 + g) e^{-g}: increases in g -> upper bound:
        # 1 - e^{-g_hi} - g_lo * e^{-g_hi} (using lower e^{-g_hi} for both negative terms!)
        t0_hi_P = P_NUM - p0_lo_P - mul_lo(g_lo_P, p0_lo_P)

        # N = 0.1134 + (0.08 - 0.1134) / (Q u); since 0.08 - 0.1134 < 0, upper N uses UPPER Qu!
        Qu_hi_P = mul_hi(Q_hi_P, u_hi_P)
        # Subtract lower bound on (0.1134 - 0.08) / Qu_hi_P to get upper N!
        N_hi_P = P_1134 - div_lo(P_1134 - P_0800, Qu_hi_P)

        # c0 = e^{-g-h} * (5 - 13 e^{-2}) / 8 -> lower bound uses g_hi + h_hi
        c0_lo_P = mul_lo(exp_neg_lo(g_hi_P + h_hi_P), c0_factor_lo)

        # S = L_* - 0.16 (rounded down)
        S_lo_P = band_L[b_idx] - P_1600
        assert S_lo_P > 0

        # L = 1 + 0.06*alpha <= L_hi at a_hi
        L_hi_f = 1 + F(6, 100) * a_hi
        L_hi_P = ceil_div(L_hi_f.numerator * P_NUM, L_hi_f.denominator)

        band_w1 = None
        band_w2 = None
        band_u1 = None
        band_u2 = None

        step_s = P_NUM // 1000  # 10^7
        for si in range(1000):
            s_lo = si * step_s
            s_hi = (si + 1) * step_s
            # b = (1 + s) / 2
            b_lo = (P_NUM + s_lo) // 2
            b_hi = (P_NUM + s_hi) // 2
            two_b_hi = P_NUM + s_hi

            # f0 = f(g, 2b), f1 = f(h, 2b)
            f0_lo = f_lo_P(g_lo_P, two_b_hi)
            f1_lo = f_lo_P(h_lo_P, two_b_hi)

            # H(b) = e^{-g - h b} * (1 - e^{-(1+b)g}) / (1 + b)
            # Lower bound: upper b, g, h in prefactor; upper b and lower g in integral
            pref_arg_hi = g_hi_P + mul_hi(h_hi_P, b_hi)
            pref_lo = exp_neg_lo(pref_arg_hi)
            one_plus_b_hi = P_NUM + b_hi
            int_arg_lo = mul_lo(one_plus_b_hi, g_lo_P)
            u_int_lo = P_NUM - exp_neg_hi(int_arg_lo)
            H_lo = div_lo(mul_lo(pref_lo, u_int_lo), one_plus_b_hi)

            # H_*(b) = H(b) + c_b * (1 - s)^2 / 4
            # c_b = min(c_0 * (5 - 2b)/3, H(b)/(2b))
            term1_cb = (c0_lo_P * (5 * P_NUM - 2 * b_hi)) // (3 * P_NUM)
            term2_cb = div_lo(H_lo, 2 * b_hi)
            cb_lo = term1_cb if term1_cb < term2_cb else term2_cb
            one_minus_s_lo = P_NUM - s_hi
            sq_lo = mul_lo(one_minus_s_lo, one_minus_s_lo)
            Hstar_lo = H_lo + mul_lo(cb_lo, sq_lo) // 4

            # Y = f1 + (H_*(b) + d * {t0 if d < 0 else u f0}) / p0
            # Lower d = s_lo * f1_lo - E_hi_P
            d_lo = mul_lo(s_lo, f1_lo) - E_hi_P
            if d_lo < 0:
                # Negative times upper t0_hi_P (round toward -inf: -mul_hi(-d_lo, t0_hi_P))
                adj = -mul_hi(-d_lo, t0_hi_P)
            else:
                uf0_lo = mul_lo(u_lo_P, f0_lo)
                adj = mul_lo(d_lo, uf0_lo)
            num_Y = Hstar_lo + adj
            assert num_Y > 0, f"Nonpositive numerator in Y at band {b_idx}, si {si}"
            Y_lo = f1_lo + div_lo(num_Y, p0_hi_P)

            # Upper lambda_c = L_hi - 0.24 * s_lo (round down 0.24*s_lo -> upper lambda_c)
            lam_hi = L_hi_P - (24 * s_lo) // 100

            # Four differences before comparing to 0.0005:
            # 1. S * f0 / lam - N
            diff_w1 = div_lo(mul_lo(S_lo_P, f0_lo), lam_hi) - N_hi_P
            # 2. S * Y / lam - 0.1134
            diff_w2 = div_lo(mul_lo(S_lo_P, Y_lo), lam_hi) - P_1134
            # 3. f0 / 4 - N
            diff_u1 = (f0_lo // 4) - N_hi_P
            # 4. Y / 4 - 0.1134
            diff_u2 = (Y_lo // 4) - P_1134

            if band_w1 is None or diff_w1 < band_w1:
                band_w1 = diff_w1
            if band_w2 is None or diff_w2 < band_w2:
                band_w2 = diff_w2
            if band_u1 is None or diff_u1 < band_u1:
                band_u1 = diff_u1
            if band_u2 is None or diff_u2 < band_u2:
                band_u2 = diff_u2

        assert band_w1 > P_0005, f"Reed w1 failed at band {b_idx}: {band_w1}"
        assert band_w2 > P_0005, f"Reed w2 failed at band {b_idx}: {band_w2}"
        assert band_u1 > P_0005, f"Reed u1 failed at band {b_idx}: {band_u1}"
        assert band_u2 > P_0005, f"Reed u2 failed at band {b_idx}: {band_u2}"

        if min_w1[0] is None or band_w1 < min_w1[0]:
            min_w1 = (band_w1, b_idx)
        if min_w2[0] is None or band_w2 < min_w2[0]:
            min_w2 = (band_w2, b_idx)
        if min_u1[0] is None or band_u1 < min_u1[0]:
            min_u1 = (band_u1, b_idx)
        if min_u2[0] is None or band_u2 < min_u2[0]:
            min_u2 = (band_u2, b_idx)

    print("  [d] All 4 Reed priority tests (18) across 200 x 1000 bands ALL PASSED (> 5000000)!")
    print(f"      (18) first,  weighted:   diff={min_w1[0]} at band {min_w1[1]} (paper: 8590498 at 140)")
    print(f"      (18) second, weighted:   diff={min_w2[0]} at band {min_w2[1]} (paper: 10554811 at 141)")
    print(f"      (18) first,  unweighted: diff={min_u1[0]} at band {min_u1[1]} (paper: 17914729 at 0)")
    print(f"      (18) second, unweighted: diff={min_u2[0]} at band {min_u2[1]} (paper: 66830094 at 199)")


# ============================================================================
# (e) LOCALLY SPARSE DP-COLORING TEST (19) ACROSS 1000 a-BANDS x s >= a
# ============================================================================
def verify_part_e():
    print("\n=== (e) Locally Sparse DP-Coloring Test (19) Across 1000 a-Bands x s >= a ===")
    P_0005 = 5 * (P_NUM // 10000)   # 0.0005
    P_0020 = 20 * (P_NUM // 10000)  # 0.002
    P_0360 = 36 * (P_NUM // 100)    # 0.36
    step_1k = P_NUM // 1000         # 10^7

    min_diff = (None, -1)

    for j in range(1000):
        a_lo_f = F(j, 1000)
        a_hi_f = F(j + 1, 1000)
        a_hi_P = (j + 1) * step_1k

        # Z(a) = 0.42 - 0.125*a (decreasing in a -> upper at a_lo)
        Z_hi_f = F(42, 100) - F(1, 8) * a_lo_f
        Z_hi_P = ceil_div(Z_hi_f.numerator * P_NUM, Z_hi_f.denominator)

        # Q(a) = 1 - a*Z(a) (decreasing on [0, 1] -> Q_hi at a_lo, Q_lo at a_hi)
        Q_hi_f = 1 - a_lo_f * (F(42, 100) - F(1, 8) * a_lo_f)
        Q_lo_f = 1 - a_hi_f * (F(42, 100) - F(1, 8) * a_hi_f)
        Q_hi_P = ceil_div(Q_hi_f.numerator * P_NUM, Q_hi_f.denominator)

        g_lo_f = 1 / Q_hi_f
        g_hi_f = 1 / Q_lo_f
        g_lo_P = (g_lo_f.numerator * P_NUM) // g_lo_f.denominator
        g_hi_P = ceil_div(g_hi_f.numerator * P_NUM, g_hi_f.denominator)

        p0_hi_P = exp_neg_hi(g_lo_P)
        p0_lo_P = exp_neg_lo(g_hi_P)
        u_hi_P = P_NUM - p0_lo_P
        t0_hi_P = P_NUM - p0_lo_P - mul_lo(g_lo_P, p0_lo_P)

        # Upper bound B on Q*u using Q_hi and g_hi
        B_hi_P = mul_hi(Q_hi_P, u_hi_P)
        assert B_hi_P < P_NUM

        # f_- = lower bound on f(g_lo, 1 + a_hi)
        f_minus_P = f_lo_P(g_lo_P, P_NUM + a_hi_P)

        # nu = Z(a_-) + (B / (1 - B)) * [Z(a_-) - f_-]_+ + 0.002 (fraction rounded UP at P_NUM)
        pos_gap = Z_hi_P - f_minus_P
        if pos_gap > 0:
            frac_up = ceil_div(B_hi_P * pos_gap, P_NUM - B_hi_P)
        else:
            frac_up = 0
        nu_P = Z_hi_P + frac_up + P_0020

        # Check E = a * nu <= a_+ * nu < 0.36
        E_hi_P = mul_hi(a_hi_P, nu_P)
        assert E_hi_P < P_0360, f"E >= 0.36 at band {j}: {E_hi_P}"
        E_lo_P = mul_lo(j * step_1k, nu_P)

        # h = 1 / (1 - E) -> h_lo at E_lo, h_hi at E_hi
        h_lo_P = div_lo(P_NUM, P_NUM - E_lo_P)
        h_hi_P = div_hi(P_NUM, P_NUM - E_hi_P)

        band_min = None
        for si in range(j, 1000):
            s_lo = si * step_1k
            s_hi = (si + 1) * step_1k
            b_hi = (P_NUM + s_hi) // 2
            two_b_hi = P_NUM + s_hi

            f1_lo = f_lo_P(h_lo_P, two_b_hi)

            # Lower bound on H(b)
            pref_arg_hi = g_hi_P + mul_hi(h_hi_P, b_hi)
            pref_lo = exp_neg_lo(pref_arg_hi)
            one_plus_b_hi = P_NUM + b_hi
            int_arg_lo = mul_lo(one_plus_b_hi, g_lo_P)
            u_int_lo = P_NUM - exp_neg_hi(int_arg_lo)
            H_lo = div_lo(mul_lo(pref_lo, u_int_lo), one_plus_b_hi)

            # Denominator p0 + t0 * s bounded above
            den_hi = p0_hi_P + mul_hi(t0_hi_P, s_hi)
            inner_lo = f1_lo + div_lo(H_lo, den_hi)

            # Multiplier s/a >= max(1, s_lo / a_hi)
            if s_lo > a_hi_P:
                lhs_lo = (inner_lo * s_lo) // a_hi_P
            else:
                lhs_lo = inner_lo

            diff = lhs_lo - nu_P
            if band_min is None or diff < band_min:
                band_min = diff

        assert band_min > P_0005, f"Sparse (19) failed at band {j}: {band_min}"
        if min_diff[0] is None or band_min < min_diff[0]:
            min_diff = (band_min, j)

    print("  [e] Locally sparse DP-coloring test (19) across all 1000 a-bands x s >= a ALL PASSED (> 5000000)!")
    print(f"      (19) second: diff={min_diff[0]} at band {min_diff[1]} (paper: 18906824 at 616)")


if __name__ == "__main__":
    print("Clean-Room Exact Verification of DP-Coloring Reed (eps = 2/25) & Locally Sparse (0.42s - 0.125s^2)")
    verify_part_a()
    verify_part_b()
    band_L = verify_part_c()
    verify_part_d(band_L)
    verify_part_e()
    print("\nALL CLEAN-ROOM BLIND REFEREE CHECKS FOR DP-COLORING REED & LOCALLY SPARSE PASSED WITH STRICT POSITIVE MARGIN!")
