#!/usr/bin/env python3
"""Clean-room, zero-float, stdlib-only blind referee verifier for Moonshot 35 Step 1.

Independently verifies:
  0.38068489175 < c < 0.380854886788634381
for Erdos's minimum overlap constant c = C_{1b}.

Design choices independent from any reference verifier:
- Zero floating-point literals, calls, or true divisions anywhere.
- Higher trig precision (P_TRIG = 2**96) and 16-term Taylor series.
- Interval-bounded exact integer calculation for operator norm bound S.
- Upper bound uses autocorrelation identity K_k = Q * A_k - S_k via prefix sums
  and GMP mpn_mul, cross-checked by full symmetry S_k == S_{-k}, exact sum
  checksums, and direct naive recomputation at the peak, neighbors, and samples.

Usage:
    python3 verify_overlap_blind.py /path/to/codex_step1
"""

import array
import ctypes
import ctypes.util
import json
import lzma
from math import isqrt
import multiprocessing
import os
import resource
import sys
import time

# ---------------------------------------------------------------------------
# Exact integer constants
# ---------------------------------------------------------------------------
S_SCALE = 10 ** 15
S_SQ = S_SCALE * S_SCALE
S_CU = S_SQ * S_SCALE

P_TRIG = 1 << 96
TAYLOR_TERMS = 16

DELTA_NUM = 1
DELTA_DEN = 10 ** 14

B0_NUM = 380685
B0_DEN = 10 ** 6

BSTAR_NUM = 1522739567
BSTAR_DEN = 4000000000

M0_NUM = 45
M0_DEN = 10000

V0_NUM = 63
V0_DEN = 10000

T0_RAW = 3140000000000000

ETA0_NUM = 4
ETA0_DEN = 10 ** 6

EPS_NUM = 77
EPS_DEN = 10 ** 6

GUARD_FREQS = (
    3140000000000000,
    25000000000000000,
    30000000000000000,
    27500000000000000,
    23000000000000000,
    35750000000000000,
)
FREQ_TO_COORD = {f: idx for idx, f in enumerate(GUARD_FREQS)}

BOX_INIT = (
    (384 * (10 ** 12), 395 * (10 ** 12)),
    (-S_SCALE, S_SCALE),
    (-S_SCALE, S_SCALE),
    (-S_SCALE, S_SCALE),
    (-S_SCALE, S_SCALE),
    (-S_SCALE, S_SCALE),
)

PRELIM_SPECS = (
    ("odd1", 2400, (M0_NUM, M0_DEN), (5, 100)),
    ("odd2", 2400, (5, 100), (1, 1)),
    ("V3", 7000, (-M0_NUM, M0_DEN), (M0_NUM, M0_DEN)),
    ("low", 6000, (-M0_NUM, M0_DEN), (M0_NUM, M0_DEN)),
    ("high", 5400, (-M0_NUM, M0_DEN), (M0_NUM, M0_DEN)),
)
PRE_MESH = 2400
GUARD_MESH = 2400

UPPER_N = 3506176
UPPER_Q = 1 << 53
UPPER_TARGET_NUM = 380854886788634381
UPPER_TARGET_DEN = 10 ** 18

K_MULT = 18 * 60  # 1080


# ---------------------------------------------------------------------------
# Basic exact helpers
# ---------------------------------------------------------------------------
def fail(msg):
    raise AssertionError(msg)


def req_int(x, label):
    if not isinstance(x, int) or isinstance(x, bool):
        fail(f"expected int for {label}, got {type(x).__name__}")
    return x


def ceil_div(a, b):
    if b <= 0:
        fail("ceil_div denominator must be positive")
    return (a + b - 1) // b


def int_factorial(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


FACT_31 = int_factorial(31)


def is_pow2(x):
    return x > 0 and (x & (x - 1)) == 0


def log2_pow2(x):
    if not is_pow2(x):
        fail(f"expected power of two, got {x}")
    return x.bit_length() - 1


def format_floor_dec(num, den, digits):
    if den <= 0:
        fail("denominator must be positive")
    neg = num < 0
    if neg:
        num = -num
        q = ceil_div(num, den)
        # print exact floor of negative number
        scale = 10 ** digits
        scaled = -ceil_div(num * scale, den)
        ip = (-scaled) // scale
        fp = (-scaled) % scale
        return f"-{ip}.{fp:0{digits}d}"
    scale = 10 ** digits
    scaled = (num * scale) // den
    return f"{scaled // scale}.{scaled % scale:0{digits}d}"


# ---------------------------------------------------------------------------
# Exact trigonometry and cubic Bernstein interpolation
# ---------------------------------------------------------------------------
def check_trig_constants(n):
    if 6 * (2 * n + 1) * 2 >= P_TRIG:
        fail(f"P_TRIG too small for induction at n={n}")
    if 20 * (n + 1) * DELTA_DEN > P_TRIG * DELTA_NUM:
        fail(f"delta too small for error bound at n={n}")


def cos_sin_unit_samples(t_raw, n):
    """Return (cos_vals, sin_n, err_unit) for u = t/n.

    cos_vals has length 2*n + 2 for indices j = 0 .. 2*n + 1, scaled by P_TRIG.
    Each sample has error <= 6*j / P_TRIG.
    err_unit bounds |interp_err| + |sample_amp_err| in units of 1/P_TRIG.
    """
    denom = n * S_SCALE
    if t_raw <= 0 or 2 * t_raw > denom:
        fail(f"frequency out of range (0, n/2]: t_raw={t_raw}, n={n}")

    # Alternating series bound: omitted terms in both cos and sin are strictly
    # bounded by u^(2*TAYLOR_TERMS - 1) / (2*TAYLOR_TERMS - 1)!.
    # Check u^31 / 31! < 1 / P_TRIG.
    p_num = t_raw ** 31
    p_den = denom ** 31
    if p_num * P_TRIG >= FACT_31 * p_den:
        fail(f"Taylor remainder exceeds 1/P_TRIG at t_raw={t_raw}, n={n}")

    # Compute exact integer floors of Taylor sums using exact integer power accumulation.
    # cos(u) = sum_{k=0}^{TAYLOR_TERMS-1} (-1)^k * u^(2k) / (2k)!
    # sin(u) = sum_{k=0}^{TAYLOR_TERMS-1} (-1)^k * u^(2k+1) / (2k+1)!
    # Accumulate over common denominator denom^(2*TAYLOR_TERMS - 1) * (2*TAYLOR_TERMS - 1)!.
    max_exp = 2 * TAYLOR_TERMS - 1
    d_pow = denom ** max_exp
    f_max = int_factorial(max_exp)
    common = d_pow * f_max

    cos_num = 0
    sin_num = 0
    u_pow_num = 1
    u_pow_den = 1
    fact = 1
    for m in range(max_exp + 1):
        if m > 0:
            u_pow_num *= t_raw
            u_pow_den *= denom
            fact *= m
        term = u_pow_num * (d_pow // u_pow_den) * (f_max // fact)
        if (m & 1) == 0:
            k = m >> 1
            if (k & 1) == 0:
                cos_num += term
            else:
                cos_num -= term
        else:
            k = m >> 1
            if (k & 1) == 0:
                sin_num += term
            else:
                sin_num -= term

    c1 = (cos_num * P_TRIG) // common
    s1 = (sin_num * P_TRIG) // common

    # Propagate complex rotation z_{j+1} = z_j * z_1, flooring each component.
    size = 2 * n + 2
    cos_vals = [0] * size
    c = P_TRIG
    s = 0
    sin_n = 0
    cos_vals[0] = c
    for j in range(1, size):
        nc = (c * c1 - s * s1) // P_TRIG
        ns = (c * s1 + s * c1) // P_TRIG
        c = nc
        s = ns
        cos_vals[j] = c
        if j == n:
            sin_n = s

    # Quartic interpolation remainder <= (t/n)^4 / 24 in real units.
    delta_p = ceil_div(DELTA_NUM * P_TRIG, DELTA_DEN)
    interp_p = ceil_div((t_raw ** 4) * P_TRIG, 24 * (denom ** 4))
    err_unit = delta_p + interp_p
    return cos_vals, sin_n, err_unit


def build_cos_ctrls(cos_vals, n_cells):
    """Return length-n_cells list of 4-tuples: 18 * Bernstein controls on [0, 1].

    Uses even symmetry at index -1: cos(-u) == cos(u) == cos_vals[1].
    """
    out = [None] * n_cells
    for i in range(n_cells):
        a = cos_vals[1] if i == 0 else cos_vals[i - 1]
        b = cos_vals[i]
        c = cos_vals[i + 1]
        d = cos_vals[i + 2]
        out[i] = (
            18 * b,
            15 * b + 6 * c - 2 * a - d,
            6 * b + 15 * c - a - 2 * d,
            18 * c,
        )
    return out


def split_cubic_scaled(a, b, c, d):
    """De Casteljau split multiplied by 8 (exact integer)."""
    m = a + 3 * b + 3 * c + d
    left = (8 * a, 4 * (a + b), 2 * (a + 2 * b + c), m)
    right = (m, 2 * (b + 2 * c + d), 4 * (c + d), 8 * d)
    return left, right


def pos_sum_cell(c0, c1, c2, c3, depth):
    """Upper bound on 4 * integral_0^1 max(p(v), 0) dv in same integer units."""
    if c0 >= 0 and c1 >= 0 and c2 >= 0 and c3 >= 0:
        return c0 + c1 + c2 + c3
    if c0 <= 0 and c1 <= 0 and c2 <= 0 and c3 <= 0:
        return 0
    if depth == 0:
        s = 0
        if c0 > 0:
            s += c0
        if c1 > 0:
            s += c1
        if c2 > 0:
            s += c2
        if c3 > 0:
            s += c3
        return s
    left, right = split_cubic_scaled(c0, c1, c2, c3)
    sl = pos_sum_cell(left[0], left[1], left[2], left[3], depth - 1)
    sr = pos_sum_cell(right[0], right[1], right[2], right[3], depth - 1)
    return ceil_div(sl + sr, 16)


def validate_row_common(row, n, allow_pair, label):
    if not isinstance(row, dict):
        fail(f"{label}: row must be dict")
    req_keys = {"abcd", "d", "waves", "sub", "chords", "goals"}
    if allow_pair:
        req_keys = req_keys | {"B", "pair"}
    if set(row.keys()) != req_keys:
        fail(f"{label}: unexpected keys {sorted(row.keys())}")

    abcd = row["abcd"]
    if not isinstance(abcd, list) or len(abcd) != 4:
        fail(f"{label}: abcd must have len 4")
    a, gamma, h, beta = (req_int(v, f"{label}.abcd") for v in abcd)
    if gamma > 0:
        fail(f"{label}: gamma must be <= 0")

    d0 = req_int(row["d"], f"{label}.d")
    if d0 <= 0 or n % d0 != 0:
        fail(f"{label}: invalid d={d0} for mesh n={n}")

    waves = row["waves"]
    if not isinstance(waves, list):
        fail(f"{label}: waves must be list")
    for idx, w in enumerate(waves):
        if not isinstance(w, list) or len(w) != 4:
            fail(f"{label}.waves[{idx}]: bad length")
        t_r, wt, u, v = (req_int(x, f"{label}.waves[{idx}]") for x in w)
        if t_r <= 0 or 2 * t_r > n * S_SCALE:
            fail(f"{label}.waves[{idx}]: bad frequency {t_r}")
        if wt < 0:
            fail(f"{label}.waves[{idx}]: negative weight {wt}")

    subs = row["sub"]
    if not isinstance(subs, list):
        fail(f"{label}: sub must be list")
    for idx, sb in enumerate(subs):
        if not isinstance(sb, list) or len(sb) != 3:
            fail(f"{label}.sub[{idx}]: bad length")
        k, ci, sw = (req_int(x, f"{label}.sub[{idx}]") for x in sb)
        if k < 2 or k > 6 or sw < 0 or ci < 0 or (ci + 1) * k > 2 * d0:
            fail(f"{label}.sub[{idx}]: invalid entry {(k, ci, sw)} for d={d0}")

    chords = row["chords"]
    if not isinstance(chords, list):
        fail(f"{label}: chords must be list")
    for idx, ch in enumerate(chords):
        if not isinstance(ch, list) or len(ch) != 7:
            fail(f"{label}.chords[{idx}]: bad length")
        t_r, lo, hi, R, p, q, e = (req_int(x, f"{label}.chords[{idx}]") for x in ch)
        if t_r <= 0 or 2 * t_r > n * S_SCALE:
            fail(f"{label}.chords[{idx}]: bad frequency {t_r}")
        if lo > hi or R < 0 or p < 0 or q < 0 or e < 0:
            fail(f"{label}.chords[{idx}]: invalid parameters")

    goals = row["goals"]
    if not isinstance(goals, list):
        fail(f"{label}: goals must be list")
    for idx, gl in enumerate(goals):
        if not isinstance(gl, list) or len(gl) != 3:
            fail(f"{label}.goals[{idx}]: bad length")
        t_r, R, gw = (req_int(x, f"{label}.goals[{idx}]") for x in gl)
        if t_r <= 0 or 2 * t_r > n * S_SCALE or gw < 0:
            fail(f"{label}.goals[{idx}]: invalid goal")

    if allow_pair:
        pairs = row["pair"]
        if not isinstance(pairs, list):
            fail(f"{label}: pair must be list")
        for idx, pr in enumerate(pairs):
            if not isinstance(pr, list) or len(pr) != 6:
                fail(f"{label}.pair[{idx}]: bad length")
            pi, pj, b0, b1, b2, b3 = (req_int(x, f"{label}.pair[{idx}]") for x in pr)
            if pi < 0 or pj < 0 or pi + pj + 2 > 2 * d0:
                fail(f"{label}.pair[{idx}]: invalid cell indices {(pi, pj)} for d={d0}")
            if b0 < 0 or b1 < 0 or b2 < 0 or b3 < 0:
                fail(f"{label}.pair[{idx}]: negative Bernstein coefficient")


def assemble_kernels_and_bounds(row, n, trig_cache, m_lo, m_hi, is_guard, label):
    """Build exact Bernstein controls for X, W, Z on mesh n and compute (L_lo_H, F_hi_H, T_hi_H, G_lo_H, H_s)."""
    H_s = K_MULT * S_CU * P_TRIG * n * n
    Hs_over_s = H_s // S_SCALE
    Hs_over_s2 = H_s // S_SQ
    Hs_over_s3 = H_s // S_CU
    fac_X = 60 * S_SQ * n * n
    fac_W = 60 * S_SCALE * n * n
    fac_Z = 60 * n * n
    delta_p = ceil_div(DELTA_NUM * P_TRIG, DELTA_DEN)

    a_raw, gamma_raw, h_raw, beta_raw = row["abcd"]
    d0 = row["d"]
    n2 = 2 * n

    # Initialize X with 2*(a + gamma*y^2) on [0, 2]
    x_c0 = [0] * n2
    x_c1 = [0] * n2
    x_c2 = [0] * n2
    x_c3 = [0] * n2

    a_term = 2 * a_raw * Hs_over_s
    g_fac = 2 * gamma_raw * 6 * 60 * S_SQ * P_TRIG  # (18/3) * 60 = 360
    for i in range(n2):
        ii = i * i
        x_c0[i] = a_term + g_fac * (3 * ii)
        x_c1[i] = a_term + g_fac * (3 * ii + 2 * i)
        x_c2[i] = a_term + g_fac * (3 * ii + 4 * i + 1)
        x_c3[i] = a_term + g_fac * (3 * (i + 1) * (i + 1))

    # Initialize W with h, Z with 4*beta on [0, 1]
    h_term = h_raw * Hs_over_s
    w_c0 = [h_term] * n
    w_c1 = [h_term] * n
    w_c2 = [h_term] * n
    w_c3 = [h_term] * n

    has_z = (beta_raw != 0) or (len(row["goals"]) > 0) or any(w[3] != 0 for w in row["waves"])
    if has_z:
        z_term = 4 * beta_raw * Hs_over_s
        z_c0 = [z_term] * n
        z_c1 = [z_term] * n
        z_c2 = [z_term] * n
        z_c3 = [z_term] * n
    else:
        z_c0 = z_c1 = z_c2 = z_c3 = None

    err_X = 0
    err_W = 0
    err_Z = 0

    def get_trig(t_raw):
        entry = trig_cache.get(t_raw)
        if entry is None:
            cos_vals, sin_n, err_unit = cos_sin_unit_samples(t_raw, n)
            ctrls_2n = build_cos_ctrls(cos_vals, n2)
            entry = (ctrls_2n, sin_n, err_unit)
            trig_cache[t_raw] = entry
        return entry

    # Scalar lower bound L in units of 1/H_s
    # Initial: a + gamma*(2/3 + m^2/2) + beta*m
    if is_guard:
        if m_lo != (0, 1) or m_hi != (0, 1):
            fail("guard must evaluate L(0)")
        L_lo = a_raw * Hs_over_s + (2 * gamma_raw * Hs_over_s) // 3
    else:
        def eval_L_init(m_pair):
            mn, md = m_pair
            m_quad = (gamma_raw * Hs_over_s * mn * mn) // (2 * md * md)
            m_lin = (beta_raw * Hs_over_s * mn) // md
            return a_raw * Hs_over_s + (2 * gamma_raw * Hs_over_s) // 3 + m_quad + m_lin
        L_lo = min(eval_L_init(m_lo), eval_L_init(m_hi))

    # Add waves
    for t_r, wt, u, v in row["waves"]:
        if wt == 0:
            continue
        ctrls_2n, sin_n, err_unit = get_trig(t_r)

        # L contribution: -w * (sigma_t^2 + u^2 + v^2)
        sig_hi_num = (abs(sin_n) + delta_p) ** 2 * S_SQ
        sig_hi_den = t_r * t_r * P_TRIG * P_TRIG
        L_lo -= ceil_div(wt * Hs_over_s * sig_hi_num, sig_hi_den)
        L_lo -= wt * (u * u + v * v) * Hs_over_s3

        # X: -2*w*cos(t*y)
        cx = -2 * wt * fac_X
        err_X += 2 * wt * fac_X * 18 * err_unit
        for i in range(n2):
            c0, c1, c2, c3 = ctrls_2n[i]
            x_c0[i] += cx * c0
            x_c1[i] += cx * c1
            x_c2[i] += cx * c2
            x_c3[i] += cx * c3

        # W: -4*w*u*cos(t*(1-x)) (reversed cell order & reversed control order)
        if u != 0:
            cw = -4 * wt * u * fac_W
            err_W += abs(cw) * 18 * err_unit
            for i in range(n):
                c0, c1, c2, c3 = ctrls_2n[n - 1 - i]
                w_c0[i] += cw * c3
                w_c1[i] += cw * c2
                w_c2[i] += cw * c1
                w_c3[i] += cw * c0

        # Z: -4*w*v*t*cos(t*(1-x))
        if v != 0:
            cz = -4 * wt * v * t_r * fac_Z
            err_Z += abs(cz) * 18 * err_unit
            for i in range(n):
                c0, c1, c2, c3 = ctrls_2n[n - 1 - i]
                z_c0[i] += cz * c3
                z_c1[i] += cz * c2
                z_c2[i] += cz * c1
                z_c3[i] += cz * c0

    # Add chords
    for t_r, lo, hi, R, p, q, e in row["chords"]:
        ctrls_2n, sin_n, err_unit = get_trig(t_r)

        # L contribution: p*(sigma_t^2 + l*r - R^2) + q*l - e*r
        if p != 0:
            abs_s_lo = max(0, abs(sin_n) - delta_p)
            sig_lo_num = abs_s_lo * abs_s_lo * S_SQ
            sig_lo_den = t_r * t_r * P_TRIG * P_TRIG
            L_lo += (p * Hs_over_s * sig_lo_num) // sig_lo_den
            L_lo += p * (lo * hi - R * R) * Hs_over_s3
        L_lo += (q * lo - e * hi) * Hs_over_s2

        # X: +2*p*cos(t*y)
        if p != 0:
            cx = 2 * p * fac_X
            err_X += cx * 18 * err_unit
            for i in range(n2):
                c0, c1, c2, c3 = ctrls_2n[i]
                x_c0[i] += cx * c0
                x_c1[i] += cx * c1
                x_c2[i] += cx * c2
                x_c3[i] += cx * c3

        # W: +2*(p*(l+r) + q - e)*cos(t*(1-x))
        cw_raw = 2 * (p * (lo + hi) + S_SCALE * (q - e))
        if cw_raw != 0:
            cw = cw_raw * fac_W
            err_W += abs(cw) * 18 * err_unit
            for i in range(n):
                c0, c1, c2, c3 = ctrls_2n[n - 1 - i]
                w_c0[i] += cw * c3
                w_c1[i] += cw * c2
                w_c2[i] += cw * c1
                w_c3[i] += cw * c0

    # Add goals
    for t_r, R, gw in row["goals"]:
        if gw == 0:
            continue
        ctrls_2n, _, err_unit = get_trig(t_r)
        L_lo += gw * R * Hs_over_s2
        cz = 2 * gw * t_r * S_SCALE * fac_Z
        err_Z += cz * 18 * err_unit
        for i in range(n):
            c0, c1, c2, c3 = ctrls_2n[n - 1 - i]
            z_c0[i] += cz * c3
            z_c1[i] += cz * c2
            z_c2[i] += cz * c1
            z_c3[i] += cz * c0

    # Add subadditivity dilation cuts (exact constants per cell)
    q_sub = n // d0
    for k, ci, sw in row["sub"]:
        if sw == 0:
            continue
        add_pos = 2 * sw * k * Hs_over_s
        add_neg = 2 * sw * (Hs_over_s // k)
        if add_neg * k != 2 * sw * Hs_over_s:
            fail(f"{label}: inexact sub division by k={k}")
        s0 = ci * q_sub
        s1 = (ci + 1) * q_sub
        for i in range(s0, s1):
            x_c0[i] += add_pos
            x_c1[i] += add_pos
            x_c2[i] += add_pos
            x_c3[i] += add_pos
        d_s0 = s0 * k
        d_s1 = s1 * k
        for i in range(d_s0, d_s1):
            x_c0[i] -= add_neg
            x_c1[i] -= add_neg
            x_c2[i] -= add_neg
            x_c3[i] -= add_neg

    # Add pair cubic Bernstein subadditivity cuts (exact integer splits)
    if "pair" in row and len(row["pair"]) > 0:
        depth_pos = log2_pow2(q_sub)
        div_neg = 16 * (q_sub ** 3)
        if Hs_over_s % div_neg != 0:
            fail(f"{label}: Hs_over_s not divisible by 16*(n/d)^3")
        unit_pos = Hs_over_s // (q_sub ** 3)
        unit_neg = Hs_over_s // div_neg
        for pi, pj, b0, b1, b2, b3 in row["pair"]:
            # Positive contributions on cell pi and cell pj
            segs = [(b0, b1, b2, b3)]
            for _ in range(depth_pos):
                nxt = []
                for s_c0, s_c1, s_c2, s_c3 in segs:
                    lc, rc = split_cubic_scaled(s_c0, s_c1, s_c2, s_c3)
                    nxt.append(lc)
                    nxt.append(rc)
                segs = nxt
            base_i = pi * q_sub
            base_j = pj * q_sub
            for off, (sc0, sc1, sc2, sc3) in enumerate(segs):
                v0 = sc0 * unit_pos
                v1 = sc1 * unit_pos
                v2 = sc2 * unit_pos
                v3 = sc3 * unit_pos
                ii = base_i + off
                x_c0[ii] += v0
                x_c1[ii] += v1
                x_c2[ii] += v2
                x_c3[ii] += v3
                jj = base_j + off
                x_c0[jj] += v0
                x_c1[jj] += v1
                x_c2[jj] += v2
                x_c3[jj] += v3

            # Negative contribution -B(u)/2 split across cells pi+pj and pi+pj+1
            neg_segs = []
            for sc0, sc1, sc2, sc3 in segs:
                lc, rc = split_cubic_scaled(sc0, sc1, sc2, sc3)
                neg_segs.append(lc)
                neg_segs.append(rc)
            base_sum = (pi + pj) * q_sub
            for off, (sc0, sc1, sc2, sc3) in enumerate(neg_segs):
                kk = base_sum + off
                x_c0[kk] -= sc0 * unit_neg
                x_c1[kk] -= sc1 * unit_neg
                x_c2[kk] -= sc2 * unit_neg
                x_c3[kk] -= sc3 * unit_neg

    # Upper bound on F = (1/2) * integral_0^1 |W| = integral_0^1 W_+ - (1/2) * integral_0^1 W
    w_pos_total = 0
    w_sum_total = 0
    for i in range(n):
        c0, c1, c2, c3 = w_c0[i], w_c1[i], w_c2[i], w_c3[i]
        w_pos_total += pos_sum_cell(c0, c1, c2, c3, 2)
        w_sum_total += c0 + c1 + c2 + c3
    F_hi = ceil_div(2 * w_pos_total - w_sum_total, 8 * n) + ceil_div(err_W, 2)

    # Upper bound on T
    if not has_z:
        x_pos_total = 0
        for i in range(n2):
            x_pos_total += pos_sum_cell(x_c0[i], x_c1[i], x_c2[i], x_c3[i], 2)
        T_hi = ceil_div(x_pos_total, 4 * n) + 2 * err_X
    else:
        t_total = 0
        for i in range(n):
            j = n2 - 1 - i
            a0, a1, a2, a3 = x_c0[i], x_c1[i], x_c2[i], x_c3[i]
            b0, b1, b2, b3 = x_c3[j], x_c2[j], x_c1[j], x_c0[j]
            z0, z1, z2, z3 = z_c0[i], z_c1[i], z_c2[i], z_c3[i]
            t_total += a0 + b0 + max(abs(a0) + abs(b0), abs(z0))
            t_total += a1 + b1 + max(abs(a1) + abs(b1), abs(z1))
            t_total += a2 + b2 + max(abs(a2) + abs(b2), abs(z2))
            t_total += a3 + b3 + max(abs(a3) + abs(b3), abs(z3))
        T_hi = ceil_div(t_total, 8 * n) + 2 * err_X + err_Z

    if T_hi <= 0:
        fail(f"{label}: expected positive T_hi, got {T_hi}")

    # Cellwise lower bound on G(x) = |X(x)| + |X(2-x)| for 0 <= i < n
    G_lo = None
    if not has_z:
        G_lo = [0] * n
        for i in range(n):
            j = n2 - 1 - i
            lo1 = min(x_c0[i], x_c1[i], x_c2[i], x_c3[i])
            hi1 = max(x_c0[i], x_c1[i], x_c2[i], x_c3[i])
            g1 = max(0, lo1 - err_X, -hi1 - err_X)
            lo2 = min(x_c0[j], x_c1[j], x_c2[j], x_c3[j])
            hi2 = max(x_c0[j], x_c1[j], x_c2[j], x_c3[j])
            g2 = max(0, lo2 - err_X, -hi2 - err_X)
            G_lo[i] = g1 + g2

    return L_lo, F_hi, T_hi, G_lo, H_s


# ---------------------------------------------------------------------------
# Guard certification (parallelizable per worker)
# ---------------------------------------------------------------------------
_W_GUARDS = None
_W_G0 = None
_W_ETA0_LO = None
_W_HS = None
_W_HS_OVER_S3 = None


def _init_guard_worker(guards, g0_lo, eta0_lo, H_s):
    global _W_GUARDS, _W_G0, _W_ETA0_LO, _W_HS, _W_HS_OVER_S3
    _W_GUARDS = guards
    _W_G0 = g0_lo
    _W_ETA0_LO = eta0_lo
    _W_HS = H_s
    _W_HS_OVER_S3 = H_s // S_CU


def _certify_guard(g_idx):
    n = GUARD_MESH
    g = _W_GUARDS[g_idx]
    label = f"guard[{g_idx}]"
    validate_row_common(g, n, True, label)

    a_raw, gamma_raw, h_raw, beta_raw = g["abcd"]
    if beta_raw != 0:
        fail(f"{label}: beta must be 0")
    if len(g["goals"]) != 0:
        fail(f"{label}: goals must be empty")
    if len(g["sub"]) != 0:
        fail(f"{label}: sub must be empty")

    waves = g["waves"]
    if len(waves) == 0:
        fail(f"{label}: waves must be nonempty")
    for idx, w in enumerate(waves):
        if w[1] <= 0 or w[3] != 0:
            fail(f"{label}.waves[{idx}]: must have w>0 and v==0")

    chords = g["chords"]
    if len(chords) == 0:
        fail(f"{label}: chords must be nonempty")
    seen_coords = set()
    for idx, ch in enumerate(chords):
        t_r, lo, hi, R, p, q, e = ch
        if R != 0:
            fail(f"{label}.chords[{idx}]: R must be 0")
        if t_r not in FREQ_TO_COORD:
            fail(f"{label}.chords[{idx}]: unknown chord frequency {t_r}")
        cid = FREQ_TO_COORD[t_r]
        if cid in seen_coords:
            fail(f"{label}.chords[{idx}]: duplicate chord frequency {t_r}")
        seen_coords.add(cid)

    # Validate B matrix shape and integer entries
    m = len(chords) + 1
    nw = len(waves)
    B_mat = g["B"]
    if not isinstance(B_mat, list) or len(B_mat) != m:
        fail(f"{label}: B must have {m} rows")
    for r_i, brow in enumerate(B_mat):
        if not isinstance(brow, list) or len(brow) != nw:
            fail(f"{label}: B[{r_i}] must have {nw} cols")
        for c_i, val in enumerate(brow):
            req_int(val, f"{label}.B[{r_i}][{c_i}]")

    # Compute rigorous upper bound S_num/s^2 >= ||MM^T||_F using interval arithmetic
    rhos = [ch[4] for ch in chords] + [ceil_div(-gamma_raw, 2)]
    ws = [w[1] for w in waves]
    K_INT = 1 << 64
    K_INT_SQ = K_INT * K_INT
    # Precompute scaled B[j][i] for exact floor quotients
    gram_total_hi = 0
    for j in range(m):
        bj = B_mat[j]
        rho_j = rhos[j]
        for k in range(j, m):
            bk = B_mat[k]
            rho_k = rhos[k]
            lo_sum = 0
            for i in range(nw):
                lo_sum += (bj[i] * bk[i] * K_INT) // ws[i]
            # Exact sum * K_INT is in [lo_sum, lo_sum + nw)
            abs_hi = abs(lo_sum)
            hi_cand = abs(lo_sum + nw)
            if hi_cand > abs_hi:
                abs_hi = hi_cand
            term = rho_j * rho_k * abs_hi * abs_hi
            if j < k:
                gram_total_hi += 2 * term
            else:
                gram_total_hi += term
    norm2_hi = ceil_div(gram_total_hi, K_INT_SQ)
    S_num = isqrt(norm2_hi) + 1
    if S_num >= S_SQ:
        fail(f"{label}: operator norm bound S >= 1 (S_num={S_num})")
    one_minus_S = S_SQ - S_num

    # Build kernels and trig cache
    trig_cache = {}
    L0_lo, F_hi, T_hi, G_lo, H_s = assemble_kernels_and_bounds(
        g, n, trig_cache, (0, 1), (0, 1), True, label
    )
    if H_s != _W_HS:
        fail(f"{label}: H_s mismatch")

    # Compute exact residual bounds r_{ji} in units of 1/R_SCALE where R_SCALE = 18 * P_TRIG * s^2
    R_SCALE = 18 * P_TRIG * S_SQ
    rho_r2_sum = [0] * n
    for j in range(m):
        rho_j = rhos[j]
        if rho_j == 0:
            continue
        if j < len(chords):
            rc0 = [0] * n
            rc1 = [0] * n
            rc2 = [0] * n
            rc3 = [0] * n
            tau_r = chords[j][0]
            ctrls_2n, _, err_unit = trig_cache[tau_r]
            coef = 2 * tau_r * S_SCALE
            err_r = coef * 18 * err_unit
            for i in range(n):
                c0, c1, c2, c3 = ctrls_2n[n - 1 - i]
                rc0[i] = coef * c3
                rc1[i] = coef * c2
                rc2[i] = coef * c1
                rc3[i] = coef * c0
        else:
            rc0 = [4 * R_SCALE] * n
            rc1 = [4 * R_SCALE] * n
            rc2 = [4 * R_SCALE] * n
            rc3 = [4 * R_SCALE] * n
            err_r = 0

        brow = B_mat[j]
        for wi in range(nw):
            bij = brow[wi]
            if bij == 0:
                continue
            t_r = waves[wi][0]
            ctrls_2n, _, err_unit = trig_cache[t_r]
            coef = -2 * bij * t_r
            err_r += abs(coef) * 18 * err_unit
            for i in range(n):
                c0, c1, c2, c3 = ctrls_2n[n - 1 - i]
                rc0[i] += coef * c3
                rc1[i] += coef * c2
                rc2[i] += coef * c1
                rc3[i] += coef * c0

        for i in range(n):
            mx = max(abs(rc0[i]), abs(rc1[i]), abs(rc2[i]), abs(rc3[i])) + err_r
            rho_r2_sum[i] += rho_j * mx * mx

    # Compute lambda_i >= 0 in units of 1/H_s satisfying (10)
    # EPS_NUM * s * (60*s*n^2)^2 * sum_j rho_j r_{ji}^2
    #   <= EPS_DEN * one_minus_S * (g_i + lambda_i) * (g_{0i} + eta0_lo)
    num_mult = EPS_NUM * 3600 * S_CU * (n ** 4)
    den_mult = EPS_DEN * one_minus_S
    g0_lo = _W_G0
    eta0_lo = _W_ETA0_LO

    lam_sum_weighted = 0
    lam_max = 0
    for i in range(n):
        num = num_mult * rho_r2_sum[i]
        den = den_mult * (g0_lo[i] + eta0_lo)
        needed = ceil_div(num, den)
        lam_i = needed - G_lo[i]
        if lam_i < 0:
            lam_i = 0
        if lam_i > lam_max:
            lam_max = lam_i
        w_i = min((i + 1) * B0_DEN, B0_NUM * n)
        lam_sum_weighted += lam_i * w_i

    m_lam_1 = ceil_div(lam_sum_weighted, 2 * n * n * B0_DEN)
    m_lam_2 = ceil_div(lam_max * (4 * B0_NUM - B0_DEN), 4 * B0_DEN)
    m_lam = m_lam_1 if m_lam_1 < m_lam_2 else m_lam_2

    a_lo = L0_lo - F_hi
    c_num = (a_lo - m_lam) * BSTAR_DEN - BSTAR_NUM * T_hi
    c_s3 = c_num // (BSTAR_DEN * _W_HS_OVER_S3)

    # Exact integer polynomial coefficients for s^3 * F_r(x / s)
    quad_a = [0] * 6
    quad_b = [0] * 6
    for t_r, lo, hi, R, p, q, e in chords:
        cid = FREQ_TO_COORD[t_r]
        quad_a[cid] += -p
        quad_b[cid] += p * (lo + hi) + S_SCALE * (q - e)
        c_s3 += -p * lo * hi - S_SCALE * (q * lo - e * hi)

    return g_idx, c_s3, quad_a, quad_b, T_hi, S_num


# ---------------------------------------------------------------------------
# Tree covering verification (all 1,383 leaves)
# ---------------------------------------------------------------------------
def is_internal_node(node):
    return (
        isinstance(node, list)
        and len(node) == 4
        and isinstance(node[0], int)
        and not isinstance(node[0], bool)
        and isinstance(node[1], int)
        and not isinstance(node[1], bool)
        and isinstance(node[2], list)
        and isinstance(node[3], list)
    )


def verify_tree(tree, guard_polys):
    n_guards = len(guard_polys)
    stack = [(tree, list(BOX_INIT))]
    leaf_count = 0
    max_leaf_terms = 0
    used_guards = set()
    best_min = None
    best_wsum = None

    while stack:
        node, box = stack.pop()
        if not isinstance(node, list):
            fail("tree node must be list")
        if is_internal_node(node):
            coord, pivot, left, right = node
            if coord < 0 or coord >= 6:
                fail(f"invalid split coordinate {coord}")
            lo, hi = box[coord]
            if not (lo < pivot < hi):
                fail(f"split pivot {pivot} not strictly inside ({lo}, {hi}) on coord {coord}")
            lbox = list(box)
            lbox[coord] = (lo, pivot)
            rbox = list(box)
            rbox[coord] = (pivot, hi)
            stack.append((right, rbox))
            stack.append((left, lbox))
        else:
            if len(node) == 0:
                fail("empty leaf node")
            leaf_count += 1
            if len(node) > max_leaf_terms:
                max_leaf_terms = len(node)
            c_tot = 0
            a_tot = [0, 0, 0, 0, 0, 0]
            b_tot = [0, 0, 0, 0, 0, 0]
            wsum = 0
            for item in node:
                if not isinstance(item, list) or len(item) != 2:
                    fail(f"invalid leaf entry {item}")
                gi = req_int(item[0], "leaf.guard_idx")
                wt = req_int(item[1], "leaf.weight")
                if gi < 0 or gi >= n_guards:
                    fail(f"guard index out of range: {gi}")
                if wt <= 0:
                    fail(f"nonpositive leaf weight: {wt}")
                used_guards.add(gi)
                gc, ga, gb = guard_polys[gi]
                c_tot += wt * gc
                wsum += wt
                for d in range(6):
                    a_tot[d] += wt * ga[d]
                    b_tot[d] += wt * gb[d]
            leaf_min = c_tot
            for d in range(6):
                ad = a_tot[d]
                if ad > 0:
                    fail(f"leaf quadratic coefficient positive on coord {d}: {ad}")
                bd = b_tot[d]
                lo, hi = box[d]
                v_lo = (ad * lo + bd) * lo
                v_hi = (ad * hi + bd) * hi
                leaf_min += v_lo if v_lo < v_hi else v_hi
            if leaf_min <= 0:
                fail(f"leaf {leaf_count} has nonpositive minimum {leaf_min}")
            if best_min is None or leaf_min * best_wsum < best_min * wsum:
                best_min = leaf_min
                best_wsum = wsum

    return leaf_count, max_leaf_terms, len(used_guards), best_min, best_wsum


def verify_lower(lower_path, workers):
    t0 = time.monotonic()
    with lzma.open(lower_path, "rb") as f:
        data = json.loads(f.read())
    if not isinstance(data, list) or len(data) != 3:
        fail("lower certificate root must be list of length 3")
    prelim, guards, tree = data
    if not isinstance(prelim, dict) or not isinstance(guards, list):
        fail("invalid lower certificate structure")

    expected_prelim = {"odd1", "odd2", "V3", "low", "high", "pre"}
    if set(prelim.keys()) != expected_prelim:
        fail(f"unexpected prelim keys: {sorted(prelim.keys())}")

    # 1. Verify preliminary rows odd1, odd2, V3, low, high
    print("[LOWER] Verifying preliminary rows...")
    for name, n, m_lo, m_hi in PRELIM_SPECS:
        check_trig_constants(n)
        row = prelim[name]
        validate_row_common(row, n, False, name)
        if name == "V3":
            if len(row["goals"]) != 1:
                fail("V3 must have 1 goal")
            gt, gR, gw = row["goals"][0]
            if gt != T0_RAW or gR != (V0_NUM * S_SCALE) // V0_DEN or gw <= 0:
                fail("V3 goal parameters do not match specification")
        elif name == "low":
            if len(row["chords"]) != 1:
                fail("low must have 1 chord")
            ct, clo, chi, cR, cp, cq, ce = row["chords"][0]
            if ct != T0_RAW or clo != 0 or chi != 384 * (10 ** 12) or cR != (V0_NUM * S_SCALE) // V0_DEN:
                fail("low chord parameters do not match specification")
        elif name == "high":
            if len(row["chords"]) != 1:
                fail("high must have 1 chord")
            ct, clo, chi, cR, cp, cq, ce = row["chords"][0]
            if ct != T0_RAW or clo != 395 * (10 ** 12) or chi != S_SCALE or cR != (V0_NUM * S_SCALE) // V0_DEN:
                fail("high chord parameters do not match specification")

        t_cache = {}
        L_lo, F_hi, T_hi, _, H_s = assemble_kernels_and_bounds(
            row, n, t_cache, m_lo, m_hi, False, name
        )
        margin_num = (L_lo - F_hi) * B0_DEN - B0_NUM * T_hi
        margin_den = B0_DEN * H_s
        if margin_num <= 0:
            fail(f"prelim row {name} failed positivity: margin_num={margin_num}")
        print(f"  {name:5s} (n={n}): PASS  margin >= {format_floor_dec(margin_num * (10**12), margin_den, 2)}e-12")

    # 2. Verify pre row (Z == 0)
    check_trig_constants(PRE_MESH)
    pre_row = prelim["pre"]
    validate_row_common(pre_row, PRE_MESH, False, "pre")
    if pre_row["abcd"][3] != 0 or len(pre_row["goals"]) != 0 or any(w[3] != 0 for w in pre_row["waves"]):
        fail("pre row must have Z == 0")
    if len(pre_row["chords"]) != 1:
        fail("pre must have 1 chord")
    ct, clo, chi, cR, cp, cq, ce = pre_row["chords"][0]
    if ct != T0_RAW or clo != 384 * (10 ** 12) or chi != 395 * (10 ** 12) or cR != (V0_NUM * S_SCALE) // V0_DEN:
        fail("pre chord parameters do not match specification")

    pre_L0, pre_F, pre_T, g0_lo, H_s_guard = assemble_kernels_and_bounds(
        pre_row, PRE_MESH, {}, (-M0_NUM, M0_DEN), (M0_NUM, M0_DEN), False, "pre"
    )
    if g0_lo is None:
        fail("pre row failed to produce G_0 lower bound")
    eta0_lo = (ETA0_NUM * H_s_guard) // ETA0_DEN
    # b0 * (T0 + eta0/2) + F0 - L0 < eps
    lhs_num = B0_NUM * (2 * ETA0_DEN * pre_T + ETA0_NUM * H_s_guard) + 2 * B0_DEN * ETA0_DEN * (pre_F - pre_L0)
    lhs_den = 2 * B0_DEN * ETA0_DEN * H_s_guard
    gap_num = EPS_NUM * lhs_den - EPS_DEN * lhs_num
    gap_den = EPS_DEN * lhs_den
    if gap_num <= 0:
        fail(f"pre row failed eps bound: gap_num={gap_num}")
    print(f"  pre   (n={PRE_MESH}): PASS  eps gap >= {format_floor_dec(gap_num * (10**12), gap_den, 2)}e-12")

    # 3. Verify all guards
    n_guards = len(guards)
    if n_guards == 0:
        fail("guards list must be nonempty")
    total_pairs = sum(len(g.get("pair", [])) for g in guards if isinstance(g, dict))
    print(f"[LOWER] Certifying {n_guards} guards ({total_pairs} pair cuts) with {workers} workers...")
    guard_polys = [None] * n_guards
    t_max = 0
    s_max = 0
    if workers <= 1:
        _init_guard_worker(guards, g0_lo, eta0_lo, H_s_guard)
        for gi in range(n_guards):
            idx, c_s3, qa, qb, T_hi, S_num = _certify_guard(gi)
            guard_polys[idx] = (c_s3, qa, qb)
            if T_hi > t_max:
                t_max = T_hi
            if S_num > s_max:
                s_max = S_num
    else:
        ctx = multiprocessing.get_context("fork")
        with ctx.Pool(
            processes=workers,
            initializer=_init_guard_worker,
            initargs=(guards, g0_lo, eta0_lo, H_s_guard),
        ) as pool:
            for idx, c_s3, qa, qb, T_hi, S_num in pool.imap_unordered(_certify_guard, range(n_guards)):
                guard_polys[idx] = (c_s3, qa, qb)
                if T_hi > t_max:
                    t_max = T_hi
                if S_num > s_max:
                    s_max = S_num

    print(f"  all {n_guards} guards certified; max S < {format_floor_dec(s_max, S_SQ, 12)}")

    # 4. Verify covering tree
    print("[LOWER] Verifying box-covering tree...")
    leaf_count, max_leaf_terms, used_count, best_min, best_wsum = verify_tree(tree, guard_polys)
    m_star_num = best_min
    m_star_den = best_wsum * S_CU

    # Strictness gap Delta = min((b0 - b*)/2, m* / (2 * T_max))
    d1_num = B0_NUM * BSTAR_DEN - BSTAR_NUM * B0_DEN
    d1_den = 2 * B0_DEN * BSTAR_DEN
    d2_num = m_star_num * H_s_guard
    d2_den = 2 * m_star_den * t_max
    if d1_num <= 0 or d2_num <= 0:
        fail("strictness gap Delta must be strictly positive")
    if d1_num * d2_den <= d2_num * d1_den:
        delta_num, delta_den = d1_num, d1_den
    else:
        delta_num, delta_den = d2_num, d2_den

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"  leaves={leaf_count}, max_terms_per_leaf={max_leaf_terms}, used_guards={used_count}/{n_guards}")
    print(f"  min leaf margin m* >= {format_floor_dec(m_star_num * (10**18), m_star_den, 4)}e-18")
    print(f"  strictness gap Delta >= {format_floor_dec(delta_num * (10**18), delta_den, 4)}e-18")
    print(f"[LOWER] PASS: c > {format_floor_dec(BSTAR_NUM, BSTAR_DEN, 11)} ({elapsed_ms} ms)")
    return {
        "leaves": leaf_count,
        "max_leaf_terms": max_leaf_terms,
        "guards": n_guards,
        "used_guards": used_count,
        "total_pairs": total_pairs,
        "m_star_e18": format_floor_dec(m_star_num * (10 ** 18), m_star_den, 4),
        "delta_e18": format_floor_dec(delta_num * (10 ** 18), delta_den, 4),
        "elapsed_ms": elapsed_ms,
    }


# ---------------------------------------------------------------------------
# Upper bound verification via autocorrelation identity + prefix sums
# ---------------------------------------------------------------------------
def direct_overlap(h, k, N, Q):
    """Naive exact definition K_k = sum_{0<=i<N, 0<=i+k<N} h_i * (Q - h_{i+k})."""
    if k >= 0:
        lo = 0
        hi = N - k
    else:
        lo = -k
        hi = N
    acc = 0
    for i in range(lo, hi):
        acc += h[i] * (Q - h[i + k])
    return acc


def load_gmp_mul():
    libname = ctypes.util.find_library("gmp")
    if not libname:
        fail("libgmp not found for fast exact integer multiplication")
    gmp = ctypes.CDLL(libname)
    bits = ctypes.c_int.in_dll(gmp, "__gmp_bits_per_limb").value
    if bits != 64:
        fail(f"expected 64-bit GMP limbs, got {bits}")
    fn = gmp.__gmpn_mul
    fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_ssize_t, ctypes.c_void_p, ctypes.c_ssize_t]
    fn.restype = ctypes.c_uint64
    return fn


def verify_upper(upper_path):
    t0 = time.monotonic()
    N = UPPER_N
    Q = UPPER_Q

    if sys.byteorder != "little":
        fail("this verifier expects little-endian architecture for uint64 unpacking")
    if N * Q * Q >= (1 << 128):
        fail("radix 2^128 too small to prevent carries")

    print(f"[UPPER] Reading {upper_path}...")
    with lzma.open(upper_path, "rb") as f:
        raw = f.read()
    if len(raw) != 8 * N:
        fail(f"upper uncompressed size mismatch: expected {8*N}, got {len(raw)}")

    h = array.array("Q")
    h.frombytes(raw)
    del raw
    if len(h) != N:
        fail("array length mismatch")

    total_h = 0
    for i in range(N):
        v = h[i]
        if v > Q:
            fail(f"height h[{i}]={v} exceeds Q={Q}")
        total_h += v
    if 2 * total_h != N * Q:
        fail(f"mass constraint violated: 2*sum(h)={2*total_h} != N*Q={N*Q}")
    print(f"  range [0, Q] and mass constraint 2*sum(h)==N*Q verified (sum={total_h})")

    # Compute exact autocorrelation S_k = sum h_i h_{i+k} via GMP mpn_mul
    # P(R) = sum h_i R^i, P_rev(R) = sum h_{N-1-j} R^j, R = 2^128
    # Coeff of R^{N-1+k} is S_k for -(N-1) <= k <= N-1.
    gmp_mul = load_gmp_mul()
    pa = (ctypes.c_uint64 * (2 * N))()
    pb = (ctypes.c_uint64 * (2 * N))()
    for i in range(N):
        v = h[i]
        pa[2 * i] = v
        pb[2 * (N - 1 - i)] = v

    prod = (ctypes.c_uint64 * (4 * N))()
    t_mul = time.monotonic()
    gmp_mul(prod, pa, 2 * N, pb, 2 * N)
    mul_ms = int((time.monotonic() - t_mul) * 1000)
    del pa
    del pb
    # Verify high two words (no overflow beyond 2*N-1 terms of 128 bits)
    if prod[4 * N - 2] != 0 or prod[4 * N - 1] != 0:
        fail("unexpected high-limb overflow in autocorrelation product")
    print(f"  autocorrelation product computed via GMP in {mul_ms} ms")

    # Verify full symmetry S_k == S_{-k} and exact sum_k S_k == total_h^2,
    # while scanning ALL 2*N - 1 = 7,012,351 knots via prefix sums:
    # K_k = Q * A_k - S_k
    #   For k >= 0: A_k = sum_{i=0}^{N-1-k} h_i (prefix sum)
    #   For k <  0: let m = -k > 0, A_{-m} = sum_{i=m}^{N-1} h_i = total_h - sum_{i=0}^{m-1} h_i
    mid = 2 * (N - 1)
    s0 = prod[mid] | (prod[mid + 1] << 64)
    k0 = Q * total_h - s0
    if k0 < 0:
        fail(f"negative overlap at k=0: {k0}")

    sum_S = s0
    sum_K = k0
    max_K = k0
    max_knots = [0]

    pref = 0
    for m in range(1, N):
        # k = -m uses prefix sum_{i=0}^{m-1} h_i -> A_{-m} = sum_{i=m}^{N-1} h_i = total_h - pref
        pref += h[m - 1]
        a_neg = total_h - pref
        idx_p = mid + 2 * m
        idx_m = mid - 2 * m
        s_p = prod[idx_p] | (prod[idx_p + 1] << 64)
        s_m = prod[idx_m] | (prod[idx_m + 1] << 64)
        if s_p != s_m:
            fail(f"autocorrelation symmetry violated at m={m}: {s_p} != {s_m}")
        sum_S += 2 * s_p

        k_neg = Q * a_neg - s_m
        if k_neg < 0:
            fail(f"negative overlap at k={-m}: {k_neg}")
        sum_K += k_neg
        if k_neg > max_K:
            max_K = k_neg
            max_knots = [-m]
        elif k_neg == max_K:
            max_knots.append(-m)

    # Second pass for positive knots k = 1 .. N-1 using suffix prefix sum
    pref = 0
    for r in range(N - 1):
        pref += h[r]
        m = N - 1 - r  # positive shift k = m
        idx_p = mid + 2 * m
        s_p = prod[idx_p] | (prod[idx_p + 1] << 64)
        k_pos = Q * pref - s_p
        if k_pos < 0:
            fail(f"negative overlap at k={m}: {k_pos}")
        sum_K += k_pos
        if k_pos > max_K:
            max_K = k_pos
            max_knots = [m]
        elif k_pos == max_K:
            max_knots.append(m)

    del prod

    expected_sum = total_h * total_h
    if sum_S != expected_sum:
        fail(f"sum(S_k) checksum mismatch: {sum_S} != {expected_sum}")
    if sum_K != expected_sum:
        fail(f"sum(K_k) checksum mismatch: {sum_K} != {expected_sum}")
    print(f"  all {2*N-1} knots checked; symmetry & Parseval checksums EXACT")

    # Independent direct verification at all argmax knots, neighbors, k=0, and samples
    verify_shifts = set(max_knots)
    for km in max_knots:
        if km - 1 > -N:
            verify_shifts.add(km - 1)
        if km + 1 < N:
            verify_shifts.add(km + 1)
    verify_shifts.add(0)
    verify_shifts.add(1)
    verify_shifts.add(-1)
    verify_shifts.add(N - 1)
    verify_shifts.add(-(N - 1))
    verify_shifts.add(N // 3)
    verify_shifts.add(-(N // 3))

    for sh in sorted(verify_shifts):
        dv = direct_overlap(h, sh, N, Q)
        if sh in max_knots and dv != max_K:
            fail(f"direct overlap mismatch at peak k={sh}: {dv} != {max_K}")
        if sh not in max_knots and dv > max_K:
            fail(f"direct overlap exceeds max_K at k={sh}: {dv} > {max_K}")

    # Strict inequality check: 2 * max_K / (N * Q^2) < UPPER_TARGET_NUM / UPPER_TARGET_DEN
    den = N * Q * Q
    if 2 * max_K * UPPER_TARGET_DEN >= UPPER_TARGET_NUM * den:
        fail(f"upper bound NOT strictly below target: 2*max_K={2*max_K}")

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"  unique max? {len(max_knots) == 1}, argmax={max_knots}, K_max={max_K}")
    print(f"  direct recompute verified on {len(verify_shifts)} shifts")
    print(f"[UPPER] PASS: c <= 2*{max_K}/({N}*Q^2) = {format_floor_dec(2*max_K, den, 24)}... < {UPPER_TARGET_NUM}/{UPPER_TARGET_DEN} ({elapsed_ms} ms)")
    return {
        "N": N,
        "knots": 2 * N - 1,
        "max_knots": max_knots,
        "K_max": max_K,
        "elapsed_ms": elapsed_ms,
    }


def main():
    if len(sys.argv) < 2 or len(sys.argv) > 3:
        sys.stderr.write("Usage: verify_overlap_blind.py <codex_step1_dir> [workers]\n")
        return 2
    data_dir = sys.argv[1]
    workers = int(sys.argv[2]) if len(sys.argv) == 3 else 4
    lower_path = os.path.join(data_dir, "lower.xz")
    upper_path = os.path.join(data_dir, "upper.xz")
    if not os.path.isfile(lower_path):
        fail(f"missing {lower_path}")
    if not os.path.isfile(upper_path):
        fail(f"missing {upper_path}")

    t_start = time.monotonic()
    l_info = verify_lower(lower_path, workers)
    u_info = verify_upper(upper_path)
    total_ms = int((time.monotonic() - t_start) * 1000)
    rss_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    proc_info = ""
    if os.path.isfile("/proc/self/status"):
        with open("/proc/self/status", "r", encoding="utf-8") as sf:
            parts = []
            for line in sf:
                if line.startswith(("VmPeak:", "VmHWM:")):
                    parts.append(line.strip())
            proc_info = "  " + "  ".join(parts)
    print(f"PASS: 0.38068489175 < c < 0.380854886788634381  total={total_ms}ms  ru_maxrss={rss_kib}KiB{proc_info}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        sys.stderr.write(f"REJECT: {exc}\n")
        sys.exit(1)
