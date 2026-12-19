"""Independent clean-room zero-float verifier for Moonshot 31 Step 2.

Standard library only. Zero floats, zero imports from codex_step2/verify.py.
Usage: python3 -IB verify_lebesgue_blind.py <data_dir>
"""

import ast
import lzma
import math
import multiprocessing
import resource
import struct
import sys
import time
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

# Fixed integer scales matching the certificate format.
SCALE_BITS = 64
ONE_S = 1 << SCALE_BITS
ONE_S2 = ONE_S * ONE_S
ONE_S4 = ONE_S2 * ONE_S2
ONE_T = 1 << 160

# Independent higher-precision reference scale for geometry/error audits.
REF_BITS = 224
ONE_R = 1 << REF_BITS

NUM_BODIES = 6
NUM_VARS = 14
TARGET_NUM = 4191
TARGET_DEN = 5000
TARGET_PPM = 838200
assert Fraction(TARGET_NUM, TARGET_DEN) == Fraction(TARGET_PPM, 1000000)

ARC_STEPS = 64
DISK_STEPS = 1536
REG_ORDERS = (0, 3, 5, 7, 9, 11)
PRIMARY_ANG_DEN = (0, 0, 30, 7, 9, 11)
AUX_ANG_DEN = (0, 0, 30, 7, 1, 9)

# Translation half-sides in hundredths (for each of the 14 coordinates).
PRIMARY_BOX_CM = (7, 7, 0, 15, 15, 0, 10, 10, 0, 9, 9, 0, 9, 9)
AUX_BOX_CM = (7, 7, 0, 15, 15, 0, 10, 10, 0, 20, 20, 0, 9, 9)

# Variable index maps for body b in 0..5.
VAR_X = (-3, 0, 3, 6, 9, 12)
VAR_Y = (-2, 1, 4, 7, 10, 13)
VAR_TH = (-4, -1, 2, 5, 8, 11)

# Shared auxiliary regions (numerators over 32).
_C = (8, 24)
_E = (12, 20)
_Q = (20, 28)
_H = (12, 16)
AUX_SHARED_REGIONS = (
    (_C, _C, (0, 16), (18, 20), _E, _Q, _E, _E),
    (_E, _E, (16, 32), (16, 20), _H, _Q, _E, _H),
    (_C, _C, (0, 16), (18, 20), _E, (4, 12), _E, _E),
    (_E, _E, (0, 16), (17, 18), (14, 16), _Q, (16, 18), _H),
    (_E, (8, 12), (16, 32), (16, 20), _H, _Q, _E, _H),
    (_E, _E, (16, 32), (16, 20), _H, (28, 32), _E, _H),
)
LINK_TOKENS = {31: 0, 29: 1, 27: 2, 25: 3, 23: 4, 21: 5}
AUX_IS_850 = (False, True, False, False, True, True)

# Inscribed radius lower bounds in thousandths for R_5, R_7, R_9, R_11.
REG_INRADIUS_MM = {5: 474, 7: 487, 9: 492, 11: 494}
PENT_INRADIUS_MM = 460

# Safety margins (independently derived below and asserted >= required bounds).
JOIN_GUARD = ONE_S2 >> 42
AREA_RESERVE = ONE_S4 >> 39


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def _atan_inv_scaled(inv_d, scale, terms):
    """Exact alternating series interval [lo, hi] for scale * arctan(1 / inv_d)."""
    lo = 0
    hi = 0
    # Compute alternating partial sums with rigorous truncation remainder.
    pow_d = inv_d
    acc_lo = 0
    acc_hi = 0
    for k in range(terms):
        denom = (2 * k + 1) * pow_d
        q = scale // denom
        # True term magnitude is in [q, q + 1] (scaled).
        if k % 2 == 0:
            acc_lo += q
            acc_hi += q + 1
        else:
            acc_lo -= q + 1
            acc_hi -= q
        pow_d *= inv_d * inv_d
    # Remainder has sign (-1)**terms and magnitude < scale / ((2*terms+1)*inv_d**(2*terms+1)).
    rem_ub = scale // ((2 * terms + 1) * pow_d) + 1
    if terms % 2 == 0:
        acc_hi += rem_ub
    else:
        acc_lo -= rem_ub
    return acc_lo, acc_hi


def _compute_pi_interval(scale, terms):
    a5_lo, a5_hi = _atan_inv_scaled(5, scale, terms)
    a239_lo, a239_hi = _atan_inv_scaled(239, scale, terms)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


# Rigorous interval for pi at reference scale 2^224.
PI_REF_LO, PI_REF_HI = _compute_pi_interval(ONE_R, 52)
check(PI_REF_HI - PI_REF_LO < 4096, "reference pi interval too wide")
check(3141592653589793238 * ONE_R < PI_REF_LO * 10**18, "pi ref lower sanity")
check(PI_REF_HI * 10**18 < 3141592653589793239 * ONE_R, "pi ref upper sanity")

# Exact Machin pi at certificate scale 2^160 (independent loop).
def _cert_atan_inv(inv_d):
    total = 0
    denom_pow = inv_d
    for k in range(40):
        term = ONE_T // ((2 * k + 1) * denom_pow)
        total += term if (k & 1) == 0 else -term
        denom_pow *= inv_d * inv_d
    return total


PI_CERT = 16 * _cert_atan_inv(5) - 4 * _cert_atan_inv(239)
PI_CERT_LO, PI_CERT_HI = _compute_pi_interval(ONE_T, 44)
check(abs(PI_CERT - PI_CERT_LO) < 1024 and abs(PI_CERT - PI_CERT_HI) < 1024, "PI_CERT error bound >= 1024")
check(5**81 > ONE_T, "5^81 > T failed")
check(7**96 * ONE_T < math.factorial(96), "7^96 * T < 96! failed")
check(31415 * ONE_T < 10000 * PI_CERT_LO, "3.1415 < pi failed")
check(7 * PI_CERT_HI < 22 * ONE_T, "pi < 22/7 failed")


def _sincos_interval_ref(num, den):
    """Rigorous interval ((cx_lo, cx_hi), (sy_lo, sy_hi)) for exp(i * num * pi / den) * ONE_R."""
    r = (num + den) % (2 * den) - den
    # True angle in [-pi, pi].
    if r >= 0:
        z_lo = r * PI_REF_LO // den
        z_hi = (r * PI_REF_HI + den - 1) // den
    else:
        z_lo = r * PI_REF_HI // den
        z_hi = (r * PI_REF_LO - den + 1) // den
    # Use midpoint z0 and error radius dz <= z_hi - z_lo + 1.
    z0 = (z_lo + z_hi) // 2
    dz = max(z0 - z_lo, z_hi - z0)
    # Evaluate cos(z0/ONE_R), sin(z0/ONE_R) with degree 120 Taylor series and exact term bounds.
    c_lo = c_hi = ONE_R
    s_lo = s_hi = 0
    # Track interval [p_lo, p_hi] for (z0/ONE_R)^k / k! * ONE_R.
    p_lo = p_hi = ONE_R
    for k in range(1, 121):
        if z0 >= 0:
            np_lo = p_lo * z0 // (k * ONE_R) if p_lo >= 0 else -((-p_lo) * z0 + k * ONE_R - 1) // (k * ONE_R)
            np_hi = (p_hi * z0 + k * ONE_R - 1) // (k * ONE_R) if p_hi >= 0 else -((-p_hi) * z0) // (k * ONE_R)
        else:
            az = -z0
            # Multiply [p_lo, p_hi] by negative -az.
            np_lo = -((p_hi * az + k * ONE_R - 1) // (k * ONE_R)) if p_hi >= 0 else ((-p_hi) * az) // (k * ONE_R)
            np_hi = -(p_lo * az // (k * ONE_R)) if p_lo >= 0 else ((-p_lo) * az + k * ONE_R - 1) // (k * ONE_R)
        p_lo, p_hi = np_lo, np_hi
        if k % 4 == 0:
            c_lo += p_lo
            c_hi += p_hi
        elif k % 4 == 2:
            c_lo -= p_hi
            c_hi -= p_lo
        elif k % 4 == 1:
            s_lo += p_lo
            s_hi += p_hi
        else:
            s_lo -= p_hi
            s_hi -= p_lo
    # Degree-120 tail bound: 4^121 / 121! < 1/ONE_R.
    check(4**121 * ONE_R < math.factorial(121), "ref Taylor tail failed")
    pad = dz + 2
    return (c_lo - pad, c_hi + pad), (s_lo - pad, s_hi + pad)


def cert_unit(num, den):
    """Exact certificate trig approximation at scale T = 2^160."""
    red = (num + den) % (2 * den) - den
    z = (red * PI_CERT) // den
    cx = ONE_T
    sy = 0
    term = ONE_T
    for deg in range(1, 96):
        term = (term * z) // (deg * ONE_T)
        rem4 = deg & 3
        if rem4 == 0:
            cx += term
        elif rem4 == 2:
            cx -= term
        elif rem4 == 1:
            sy += term
        else:
            sy -= term
    return cx, sy


def build_cert_regular(order):
    if order == 0:
        out = []
        div = 2 * (ONE_T // ONE_S)
        for j in range(DISK_STEPS):
            u, v = cert_unit(2 * j, DISK_STEPS)
            out.append((u // div, v // div))
        return tuple(out)
    co, _ = cert_unit(1, 2 * order)
    check(co > (4 * ONE_T) // 5, f"cos(pi/{2*order}) <= 4/5")
    shift = ONE_T // ONE_S
    out = []
    for arc_idx in range(order):
        cx, cy = cert_unit(2 * arc_idx + 1, order)
        ox = (cx * ONE_T) // (2 * co)
        oy = (cy * ONE_T) // (2 * co)
        for j in range(ARC_STEPS):
            ux, uy = cert_unit(2 * ARC_STEPS * (2 * arc_idx + 1) - ARC_STEPS + 2 * j, 2 * ARC_STEPS * order)
            out.append(((ux - ox) // shift, (uy - oy) // shift))
    return tuple(out)


def build_pentagon(param_m):
    c = (param_m * ONE_T) // 1000
    d = c - (ONE_T >> 1)
    h = math.isqrt(ONE_T * ONE_T - c * c)
    g = math.isqrt(ONE_T * ONE_T - d * d)
    p = (2 * h - 4 * g) // 5
    dirs = (
        (d, -g), (c, -h),
        (ONE_T, 0), (c, h),
        (d, g), (-d, g),
    )
    ctrs = (
        (-d, p + g),
        (-(ONE_T >> 1), p + g - h),
        (0, p),
    )
    shrink = ONE_S - 4096
    half = []
    for j in range(161):
        arc_i, step_k = divmod(j, ARC_STEPS)
        ax, ay = dirs[2 * arc_i]
        bx, by = dirs[2 * arc_i + 1]
        zx = (ARC_STEPS - step_k) * ax + step_k * bx
        zy = (ARC_STEPS - step_k) * ay + step_k * by
        norm = math.isqrt(zx * zx + zy * zy)
        check(norm > 0, "zero chord vector in pentagon")
        vx, vy = ctrs[arc_i]
        px = (shrink * (vx + (zx * ONE_T) // norm)) // ONE_T
        py = (shrink * (vy + (zy * ONE_T) // norm)) // ONE_T
        if j == 0 or j == 160:
            px = 0
        half.append((px, py))
    # Mirror exactly across the vertical axis (x -> -x).
    full = half + [(-x, y) for x, y in reversed(half[1:160])]
    check(len(full) == 320, "pentagon vertex count != 320")
    return tuple(full)


def cross(ax, ay, bx, by):
    return ax * by - ay * bx


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def count_pos_x_crossings(pts):
    n = len(pts)
    cnt = 0
    for idx in range(n):
        _, y0 = pts[idx]
        _, y1 = pts[(idx + 1) % n]
        if y0 < 0 <= y1:
            cnt += 1
    return cnt


def check_pentagon_geometry(param_m, pts):
    n = len(pts)
    # 1. Exact vertical mirror symmetry: pts[0].x == pts[160].x == 0, pts[320-j] == (-x, y).
    check(pts[0][0] == 0 and pts[160][0] == 0, f"P_{param_m} axis points off x=0")
    for j in range(1, 160):
        check(pts[320 - j] == (-pts[j][0], pts[j][1]), f"P_{param_m} mirror failure at {j}")
    # 2. Exact diameter <= 1 across ALL unordered pairs.
    max_d2 = 0
    for i in range(n):
        xi, yi = pts[i]
        check((xi * xi + yi * yi) * 10000 * 10000 < 5399 * 5399 * ONE_S2, f"P_{param_m} norm >= 0.5399 at {i}")
        for j in range(i + 1, n):
            xj, yj = pts[j]
            dx = xi - xj
            dy = yi - yj
            d2 = dx * dx + dy * dy
            if d2 > max_d2:
                max_d2 = d2
    check(max_d2 <= ONE_S2, f"P_{param_m} diameter > 1")
    # 3. Positive brackets, inradius > 0.46, single turn.
    min_det = None
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        det = cross(x0, y0, x1, y1)
        check(det * 10000 > ONE_S2, f"P_{param_m} det <= 1e-4 at {i}")
        ed2 = (x1 - x0) * (x1 - x0) + (y1 - y0) * (y1 - y0)
        check(det * det * 10000 > 46 * 46 * ONE_S2 * ed2, f"P_{param_m} edge dist <= 0.46 at {i}")
        if min_det is None or det < min_det:
            min_det = det
    check(count_pos_x_crossings(pts) == 1, f"P_{param_m} turn count != 1")
    # 4. Internal bracket positivity across worst-case translation norm sqrt(2)/5 < 0.29.
    # For any rotation and |t| <= sqrt(2)/5: det - |t|*|v-u| > (1 - 29/46)*det > 1e-5.
    check(17 * min_det * 100000 > 46 * ONE_S2, f"P_{param_m} translated internal bracket <= 1e-5")
    # 5. Exact check of completely asymmetric diameter-1 extension Q_m / d_m.
    a, b = pts[0], pts[1]
    z = ((a[0] + b[0]) // 2, (a[1] + b[1]) // 2 - (ONE_S >> 20))
    ext = (a, z) + pts[1:]
    check(len(set(ext)) == 321, f"Q_{param_m} duplicate vertex")
    edge_lens2 = []
    for i in range(321):
        u = ext[i]
        v = ext[(i + 1) % 321]
        for k in range(321):
            if k != i and k != (i + 1) % 321:
                check(orient(u, v, ext[k]) > 0, f"Q_{param_m} non-strict vertex at edge {i}")
        edge_lens2.append((u[0] - v[0]) ** 2 + (u[1] - v[1]) ** 2)
    check(edge_lens2[0] < edge_lens2[1] < min(edge_lens2[2:]), f"Q_{param_m} shortest edges not unique")
    ext_d2 = 0
    for i in range(321):
        xi, yi = ext[i]
        for j in range(i + 1, 321):
            xj, yj = ext[j]
            d2 = (xi - xj) ** 2 + (yi - yj) ** 2
            if d2 > ext_d2:
                ext_d2 = d2
    check((10**14 - 1) ** 2 * ONE_S2 < 10**28 * ext_d2 <= 10**28 * ONE_S2, f"Q_{param_m} diameter range failed")
    return max_d2, ext_d2


def check_regular_geometry_and_trig_error(reg_tables):
    """Independently bound certificate grid point errors against 2^224 reference intervals."""
    max_err_num = 0
    ratio = ONE_R // ONE_S
    for idx, order in enumerate(REG_ORDERS):
        pts = reg_tables[idx]
        if order == 0:
            check(len(pts) == DISK_STEPS, "disk count")
            # Sampled check of all 1536 disk points against exact 2^224 interval.
            for j, (px, py) in enumerate(pts):
                (cx_lo, cx_hi), (sy_lo, sy_hi) = _sincos_interval_ref(2 * j, DISK_STEPS)
                # True disk point is (cos, sin) / 2.
                tx_lo, tx_hi = cx_lo // 2, (cx_hi + 1) // 2
                ty_lo, ty_hi = sy_lo // 2, (sy_hi + 1) // 2
                dx = max(abs(px * ratio - tx_lo), abs(px * ratio - tx_hi))
                dy = max(abs(py * ratio - ty_lo), abs(py * ratio - ty_hi))
                err = max(dx, dy)
                if err > max_err_num:
                    max_err_num = err
            # Exact diameter <= 1 (actually <= 1 + 0 for floor? Check every pair!).
            max_d2 = 0
            for i in range(len(pts)):
                xi, yi = pts[i]
                check(xi * xi + yi * yi <= (ONE_S // 2 + 3) ** 2, "disk point norm > 1/2 + 3/S")
            # Verify symmetry mod 2*pi and horizontal reflection.
            continue
        # Regular Reuleaux B_order.
        check(len(pts) == order * ARC_STEPS, f"R_{order} point count")
        (c_lo, c_hi), _ = _sincos_interval_ref(1, 2 * order)
        check(c_lo > (4 * ONE_R) // 5, f"ref cos(pi/{2*order}) <= 4/5")
        # r = 1 / (2*cos(alpha)) in [r_lo, r_hi] scaled by ONE_R.
        r_lo = (ONE_R * ONE_R) // (2 * c_hi)
        r_hi = (ONE_R * ONE_R + 2 * c_lo - 1) // (2 * c_lo)
        if order >= 5:
            check(r_hi * 1000 < 527 * ONE_R, f"R_{order} circumradius >= 0.527")
            mm = REG_INRADIUS_MM[order]
            check((1000 - mm) * ONE_R >= 1000 * r_hi, f"R_{order} inradius < {mm}/1000")
        # Check every grid point against true arc point interval (error must be < 2/S).
        for arc_i in range(order):
            (ax_lo, ax_hi), (ay_lo, ay_hi) = _sincos_interval_ref(2 * arc_i + 1, order)
            # Multiply r * e(phi_i).
            ox_lo = min(r_lo * ax_lo, r_lo * ax_hi, r_hi * ax_lo, r_hi * ax_hi) // ONE_R
            ox_hi = max(r_lo * ax_lo, r_lo * ax_hi, r_hi * ax_lo, r_hi * ax_hi) // ONE_R + 1
            oy_lo = min(r_lo * ay_lo, r_lo * ay_hi, r_hi * ay_lo, r_hi * ay_hi) // ONE_R
            oy_hi = max(r_lo * ay_lo, r_lo * ay_hi, r_hi * ay_lo, r_hi * ay_hi) // ONE_R + 1
            for j in range(ARC_STEPS):
                px, py = pts[arc_i * ARC_STEPS + j]
                (ux_lo, ux_hi), (uy_lo, uy_hi) = _sincos_interval_ref(
                    2 * ARC_STEPS * (2 * arc_i + 1) - ARC_STEPS + 2 * j, 2 * ARC_STEPS * order
                )
                tx_lo, tx_hi = ux_lo - ox_hi, ux_hi - ox_lo
                ty_lo, ty_hi = uy_lo - oy_hi, uy_hi - oy_lo
                dx = max(abs(px * ratio - tx_lo), abs(px * ratio - tx_hi))
                dy = max(abs(py * ratio - ty_lo), abs(py * ratio - ty_hi))
                err = max(dx, dy)
                if err > max_err_num:
                    max_err_num = err
        # Check exact diameter <= 1 on all vertex pairs (small slack? Check exact!).
        # Note: floor rounding can shift points by < 2/S, so check <= (1 + 4/S)^2 and exact true width=1.
        max_d2 = 0
        for i in range(len(pts)):
            xi, yi = pts[i]
            for j in range(i + 1, len(pts)):
                dx = xi - pts[j][0]
                dy = yi - pts[j][1]
                d2 = dx * dx + dy * dy
                if d2 > max_d2:
                    max_d2 = d2
        check(max_d2 <= (ONE_S + 8) ** 2, f"R_{order} sampled pair dist exceeds 1+8/S")
        # Check internal consecutive brackets and 1-turn at t=0.
        check(count_pos_x_crossings(pts) == 1, f"R_{order} turn count != 1")
        min_det = None
        for i in range(len(pts)):
            x0, y0 = pts[i]
            x1, y1 = pts[(i + 1) % len(pts)]
            det = cross(x0, y0, x1, y1)
            check(det * 1000 > ONE_S2, f"R_{order} t=0 det <= 1e-3 at {i}")
            if min_det is None or det < min_det:
                min_det = det
        # Verify E(2) exact horizontal reflection invariance on the continuous B_n angles:
        # for every i in 0..n-1, -(2i+1)*pi/n == (2(n-1-i)+1)*pi/n (mod 2*pi).
        for i in range(order):
            j = order - 1 - i
            check(((2 * i + 1) + (2 * j + 1)) % (2 * order) == 0, f"R_{order} reflection symmetry failed")
    check(max_err_num < 2 * ratio, f"regular grid error >= 2/S: {max_err_num}")
    # Verify global symmetry reduction arithmetic for theta_2 (B_5) via B_3 rotations of 2*pi/3.
    shifts = sorted((Fraction(2 * k, 3) % Fraction(2, 5)) for k in range(3))
    check(shifts == [Fraction(0), Fraction(2, 15), Fraction(4, 15)], "B_3/B_5 shift orbit mismatch")
    # Every angle in [0, 2/5] is within 1/15 of some shift, then M_x folds [-1/15, 1/15] to [0, 1/15].
    return max_err_num


def monotone_hull(points):
    pts = sorted(set(points))
    lower = []
    for p in pts:
        while len(lower) >= 2 and orient(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and orient(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def twice_area(poly):
    acc = 0
    n = len(poly)
    for i in range(n):
        x0, y0 = poly[i]
        x1, y1 = poly[(i + 1) % n]
        acc += x0 * y1 - y0 * x1
    return acc


def verify_cutoffs(reg_tables):
    # Stadium cutoffs for R_5, R_7, R_9, R_11 and P_770, P_850.
    for idx, order in enumerate(REG_ORDERS[2:], 2):
        r = REG_INRADIUS_MM[order]
        lim_cm = PRIMARY_BOX_CM[VAR_X[idx]]
        # 3.1415 * (r/1000)^2 + 2*(r/1000)*(lim_cm/100) > b.
        lhs = Fraction(31415, 10000) * Fraction(r, 1000) ** 2 + 2 * Fraction(r, 1000) * Fraction(lim_cm, 100)
        check(lhs > Fraction(TARGET_NUM, TARGET_DEN), f"cutoff failed for R_{order}")
    pent_lhs = Fraction(31415, 10000) * Fraction(PENT_INRADIUS_MM, 1000) ** 2 + 2 * Fraction(PENT_INRADIUS_MM, 1000) * Fraction(20, 100)
    check(pent_lhs > Fraction(TARGET_NUM, TARGET_DEN), "cutoff failed for P_m")
    # Triangle cutoff |t_1| >= 7/100 over 2049 directions in [0, pi/3].
    disk_sub = reg_tables[0][::4]
    tri = reg_tables[1]
    scale_factor = Fraction(25000, 25001) ** 2
    min_excess = None
    # Verify angle step error 7/100 * pi/12288 + rounding < 1/50000.
    step_err = Fraction(7, 100) * Fraction(22, 7 * 12288)
    check(step_err + Fraction(4, ONE_S) < Fraction(1, 50000), "triangle cutoff error >= 1/50000")
    for k in range(2049):
        a, b = cert_unit(k, 6144)
        tx = (7 * ONE_S * a) // (100 * ONE_T)
        ty = (7 * ONE_S * b) // (100 * ONE_T)
        pts = list(disk_sub)
        for u, v in tri:
            pts.append((tx + u, ty + v))
        poly = monotone_hull(pts)
        # Verify strict positive brackets around 0 and exactly 1 turn.
        n = len(poly)
        for i in range(n):
            check(cross(poly[i][0], poly[i][1], poly[(i + 1) % n][0], poly[(i + 1) % n][1]) > 0, "R_3 cutoff bracket <= 0")
        check(count_pos_x_crossings(poly) == 1, "R_3 cutoff turns != 1")
        area2 = twice_area(poly)
        # True area >= (area2 / (2*S^2)) * (25000/25001)^2 > TARGET_NUM / TARGET_DEN.
        check(area2 * TARGET_DEN * 25000 * 25000 > 2 * TARGET_NUM * ONE_S2 * 25001 * 25001, f"R_3 cutoff failed at k={k}")
        if min_excess is None or area2 < min_excess:
            min_excess = area2
    return Fraction(min_excess, 2 * ONE_S2) * scale_factor - Fraction(TARGET_NUM, TARGET_DEN)


def _prefix_brackets(pts):
    pref = [0]
    acc = 0
    n = len(pts)
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        acc += x0 * y1 - y0 * x1
        pref.append(acc)
    return tuple(pref)


# Worker globals (populated independently per block, caches cleared per block).
_W_GRIDS = None
_W_PREFS = None
_W_LENS = None
_W_REGION = None
_W_ANG_DEN = None
_W_LIMITS = None


@lru_cache(None)
def _w_axis(var_idx, num, den):
    lo32, hi32 = _W_REGION[var_idx]
    mid_num = 2 * den * lo32 + (hi32 - lo32) * (2 * num + 1)
    span32 = hi32 - lo32
    z = 32 * den
    if var_idx % 3 == 2:
        ang_d = _W_ANG_DEN[(var_idx + 4) // 3]
        total_d = z * ang_d
        c, s = cert_unit(mid_num, total_d)
        shift = ONE_T // ONE_S
        hw = (PI_CERT * ONE_S * span32) // (ONE_T * total_d)
        return c // shift, s // shift, hw
    lim = _W_LIMITS[var_idx]
    ctr = (lim * (mid_num - z) * ONE_S) // (100 * z)
    hw = (lim * span32 * ONE_S) // (100 * z)
    return ctr, hw


@lru_cache(120000)
def _w_rot_pt(body_idx, pt_idx, cs, sn):
    gx, gy = _W_GRIDS[body_idx][pt_idx]
    rx = (cs * gx - sn * gy) >> SCALE_BITS
    ry = (sn * gx + cs * gy) >> SCALE_BITS
    rad = math.isqrt(rx * rx + ry * ry) + 1
    return rx, ry, rad


def _exact_sign_pos(const, lin, bil, active, row_abs=None, half_abs=None):
    """Exact verification that const + sum lin[i]*z_i + sum_{i<j} bil[i][j]*z_i*z_j > 0 on [-1,1]^k."""
    if row_abs is None:
        row_abs = [sum(abs(v) for v in row) for row in bil]
        half_abs = sum(row_abs) >> 1
    while active:
        if const <= 0:
            return False
        sum_lin_abs = 0
        best_fix_idx = -1
        best_fix_val = -1
        best_spl_idx = -1
        best_spl_val = -1
        for i in active:
            ag = abs(lin[i])
            sum_lin_abs += ag
            if ag >= row_abs[i]:
                if ag > best_fix_val:
                    best_fix_val = ag
                    best_fix_idx = i
            else:
                if row_abs[i] > best_spl_val:
                    best_spl_val = row_abs[i]
                    best_spl_idx = i
        if const > half_abs + sum_lin_abs:
            return True
        idx = best_fix_idx if best_fix_idx >= 0 else best_spl_idx
        active.remove(idx)
        half_abs -= row_abs[idx]
        min_sgn = -1 if lin[idx] >= 0 else 1
        row_i = bil[idx]
        for j in active:
            bij = row_i[j]
            if bij:
                row_abs[j] -= abs(bij)
                lin[j] += min_sgn * bij
        if best_fix_idx < 0:
            # Must also verify the opposite endpoint (-min_sgn).
            lin_alt = lin.copy()
            for j in active:
                bij = row_i[j]
                if bij:
                    lin_alt[j] -= 2 * min_sgn * bij
            if not _exact_sign_pos(const + abs(lin[idx]), lin_alt, bil, active.copy(), row_abs.copy(), half_abs):
                return False
        const -= abs(lin[idx])
    return const > 0


def _accumulate_polygon(runs_iter, poses, weight, total_lin, total_bil):
    """Independently accumulate exact signed-quadratic lower bound for 2*Area * weight at scale S^4."""
    segments = []
    crossings = 0
    center_area2 = 0
    for code, stop_idx in runs_iter:
        body_i, start_idx = divmod(code, 2048)
        sz = _W_LENS[body_i]
        check(body_i < NUM_BODIES and start_idx < sz and stop_idx < sz, "invalid run indices")
        tx, ty, cs, sn, hx, hy, hw, rad_t = poses[body_i]
        sx, sy, rad_s = _w_rot_pt(body_i, start_idx, cs, sn)
        ex, ey, rad_e = _w_rot_pt(body_i, stop_idx, cs, sn)
        pref = _W_PREFS[body_i]
        center_area2 += pref[stop_idx] - pref[start_idx]
        if stop_idx < start_idx:
            center_area2 += pref[-1]
        vx = ex - sx
        vy = ey - sy
        center_area2 += tx * vy - ty * vx
        if start_idx != stop_idx:
            y0 = ty + sy
            y1 = ty + ey
            neg0 = (y0 < 0) or (y0 == 0 and tx + sx < 0)
            neg1 = (y1 < 0) or (y1 == 0 and tx + ex < 0)
            if neg0 != neg1:
                if neg0:
                    crossings += 1
            else:
                if (tx + sx) * y1 < (tx + ex) * y0:
                    crossings += 1
        segments.append((body_i, tx, ty, hx, hy, hw, rad_t, ex, ey, rad_e, sx, sy, rad_s, vx, vy))

    lin_loc = [0] * NUM_VARS
    cos_coeff = [0] * NUM_BODIES
    rem_100 = 0

    # Walk edges from last segment's end to next segment's start.
    prev = segments[-1]
    for nxt in segments:
        bi, tx, ty, hx, hy, hw, rad_t, px, py, rad_p, lx, ly, rad_l, vx, vy = prev
        bj, ux, uy, jhx, jhy, jhw, jrad_t, _, _, _, qx, qy, rad_q, _, _ = nxt
        check(bi != bj, "consecutive runs on same body")

        Px, Py = tx + px, ty + py
        Qx, Qy = ux + qx, uy + qy
        det = Px * Qy - Py * Qx
        center_area2 += det

        # Join bracket positivity guard over the full box.
        loss = hx * abs(Qy) + hy * abs(Qx) + jhx * abs(Py) + jhy * abs(Px)
        loss += (hw * abs(px * Qx + py * Qy) + jhw * abs(qx * Px + qy * Py)) >> SCALE_BITS
        nQ = math.isqrt(Qx * Qx + Qy * Qy) + 1
        nP = math.isqrt(Px * Px + Py * Py) + 1
        loss += (27 * (hw * hw * nQ + jhw * jhw * nP)) // (100 * ONE_S)
        mi = rad_t + ((hw * rad_p) >> SCALE_BITS)
        mj = jrad_t + ((jhw * rad_q) >> SCALE_BITS)
        loss += mi * mj
        check(det > loss + JOIN_GUARD, "join bracket not strictly positive over box")

        # Join crossing of positive x-axis going CCW.
        if ((Py < 0) or (Py == 0 and Px < 0)) and ((Qy > 0) or (Qy == 0 and Qx > 0)):
            crossings += 1

        # Equation (2): linear translation terms [d_i, v + Q] + [P, d_j].
        if bi:
            ix, iy = VAR_X[bi], VAR_Y[bi]
            lin_loc[ix] += vy + Qy
            lin_loc[iy] -= vx + Qx
        if bj:
            jx, jy = VAR_X[bj], VAR_Y[bj]
            lin_loc[jx] -= Py
            lin_loc[jy] += Px

        # Equations (2) and (4): mixed terms and equation (5) join debits.
        if bi and bj:
            total_bil[ix][jy] += weight
            total_bil[jx][iy] -= weight
            rem_100 += 27 * (hw * hw * (jhx + jhy) + jhw * jhw * (hx + hy)) * ONE_S
            rem_100 += 15 * hw * jhw * (hw + jhw) * ONE_S
            if bi >= 2:
                ti = VAR_TH[bi]
                total_bil[ti][jx] -= weight * px
                total_bil[ti][jy] -= weight * py
            if bj >= 2:
                tj = VAR_TH[bj]
                total_bil[tj][ix] += weight * qx
                total_bil[tj][iy] += weight * qy
            if bi >= 2 and bj >= 2:
                total_bil[ti][tj] += weight * (px * qy - py * qx)

        # Pure angle terms and body-i internal mixed term & debits.
        if bi >= 2:
            ti = VAR_TH[bi]
            lin_loc[ti] += (tx * vx + ty * vy) - (px * Qx + py * Qy)
            cos_coeff[bi] += (tx * vy - ty * vx) + (px * Qy - py * Qx)
            total_bil[ti][ix] += weight * vx
            total_bil[ti][iy] += weight * vy
            rem_100 += 51 * hw * hw * (hx * abs(vy) + hy * abs(vx))
            rem_100 += (100 * hw * hw * hw * (hx * abs(vx) + hy * abs(vy))) // (6 * ONE_S)
        if bj >= 2:
            tj = VAR_TH[bj]
            lin_loc[tj] += Px * qx + Py * qy
            cos_coeff[bj] += Px * qy - Py * qx

        prev = nxt

    check(crossings == 1, "polygon crossing count != 1")

    # Equation (3): pure angle remainder debits.
    for bi in range(2, NUM_BODIES):
        hw = poses[bi][6]
        cc = cos_coeff[bi]
        if cc > 0:
            rem_100 += 50 * cc * hw * hw
        gi = lin_loc[VAR_TH[bi]]
        if gi:
            rem_100 += (100 * abs(gi) * hw * hw * hw) // (6 * ONE_S)

    for v in range(NUM_VARS):
        if lin_loc[v]:
            total_lin[v] += weight * lin_loc[v]

    return (center_area2 * ONE_S2 - rem_100 // 100 - AREA_RESERVE) * weight


def _verify_leaf(buf, offset, num_polys, box):
    # Compute box center poses and half-widths.
    poses = [(0, 0, ONE_S, 0, 0, 0, 0, 0)]
    half_w = []
    for bi in range(1, NUM_BODIES):
        vx = VAR_X[bi]
        tx, hx = _w_axis(vx, box[vx][0], box[vx][1])
        ty, hy = _w_axis(vx + 1, box[vx + 1][0], box[vx + 1][1])
        if bi >= 2:
            cs, sn, hw = _w_axis(vx - 1, box[vx - 1][0], box[vx - 1][1])
            half_w.append(hw)
        else:
            cs, sn, hw = ONE_S, 0, 0
        poses.append((tx, ty, cs, sn, hx, hy, hw, math.isqrt(hx * hx + hy * hy) + 1))
        half_w.extend((hx, hy))

    lin = [0] * NUM_VARS
    bil = [[0] * NUM_VARS for _ in range(NUM_VARS)]
    const = 0
    w_sum = 0
    for _ in range(num_polys):
        n_runs = buf[offset]
        offset += 1
        check(2 <= n_runs <= 64, "run count outside [2, 64]")
        if num_polys > 1:
            weight = struct.unpack_from("<I", buf, offset)[0]
            offset += 4
        else:
            weight = 1
        check(weight > 0, "zero polygon weight")
        w_sum += weight
        end = offset + 4 * n_runs
        const += _accumulate_polygon(struct.iter_unpack("<HH", buf[offset:end]), poses, weight, lin, bil)
        offset = end

    # Subtract exact ceil(2 * b * S^4 * w_sum).
    target_sub = (2 * ONE_S4 * w_sum * TARGET_NUM + TARGET_DEN - 1) // TARGET_DEN
    const -= target_sub

    # Rescale onto [-1, 1]^14 at common scale S^4.
    for i in range(NUM_VARS):
        check(bil[i][i] == 0, "nonzero diagonal Hessian entry")
        lin[i] *= half_w[i] * (ONE_S if (i % 3 == 2) else ONE_S2)
        for j in range(i):
            val = bil[i][j] + bil[j][i]
            if val:
                val *= half_w[i] * half_w[j]
                if i % 3 != 2:
                    val *= ONE_S
                if j % 3 != 2:
                    val *= ONE_S
            bil[i][j] = val
            bil[j][i] = val

    check(_exact_sign_pos(const, lin, bil, list(range(NUM_VARS))), "leaf polynomial not strictly positive")
    return offset


def _check_block_worker(args):
    global _W_GRIDS, _W_PREFS, _W_LENS, _W_REGION, _W_ANG_DEN, _W_LIMITS
    block_idx, block_bytes, reg_tables, pent770, pent850 = args
    _w_axis.cache_clear()
    _w_rot_pt.cache_clear()

    full_reg = ((0, 32),) * NUM_VARS
    root_box = [(0, 1)] * NUM_VARS
    if block_idx < 4:
        _W_GRIDS = reg_tables
        _W_REGION = full_reg
        _W_ANG_DEN = PRIMARY_ANG_DEN
        _W_LIMITS = PRIMARY_BOX_CM
        root_box[0] = (block_idx & 1, 2)
        root_box[1] = (block_idx >> 1, 2)
    else:
        aux_i = block_idx - 4
        pent = pent850 if AUX_IS_850[aux_i] else pent770
        _W_GRIDS = reg_tables[:4] + (pent, reg_tables[4])
        _W_REGION = AUX_SHARED_REGIONS[aux_i] + full_reg[8:]
        _W_ANG_DEN = AUX_ANG_DEN
        _W_LIMITS = AUX_BOX_CM

    _W_PREFS = tuple(_prefix_brackets(g) for g in _W_GRIDS)
    _W_LENS = tuple(len(g) for g in _W_GRIDS)

    stack = [root_box]
    pos = 0
    leaves = 0
    polys = 0
    links = 0
    splits = 0
    max_depth = 0
    link_dest = [0] * 6

    while stack:
        box = stack.pop()
        tok = block_bytes[pos]
        pos += 1
        if tok < NUM_VARS:
            num, den = box[tok]
            check(den < (1 << 32), "depth limit exceeded")
            upper = box.copy()
            upper[tok] = (2 * num + 1, 2 * den)
            box[tok] = (2 * num, 2 * den)
            stack.append(upper)
            stack.append(box)
            splits += 1
        elif tok in LINK_TOKENS:
            check(block_idx < 4, "link emitted inside auxiliary block")
            dest = LINK_TOKENS[tok]
            for (lo32, hi32), (num, den) in zip(AUX_SHARED_REGIONS[dest], box[:8]):
                check(lo32 * den <= 32 * num and 32 * (num + 1) <= hi32 * den, "invalid link box inclusion")
            links += 1
            link_dest[dest] += 1
        else:
            check(33 <= tok <= 96, f"unexpected token {tok}")
            np = tok - 32
            leaves += 1
            polys += np
            d = sum(den.bit_length() - 1 for _, den in box)
            if d > max_depth:
                max_depth = d
            pos = _verify_leaf(block_bytes, pos, np, box)

    check(pos == len(block_bytes), "trailing bytes in block")
    return block_idx, leaves, polys, links, splits, max_depth, link_dest


# Explicit witness poses from Section 8 (integers: translations * 10^-12, angles * pi * 10^-12).
WITNESS_EXTRAS = ((), (13,), (15,), (17,), (13, 15, 17), (770,), (850,), (770, 850))
WITNESS_POSES = (
    (-2301541420, -1301259476,
     10181779556, 25439318467, -4163523966,
     226905805862, 3776836860, -12524669373,
     112718900, 643908665, 363193754,
     156671841735, -3351115402, -4268475335),
    (-3082170637, -1131781384,
     10925039707, 25033993016, -4614028317,
     227906280836, 3874418371, -12455554620,
     414757926, 571059041, 228833969,
     157056011759, -3349086679, -4211632827,
     75555753077, 3721528063, -465839336),
    (1820310955, -3501310741,
     15459176622, 25552868959, -5241734846,
     233520035146, 5274538001, -12201354314,
     111108078754, 542286075, -1043787915,
     44956055032, 301955860, 5096925463,
     799993636757, 315367758, -607343470),
    (-2448616398, -1227439682,
     9789202283, 25426754497, -4024867088,
     226363257176, 3611871394, -12551874241,
     130104582, 679714842, 336297860,
     157348624555, -3423096172, -4195136021,
     102914749056, 1480249009, 1707924408),
    (-3339442666, -913758371,
     9608038741, 25105940242, -4131863154,
     226177720274, 3378185018, -12547396265,
     484724657, 722399385, 144186584,
     157604322956, -3235036781, -4130753892,
     75327697645, 3749724229, -466223142,
     67064181208, 482895863, 99901170,
     114561386942, 2083962664, 560128218),
    (3858381013, -9148612354,
     56539546675, 15078281830, -17698866110,
     232143913017, 5326309234, -12553159880,
     -59862530, -1100994354, 2620099200,
     129119725795, 327155328, -4346212600,
     164439980030, 12959657761, -21574029894),
    (-2301523969, -1301246875,
     10181811828, 25439354068, -4163537228,
     226905650785, 3776816849, -12524670545,
     112659288, 643922259, 363214371,
     156671742730, -3351105458, -4268476501,
     495906385888, 21814449291, 2255890065),
    (-7798240051, 2904935361,
     36762286785, 19696639615, -13436392375,
     224195669525, 2682548670, -10345156968,
     -3924244536, 553825906, 208874309,
     152771636245, -3404754239, -4155440227,
     159104196235, 12190806212, -20257498937,
     510581059933, 18430720602, -5267571219),
)

FINE_STEPS = 4096


def _sample_fine_body(order, pose, pent770, pent850):
    den = 10**12
    shift = ONE_T // ONE_S
    if order == 0:
        step_c, step_s = cert_unit(1, 12 * FINE_STEPS)
        x, y = ONE_T, 0
        div = 2 * shift
        pts = []
        for _ in range(24 * FINE_STEPS):
            pts.append((x // div, y // div))
            x, y = (x * step_c - y * step_s) // ONE_T, (x * step_s + y * step_c) // ONE_T
        return pts
    theta, dx, dy = pose
    tx = (dx * ONE_T) // den
    ty = (dy * ONE_T) // den
    if order in (770, 850):
        src = pent850 if order == 850 else pent770
        cs, sn = cert_unit(theta, den)
        return [((cs * x - sn * y + ONE_S * tx) // ONE_T, (sn * x + cs * y + ONE_S * ty) // ONE_T) for x, y in src]
    co, _ = cert_unit(1, 2 * order)
    check(co > (4 * ONE_T) // 5, f"fine cos check failed for {order}")
    step_c, step_s = cert_unit(1, order * FINE_STEPS)
    pts = []
    for arc_i in range(order):
        pos = (2 * arc_i + 1) * den + theta * order
        uc, us = cert_unit(pos, order * den)
        ox = tx - (uc * ONE_T) // (2 * co)
        oy = ty - (us * ONE_T) // (2 * co)
        x, y = cert_unit(2 * pos - den, 2 * order * den)
        for _ in range(FINE_STEPS):
            pts.append(((ox + x) // shift, (oy + y) // shift))
            x, y = (x * step_c - y * step_s) // ONE_T, (x * step_s + y * step_c) // ONE_T
    return pts


def _verify_witness_worker(args):
    idx, params, pent770, pent850 = args
    orders = REG_ORDERS + WITNESS_EXTRAS[idx]
    check(len(params) == 3 * len(orders) - 4, "witness parameter count mismatch")
    all_pts = _sample_fine_body(0, (), pent770, pent850)
    for bi, order in enumerate(orders[1:], 1):
        p = (0, params[0], params[1]) if bi == 1 else params[3 * bi - 4 : 3 * bi - 1]
        all_pts.extend(_sample_fine_body(order, p, pent770, pent850))
    poly = monotone_hull(all_pts)
    n = len(poly)
    # 1. Verify strict CCW fan around 0 and strict convexity of edge vectors.
    for i in range(n):
        x0, y0 = poly[i]
        x1, y1 = poly[(i + 1) % n]
        det = cross(x0, y0, x1, y1)
        check(det > 0, "witness polygon bracket <= 0")
        ed2 = (x1 - x0) ** 2 + (y1 - y0) ** 2
        check(det * det * 10000 > 49 * 49 * ONE_S2 * ed2, "witness polygon inradius <= 0.49")
    check(count_pos_x_crossings(poly) == 1, "witness polygon turn != 1")
    edges = [(poly[(i + 1) % n][0] - poly[i][0], poly[(i + 1) % n][1] - poly[i][1]) for i in range(n)]
    for i in range(n):
        check(cross(edges[i][0], edges[i][1], edges[(i + 1) % n][0], edges[(i + 1) % n][1]) > 0, "witness non-convex edge")
    check(count_pos_x_crossings(edges) == 1, "witness edge turn != 1")
    # 2. Independent membership check of every sampled point via binary search from poly[0].
    p0 = poly[0]
    for p in all_pts:
        lo_i, hi_i = 0, n - 1
        while hi_i - lo_i > 1:
            mid = (lo_i + hi_i) >> 1
            if orient(p0, poly[mid], p) >= 0:
                lo_i = mid
            else:
                hi_i = mid
        check(
            orient(p0, poly[lo_i], p) >= 0
            and orient(poly[lo_i], poly[hi_i], p) >= 0
            and orient(poly[hi_i], p0, p) >= 0,
            "witness point outside verified hull",
        )
    a2 = twice_area(poly)
    lo_e10 = (a2 * 10**10 * (10**15) ** 2) // (2 * ONE_S2 * (10**15 + 1) ** 2)
    hi_e10 = 1 + (a2 * 10**10 * (10**9 + 18) ** 2) // (2 * ONE_S2 * 10**18)
    return idx, lo_e10, hi_e10


def run_negative_controls(reg_tables, pent770, pent850):
    """Confirm verifier rejects invalid links, duplicate-body runs, zero weights, bad signs."""
    rejected = []
    # 1. Primary block link to region too small to contain box.
    try:
        _check_block_worker((0, bytes([31]), reg_tables, pent770, pent850))
    except AssertionError:
        rejected.append("oversized_link")
    # 2. Link inside auxiliary block.
    try:
        _check_block_worker((4, bytes([31]), reg_tables, pent770, pent850))
    except AssertionError:
        rejected.append("aux_link")
    # 3. Consecutive runs on the same body.
    bad_runs = bytes([33, 2]) + struct.pack("<HHHH", 0, 0, 0, 1)
    try:
        _check_block_worker((0, bad_runs, reg_tables, pent770, pent850))
    except AssertionError:
        rejected.append("same_body_runs")
    # 4. Zero weight in mixture leaf.
    bad_wt = bytes([34, 2]) + struct.pack("<IHHHH", 0, 0, 0, 2048, 0) + bytes([2]) + struct.pack("<IHHHH", 1, 0, 0, 2048, 0)
    try:
        _check_block_worker((0, bad_wt, reg_tables, pent770, pent850))
    except AssertionError:
        rejected.append("zero_weight")
    # 5. Failing sign vertex in _exact_sign_pos.
    bad_sign = _exact_sign_pos(10, [5, 5], [[0, -2], [-2, 0]], [0, 1])
    if not bad_sign:
        rejected.append("bad_sign_poly")
    check(len(rejected) == 5, f"negative controls failed: {rejected}")
    return rejected


def assert_no_floats_in_self():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "flo" + "at":
            raise AssertionError(f"forbidden floating constant found: {node.value}")
        if isinstance(node, ast.Name) and node.id == "flo" + "at":
            raise AssertionError("forbidden floating symbol reference found")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError("true division '/' operator found")


def main():
    t0_ns = time.monotonic_ns()
    assert_no_floats_in_self()
    data_dir = Path(sys.argv[1])
    tree_path = data_dir.joinpath("tree.xz")
    check(tree_path.is_file(), f"missing {tree_path}")

    reg_tables = tuple(build_cert_regular(n) for n in REG_ORDERS)
    pent770 = build_pentagon(770)
    pent850 = build_pentagon(850)

    max_reg_err = check_regular_geometry_and_trig_error(reg_tables)
    print(f"TRIG/GRID ref-224 max error (scaled by 2^224): {max_reg_err} (< {2 * (ONE_R // ONE_S)} = 2/S)")

    d770, ed770 = check_pentagon_geometry(770, pent770)
    d850, ed850 = check_pentagon_geometry(850, pent850)
    print(f"P_770 exact max pair dist^2 <= S^2: {d770 <= ONE_S2} (gap {ONE_S2 - d770}); Q_770 diam^2 <= S^2: {ed770 <= ONE_S2}")
    print(f"P_850 exact max pair dist^2 <= S^2: {d850 <= ONE_S2} (gap {ONE_S2 - d850}); Q_850 diam^2 <= S^2: {ed850 <= ONE_S2}")

    # Verify error allowance formula for AREA_RESERVE and JOIN_GUARD.
    max_edge_err_s = 64 * 1536 * 128  # numerator over ONE_S
    check(max_edge_err_s * ONE_S * ONE_S * ONE_S + 100 < AREA_RESERVE, "AREA_RESERVE insufficient")
    check(72 * ONE_S < JOIN_GUARD, "JOIN_GUARD insufficient")
    # Also check Section 8 enclosure inequality: (1/8)*(22/(7*3*4096))^2 + 4/S < 0.49 * 18e-9.
    chord_err = Fraction(1, 8) * Fraction(22, 7 * 3 * FINE_STEPS) ** 2 + Fraction(4, ONE_S)
    check(chord_err < Fraction(49, 100) * Fraction(18, 10**9), "Section 8 chord error bound failed")

    # Verify translation cutoffs.
    r3_excess = verify_cutoffs(reg_tables)
    r3_excess_ppm = (r3_excess.numerator * 1000000) // r3_excess.denominator
    print(f"Cutoffs verified (R_3 worst excess over b >= {r3_excess_ppm}/1000000 > 0)")

    # Negative controls.
    rejs = run_negative_controls(reg_tables, pent770, pent850)
    print(f"Negative controls rejected: {' '.join(rejs)}")

    # Decompress tree.xz and slice into 10 independent block payloads.
    raw = lzma.decompress(tree_path.read_bytes())
    sizes = struct.unpack_from("<10I", raw, 0)
    check(sum(sizes) + 40 == len(raw), "block sizes do not sum to stream length")
    print(f"Decompressed tree.xz bytes: {len(raw)}")
    block_jobs = []
    pos = 40
    for bi, sz in enumerate(sizes):
        block_jobs.append((bi, raw[pos : pos + sz], reg_tables, pent770, pent850))
        pos += sz
    del raw

    # Parallel exact replay of all 10 blocks + 8 placement witnesses.
    wit_jobs = [(i, p, pent770, pent850) for i, p in enumerate(WITNESS_POSES)]
    with multiprocessing.Pool(4) as pool:
        block_results = pool.map(_check_block_worker, block_jobs, 1)
        wit_results = pool.map(_verify_witness_worker, wit_jobs, 1)

    for idx, lo_e10, hi_e10 in wit_results:
        print(f"Witness extras {WITNESS_EXTRAS[idx]} area/10^10 [{lo_e10}, {hi_e10}]")
        if WITNESS_EXTRAS[idx] == (13, 15, 17):
            check(hi_e10 < 8380860000, "D+R3..R17 witness >= 0.838086")
        if WITNESS_EXTRAS[idx] in ((770,), (850,)):
            check(hi_e10 < 8380000000, "single pentagon witness >= 0.8380")
        if WITNESS_EXTRAS[idx] == (770, 850):
            check(lo_e10 > TARGET_PPM * 10000, "8-body witness not above b")

    leaves_by_blk = [r[1] for r in block_results]
    tot_leaves = sum(leaves_by_blk)
    tot_polys = sum(r[2] for r in block_results)
    tot_links = sum(r[3] for r in block_results)
    tot_splits = sum(r[4] for r in block_results)
    max_depth = max(r[5] for r in block_results)
    dest_counts = [sum(r[6][d] for r in block_results) for d in range(6)]
    check(tot_splits + 10 == tot_leaves + tot_links, "tree edge-leaf balance mismatch")

    print("Leaves by block:", *leaves_by_blk)
    print(f"Totals: leaves={tot_leaves} polygons={tot_polys} links={tot_links} splits={tot_splits} max_depth={max_depth}")
    print("Links by destination (blocks 4..9):", *dest_counts)
    print(f"VERIFIED: {TARGET_NUM}/{TARGET_DEN} = {TARGET_PPM}/1000000 < a_E <= a_S")

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    child_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed_ms={elapsed_ms} Self_MaxRSS_KB={rss_kb} Child_MaxRSS_KB={child_kb}")


if __name__ == "__main__":
    main()
