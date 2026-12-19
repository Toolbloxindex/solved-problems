#!/usr/bin/env python3
"""
Clean-room, zero-float blind verifier for Moonshot 33 Step 2 (Moser's Worm Problem).
Stdlib only: sys, os, lzma, math, fractions, random, time, resource.
Zero floats, zero imports from codex_step2.
"""

import lzma
import os
import random
import resource
import sys
import time
from fractions import Fraction
from math import gcd, isqrt

# Constants from manuscript Section 7
G_SCALE = 10**10
P_BASE = 10**60
N_HINT = 10**30

# Exact hexagon rows (u, v, h) representing u*x + v*y <= h (manuscript Section 2)
ROWS_E = [
    (-9863871084, -1644398750, 0),
    (-677858970, -9976998908, -149980980),
    (0, -10000000000, 0),
    (7527631592, 6582914447, 5593803954),
    (6801810519, 7330441573, 5166013110),
    (4431730526, 8964360799, 4550885018),
]

ROWS_S = [
    (-9877594695, -1559847120, 0),
    (-8917819243, -4524654677, -465320774),
    (0, -10000000000, 0),
    (7494113298, 6621047188, 5064821967),
    (6690947811, 7431770811, 4772743583),
    (5198858039, 8542357701, 5061238490),
]

# Expected exact area fractions from manuscript Section 2
EXPECTED_AREA_E = Fraction(
    9028393016125707493131003321005521163102965505774969674409076590579869365240301415142740115,
    37016811958721852939941637132785835308457014677595272002211007357953062452804002371555102047,
)
EXPECTED_AREA_S = Fraction(
    716921331698141064879362691319300805119073537309508001982176012257547237539753170689121697491,
    2885111405398478519465414945027063647202968308369200731296927696083979675964775062584939811560,
)

CUTOFF_E = Fraction(2439, 10000)
CUTOFF_S = Fraction(24849, 100000)

EXPECTED_TRIPLES_E = [
    (0, 1, 3), (0, 1, 4), (0, 1, 5),
    (0, 2, 3), (0, 2, 4), (0, 2, 5),
]
EXPECTED_TRIPLES_S = [
    (0, 2, 3), (0, 2, 4), (0, 2, 5),
    (1, 2, 3), (1, 2, 4), (1, 2, 5),
]


def cross2(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot2(a, b):
    return a[0] * b[0] + a[1] * b[1]


def verify_polygon_and_triples(name, rows, expected_area, cutoff, expected_triples):
    n = len(rows)
    if n != 6:
        raise ValueError(f"{name}: expected 6 rows, got {n}")

    # Verify consecutive cross products d_i > 0 and compute vertices
    verts = []
    for i in range(n):
        u0, v0, h0 = rows[i]
        u1, v1, h1 = rows[(i + 1) % n]
        di = u0 * v1 - v0 * u1
        if di <= 0:
            raise ValueError(f"{name}: d_{i} = {di} <= 0")
        vx = Fraction(h0 * v1 - v0 * h1, di)
        vy = Fraction(u0 * h1 - h0 * u1, di)
        # Check incident equalities and strict other inequalities
        for j, (uj, vj, hj) in enumerate(rows):
            val = uj * vx + vj * vy
            if j == i or j == (i + 1) % n:
                if val != hj:
                    raise ValueError(f"{name}: V_{i} fails equality on row {j}")
            else:
                if val >= hj:
                    raise ValueError(f"{name}: V_{i} not strictly inside row {j}")
        verts.append((vx, vy))

    # Check interior average o
    ox = sum(v[0] for v in verts) / n
    oy = sum(v[1] for v in verts) / n
    for j, (uj, vj, hj) in enumerate(rows):
        if uj * ox + vj * oy >= hj:
            raise ValueError(f"{name}: centroid not strictly inside row {j}")

    # Check exact area via shoelace (counterclockwise triangles from centroid)
    area2_o = Fraction(0)
    area2 = Fraction(0)
    for i in range(n):
        a = verts[(i - 1) % n]
        b = verts[i]
        tri_o = (a[0] - ox) * (b[1] - oy) - (a[1] - oy) * (b[0] - ox)
        if tri_o <= 0:
            raise ValueError(f"{name}: triangle {i} from centroid not positively oriented")
        area2_o += tri_o
        area2 += a[0] * b[1] - a[1] * b[0]
    if area2 != area2_o:
        raise ValueError(f"{name}: centroid shoelace mismatch")
    area = area2 / 2
    if area != expected_area:
        raise ValueError(f"{name}: area mismatch: {area} != {expected_area}")
    if area >= cutoff:
        raise ValueError(f"{name}: area {area} not < cutoff {cutoff}")

    # 12-digit exact decimal enclosure
    p, q = area.numerator, area.denominator
    scale = 10**12
    quo, rem = divmod(p * scale, q)
    if rem == 0:
        raise ValueError(f"{name}: unexpected exact 12-digit termination")
    enc_lo = f"0.{quo:012d}"
    enc_hi = f"0.{quo + 1:012d}"

    # Check unit segment coverage: some vertex pair at squared distance >= 1
    max_d2 = Fraction(0)
    best_pair = None
    for i in range(n):
        for j in range(i + 1, n):
            dx = verts[i][0] - verts[j][0]
            dy = verts[i][1] - verts[j][1]
            d2 = dx * dx + dy * dy
            if d2 > max_d2:
                max_d2 = d2
                best_pair = (i, j)
    if max_d2 < 1:
        raise ValueError(f"{name}: max vertex squared distance {max_d2} < 1")

    # Verify all pairs of normals are nonparallel
    normals = [(r[0], r[1]) for r in rows]
    for i in range(n):
        if normals[i] == (0, 0):
            raise ValueError(f"{name}: zero normal at row {i}")
        for j in range(i + 1, n):
            if cross2(normals[i], normals[j]) == 0:
                raise ValueError(f"{name}: parallel normals at rows {i}, {j}")

    # Enumerate all positive triples
    triples = []
    triple_indices = []
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                c1 = cross2(normals[j], normals[k])
                c2 = cross2(normals[k], normals[i])
                c3 = cross2(normals[i], normals[j])
                if (c1 > 0 and c2 > 0 and c3 > 0) or (c1 < 0 and c2 < 0 and c3 < 0):
                    l1, l2, l3 = abs(c1), abs(c2), abs(c3)
                    # Check exact zero vector combination
                    sx = l1 * normals[i][0] + l2 * normals[j][0] + l3 * normals[k][0]
                    sy = l1 * normals[i][1] + l2 * normals[j][1] + l3 * normals[k][1]
                    if sx != 0 or sy != 0:
                        raise ValueError(f"{name}: triple {(i, j, k)} fails zero sum")
                    h_t = l1 * rows[i][2] + l2 * rows[j][2] + l3 * rows[k][2]
                    if h_t <= 0:
                        raise ValueError(f"{name}: triple {(i, j, k)} has h_T = {h_t} <= 0")
                    v_list = [
                        (l1 * normals[i][0], l1 * normals[i][1]),
                        (l2 * normals[j][0], l2 * normals[j][1]),
                        (l3 * normals[k][0], l3 * normals[k][1]),
                    ]
                    triples.append((v_list, h_t, (i, j, k), (l1, l2, l3)))
                    triple_indices.append((i, j, k))

    if triple_indices != expected_triples:
        raise ValueError(f"{name}: triples mismatch: {triple_indices} != {expected_triples}")

    return verts, triples, (enc_lo, enc_hi), max_d2, best_pair


def verify_prior_comparison_areas():
    def quad_area(params, last_two_offsets):
        rows = []
        offsets = [Fraction(0), Fraction(0), last_two_offsets[0], last_two_offsets[1]]
        for t, off in zip(params, offsets):
            a, b = t.numerator, t.denominator
            denom = b * b + a * a
            u = (b * b - a * a) * off.denominator
            v = (2 * a * b) * off.denominator
            h = off.numerator * denom
            rows.append((u, v, h))
        verts = []
        for i in range(4):
            u0, v0, h0 = rows[i]
            u1, v1, h1 = rows[(i + 1) % 4]
            di = u0 * v1 - v0 * u1
            if di <= 0:
                raise ValueError("prior quad non-positive det")
            verts.append((Fraction(h0 * v1 - v0 * h1, di), Fraction(u0 * h1 - h0 * u1, di)))
        for i, (vx, vy) in enumerate(verts):
            for j, (uj, vj, hj) in enumerate(rows):
                val = uj * vx + vj * vy
                if j == i or j == (i + 1) % 4:
                    if val != hj:
                        raise ValueError("prior quad eq failed")
                elif val >= hj:
                    raise ValueError("prior quad strict ineq failed")
        area2 = sum(
            verts[(i - 1) % 4][0] * verts[i][1] - verts[(i - 1) % 4][1] * verts[i][0]
            for i in range(4)
        )
        return area2 / 2

    a_k = quad_area(
        [Fraction(-631, 58), Fraction(-1, 1), Fraction(7, 16), Fraction(37, 56)],
        [Fraction(130783, 250000), Fraction(446199, 10**6)],
    )
    a_b = quad_area(
        [Fraction(-28076, 1851), Fraction(-1, 1), Fraction(856, 1997), Fraction(337, 635)],
        [Fraction(98801, 200000), Fraction(493577, 10**6)],
    )
    exp_ak = Fraction(7170601298323360123534337, 29109471743520000000000000)
    exp_ab = Fraction(
        317782408562042256759696368212683994370699,
        1237950246312769767926301266911000000000000,
    )
    if a_k != exp_ak:
        raise ValueError(f"A_K mismatch: {a_k} != {exp_ak}")
    if a_b != exp_ab:
        raise ValueError(f"A_B mismatch: {a_b} != {exp_ab}")

    l_e = Fraction(239, 1000)
    l_s = Fraction(1207, 5000)
    gap_e_ok = 100 * (a_k - CUTOFF_E) > 33 * (a_k - l_e)
    gap_s_ok = 100 * (a_b - CUTOFF_S) > 53 * (a_b - l_s)
    if not gap_e_ok or not gap_s_ok:
        raise ValueError("gap reduction check failed")

    # Integer tenth-of-percent floor for reporting
    pct_e_10 = int((1000 * (a_k - CUTOFF_E)) // (a_k - l_e))
    pct_s_10 = int((1000 * (a_b - CUTOFF_S)) // (a_b - l_s))
    return pct_e_10, pct_s_10


class StrictXZLineReader:
    """Streams exactly one XZ stream, rejecting trailing bytes, garbage, or partial lines."""

    def __init__(self, path):
        self.f = open(path, "rb")
        self.dec = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)
        self.buf = b""
        self.lines = []
        self.idx = 0
        self.eof_phys = False
        self.exhausted = False

    def close(self):
        self.f.close()

    def _fill(self):
        while self.idx >= len(self.lines):
            if self.eof_phys:
                if not self.dec.eof:
                    raise ValueError("XZ stream ended without EOF marker")
                if self.dec.unused_data:
                    raise ValueError("Trailing unused data after XZ stream")
                if self.buf:
                    raise ValueError("Unterminated final line in XZ stream")
                self.exhausted = True
                return False
            chunk = self.f.read(1 << 18)
            if not chunk:
                self.eof_phys = True
                continue
            out = self.dec.decompress(chunk)
            if self.dec.eof:
                if self.dec.unused_data:
                    raise ValueError("Concatenated or trailing data after XZ end marker")
                extra = self.f.read(1)
                if extra:
                    raise ValueError("Physical bytes remain after XZ end marker")
                self.eof_phys = True
            if out:
                data = self.buf + out
                parts = data.split(b"\n")
                self.buf = parts.pop()
                self.lines = parts
                self.idx = 0

    def next_line(self):
        if self.idx >= len(self.lines):
            self._fill()
            if self.exhausted:
                return None
        line = self.lines[self.idx]
        self.idx += 1
        return line


def parse_int_strict(tok):
    # Strictly ASCII signed decimal integer
    if not tok:
        raise ValueError("empty integer token")
    start = 1 if tok[0:1] == b"-" else 0
    if start == len(tok):
        raise ValueError(f"invalid integer token: {tok!r}")
    for byte in tok[start:]:
        if byte < 48 or byte > 57:
            raise ValueError(f"non-digit in integer token: {tok!r}")
    return int(tok)


def clip_int(z, lo, hi):
    if z < lo:
        return lo
    if z > hi:
        return hi
    return z


def check_chain(side_slopes, bottom_v, lo_sep, hi_sep, width_mult, p_e, full_b, trial_t):
    """
    Exact integer verification of one chain (manuscript Sections 5, 6, 7).
    side_slopes: dict mapping reduced (a, b) with b > 0 to [fx, fy].
    lo_sep, hi_sep: None or integer numerator (slope = num / G_SCALE).
    Returns exact integer b_s = min_j (y_j + d_j).
    """
    # Insert finite separator slopes with zero increment if absent
    lo_key = None
    hi_key = None
    if lo_sep is not None:
        g = gcd(abs(lo_sep), G_SCALE)
        lo_key = (lo_sep // g, G_SCALE // g)
        if lo_key not in side_slopes:
            side_slopes[lo_key] = [0, 0]
    if hi_sep is not None:
        g = gcd(abs(hi_sep), G_SCALE)
        hi_key = (hi_sep // g, G_SCALE // g)
        if hi_key not in side_slopes:
            side_slopes[hi_key] = [0, 0]

    # Sort slopes by hint then verify strict increasing order by exact cross multiplication
    items = []
    for (a, b), (fx, fy) in side_slopes.items():
        hint = (N_HINT * a) // b
        items.append((hint, a, b, fx, fy))
    items.sort(key=lambda r: (r[0], r[1], r[2]))

    # Re-sort any tied hints exactly (or assert exact order via cross multiplication)
    n = len(items)
    for idx in range(n - 1):
        a1, b1 = items[idx][1], items[idx][2]
        a2, b2 = items[idx + 1][1], items[idx + 1][2]
        if a1 * b2 >= a2 * b1:
            # Handle any rare hint tie properly by exact Fraction sort
            items.sort(key=lambda r: Fraction(r[1], r[2]))
            break
    for idx in range(n - 1):
        a1, b1 = items[idx][1], items[idx][2]
        a2, b2 = items[idx + 1][1], items[idx + 1][2]
        if a1 * b2 >= a2 * b1:
            raise ValueError("Slopes not strictly increasing after exact sort")

    # Find 1-based k (lower endpoint) and m (one less than 1-based upper endpoint)
    k = 0
    m = n
    for idx, (_, a, b, _, _) in enumerate(items):
        key = (a, b)
        if lo_key is not None and key == lo_key:
            k = idx + 1
        if hi_key is not None and key == hi_key:
            m = idx
    if lo_key is not None and k == 0:
        raise ValueError("Lower separator missing from slope list")
    if hi_key is not None and m == n:
        raise ValueError("Upper separator missing from slope list")
    if not (0 <= k <= m <= n):
        raise ValueError(f"Invalid chain interval: k={k}, m={m}, n={n}")

    # Cumulative sums G_s(j) = (U_j, V_j) for j = 0..n
    u_arr = [0] * (n + 1)
    v_arr = [0] * (n + 1)
    cur_u = 0
    cur_v = bottom_v
    u_arr[0] = cur_u
    v_arr[0] = cur_v
    for idx, (_, _, _, fx, fy) in enumerate(items):
        cur_u += fx
        cur_v += fy
        u_arr[idx + 1] = cur_u
        v_arr[idx + 1] = cur_v

    # Chain width D
    d_width = width_mult * p_e
    if hi_key is None:
        if u_arr[n] > d_width:
            d_width = u_arr[n]
    if d_width < 0 or d_width >= trial_t:
        raise ValueError(f"Invalid chain width D={d_width}, T={trial_t}")

    t2 = trial_t * trial_t
    c_d = isqrt(t2 - d_width * d_width)
    delta_tri = isqrt(3 * (t2 - d_width * d_width))

    def c_fn(val):
        rem = t2 - val * val
        if rem < 0:
            raise ValueError("Negative square root argument in c(t)")
        return isqrt(rem)

    def w_fn(a, b):
        if a == 0:
            return 0
        sgn = 1 if a > 0 else -1
        root = isqrt(((N_HINT * a) * (N_HINT * a)) // (a * a + b * b))
        return (trial_t * sgn * root) // N_HINT

    def p_fn(j, a, b):
        w = w_fn(a, b)
        if j > m:  # j not in O
            return w
        eta = -1 if j >= k else 1  # j in I vs not in I
        v_mid = clip_int((d_width + eta * delta_tri) // 2, 0, d_width)
        if w < 0:
            return clip_int(d_width + w, 0, v_mid)
        return clip_int(w, v_mid, d_width)

    # Propose x_j
    x_arr = [0] * (n + 1)
    for j in range(1, n + 1):
        _, a_j, b_j, _, _ = items[j - 1]
        pj_mu = p_fn(j, a_j, b_j)
        if j < n:
            _, a_next, b_next, _, _ = items[j]
            t_j = p_fn(j, a_next, b_next)
        elif j <= m:
            t_j = d_width
        else:
            t_j = trial_t
        uj = u_arr[j]
        hi_cand = uj if uj < t_j else t_j
        x_arr[j] = pj_mu if pj_mu > hi_cand else hi_cand

    # Verify x_j bounds, compute y_j and d_j
    y_arr = [0] * (n + 1)
    d_arr = [0] * (n + 1)
    for j in range(n + 1):
        xj = x_arr[j]
        if xj < -trial_t or xj > trial_t:
            raise ValueError(f"|x_{j}| > T")
        if j <= m and (xj < 0 or xj > d_width):
            raise ValueError(f"x_{j} outside [0, D] on O")

        delta = xj - u_arr[j]
        if delta == 0:
            y_arr[j] = v_arr[j]
        elif delta > 0:
            if j == 0:
                raise ValueError("Nonexistent slope mu_0 referenced")
            _, aj, bj, _, _ = items[j - 1]
            y_arr[j] = v_arr[j] + (aj * delta) // bj
        else:
            if j == n:
                raise ValueError("Nonexistent slope mu_{n+1} referenced")
            _, aj1, bj1, _, _ = items[j]
            y_arr[j] = v_arr[j] + (aj1 * delta) // bj1

        cx = c_fn(xj)
        if j > m:  # j not in O
            d_arr[j] = cx
        elif j >= k:  # j in O and I
            alt = c_d + c_fn(d_width - xj)
            d_arr[j] = cx if cx < alt else alt
        else:  # j in O \ I
            c1 = 2 * c_d + cx
            c2 = c_d + c_fn(d_width - xj)
            d_arr[j] = c1 if c1 < c2 else c2

    # Exact integer norm checks against FULL budget B
    b2 = full_b * full_b
    for j in range(k, n + 1):
        if x_arr[j] * x_arr[j] + d_arr[j] * d_arr[j] > b2:
            raise ValueError(f"Norm check failed at j={j} in I")
    for j in range(m + 1):
        xj = x_arr[j]
        dj = d_arr[j]
        for i in range(j):
            dx = xj - x_arr[i]
            dy = dj - d_arr[i]
            if dx * dx + dy * dy > b2:
                raise ValueError(f"Pairwise norm check failed at i={i}, j={j} in O")

    b_s = y_arr[0] + d_arr[0]
    for j in range(1, n + 1):
        val = y_arr[j] + d_arr[j]
        if val < b_s:
            b_s = val
    return b_s


def verify_tree_worker(path, triples, allow_reflect, comp_c, worker_mod, worker_rem, collect_worked=False):
    """
    Traverses entire XZ tree verifying every node structure, placement, order split,
    exact exhaustion, tree identity L = 1 + 5A + S, and checks leaves with
    leaf_index % worker_mod == worker_rem.
    """
    reader = StrictXZLineReader(path)
    try:
        # Explicit iterative DFS stack to avoid Python recursion limits
        # Each frame:
        #   ("A", child_idx, menu_entry)  -> after finishing child_idx, move to next or pop path
        #   ("S", side, child_idx, old_lo, old_hi, split_num)
        a_count = 0
        s_count = 0
        l_count = 0
        l_checked = 0
        reflected_count = 0
        signed_leaf_count = 0
        distinct_mats = set() if worker_rem == 0 else None
        worked_info = None

        path_stack = []  # list of (menu, selected_idx) where menu[t] = ([(u,v),...], h)
        # bounds[side] = [lo_num_or_None, hi_num_or_None]
        bounds = [[None, None], [None, None]]
        frames = []

        # Helper to parse and push/process one node
        expect_node = True
        while True:
            if expect_node:
                raw = reader.next_line()
                if raw is None:
                    raise ValueError("Unexpected EOF while expecting tree node")
                toks = raw.split(b" ")
                if not toks:
                    raise ValueError("Empty record line")
                tag = toks[0]

                if tag == b"A":
                    if len(toks) != 4:
                        raise ValueError(f"Bad A record arity: {len(toks)}")
                    a = parse_int_strict(toks[1])
                    b = parse_int_strict(toks[2])
                    eps = parse_int_strict(toks[3])
                    if eps != 1 and eps != -1:
                        raise ValueError(f"Invalid sign {eps}")
                    if not allow_reflect and eps != 1:
                        raise ValueError(f"Reflection (sign={eps}) forbidden in proper-motion tree")
                    if eps == -1:
                        reflected_count += 1

                    d0 = b * b + a * a
                    if d0 <= 0:
                        raise ValueError("Zero rotation denominator D0")
                    p = b * b - a * a
                    q = 2 * a * b
                    if p * p + q * q != d0 * d0:
                        raise ValueError("Orthogonality identity failed")
                    det_num = eps * p * p + eps * q * q
                    if det_num != eps * d0 * d0:
                        raise ValueError("Determinant numerator identity failed")

                    if distinct_mats is not None:
                        gp = gcd(abs(p), d0)
                        gq = gcd(abs(q), d0)
                        distinct_mats.add((eps, p // gp, d0 // gp, q // gq, d0 // gq))

                    # Build menu of 6 triples: M = (1/D0) [[eps*p, -eps*q], [q, p]]
                    menu = []
                    for v_list, h_t, _, _ in triples:
                        vecs = []
                        for vx, vy in v_list:
                            mx = eps * p * vx - eps * q * vy
                            my = q * vx + p * vy
                            vecs.append((mx, my))
                        h_scaled = d0 * h_t
                        if h_scaled <= 0:
                            raise ValueError("Non-positive scaled RHS h")
                        menu.append((vecs, h_scaled))

                    a_count += 1
                    path_stack.append([menu, 0])
                    frames.append(["A", 0])
                    expect_node = True
                    continue

                elif tag == b"S":
                    if len(toks) != 3:
                        raise ValueError(f"Bad S record arity: {len(toks)}")
                    side = parse_int_strict(toks[1])
                    num = parse_int_strict(toks[2])
                    if side != 0 and side != 1:
                        raise ValueError(f"Invalid side {side}")
                    old_lo, old_hi = bounds[side][0], bounds[side][1]
                    if old_lo is not None and num <= old_lo:
                        raise ValueError(f"Split {num} not > lo {old_lo} on side {side}")
                    if old_hi is not None and num >= old_hi:
                        raise ValueError(f"Split {num} not < hi {old_hi} on side {side}")
                    s_count += 1
                    # First child is FALSE -> replaces upper endpoint with num
                    bounds[side][1] = num
                    frames.append(["S", 0, side, old_lo, old_hi, num])
                    expect_node = True
                    continue

                elif tag == b"L":
                    if len(toks) < 6 or (len(toks) - 4) % 2 != 0:
                        raise ValueError(f"Bad L record arity: {len(toks)}")
                    leaf_idx = l_count
                    l_count += 1

                    # Check basic syntax and signed flag for ALL leaves across all workers
                    exp_e = parse_int_strict(toks[1])
                    if exp_e < 3 or exp_e > 10:
                        raise ValueError(f"Invalid exponent {exp_e}")
                    r_w = parse_int_strict(toks[2])
                    l_w = parse_int_strict(toks[3])
                    if r_w < 0 or l_w < 0:
                        raise ValueError("Negative chain width multiplier")

                    has_signed = False
                    num_pairs = (len(toks) - 4) // 2
                    if worker_rem == 0:
                        for idx_p in range(num_pairs):
                            ii = parse_int_strict(toks[4 + 2 * idx_p])
                            if ii < 0:
                                raise ValueError("Negative pair index")
                            if ii & 15:
                                has_signed = True
                        if has_signed:
                            signed_leaf_count += 1

                    if leaf_idx % worker_mod == worker_rem:
                        l_checked += 1
                        p_e = P_BASE * (10 ** (10 - exp_e))
                        budget_b = 0
                        bottom_rv = 0
                        r_slopes = {}
                        l_slopes = {}
                        path_len = len(path_stack)

                        for idx_p in range(num_pairs):
                            ii = parse_int_strict(toks[4 + 2 * idx_p])
                            ww = parse_int_strict(toks[5 + 2 * idx_p])
                            if ii < 0 or ww <= 0:
                                raise ValueError("Invalid pair index or non-positive weight")
                            pj = ii >> 4
                            tt = ii & 15
                            if pj >= path_len or tt > 6:
                                raise ValueError(f"Out-of-range path/comp index: j={pj}, t={tt}")
                            menu, sel_idx = path_stack[pj]
                            t_vecs, h_val = menu[sel_idx]
                            if tt == 0:
                                m_mul = (ww * p_e) // h_val
                                if m_mul <= 0:
                                    raise ValueError("m <= 0 for uncompared term")
                                b_term = m_mul * h_val
                                if b_term <= 0:
                                    raise ValueError("b_term <= 0")
                                budget_b += b_term
                                for vx, vy in t_vecs:
                                    if vx > 0:
                                        g = gcd(abs(vy), vx)
                                        key = (vy // g, vx // g)
                                        if key in r_slopes:
                                            r_slopes[key][0] += m_mul * vx
                                            r_slopes[key][1] += m_mul * vy
                                        else:
                                            r_slopes[key] = [m_mul * vx, m_mul * vy]
                                    elif vx < 0:
                                        ax = -vx
                                        g = gcd(abs(vy), ax)
                                        key = (vy // g, ax // g)
                                        if key in l_slopes:
                                            l_slopes[key][0] += m_mul * ax
                                            l_slopes[key][1] += m_mul * vy
                                        else:
                                            l_slopes[key] = [m_mul * ax, m_mul * vy]
                                    elif vy < 0:
                                        bottom_rv += m_mul * vy
                            else:
                                j_vecs, k_val = menu[tt - 1]
                                m_mul = ((1 + comp_c) * ww * p_e) // h_val
                                n_mul = (comp_c * ww * p_e) // k_val
                                if m_mul <= 0:
                                    raise ValueError("m <= 0 for signed term")
                                b_term = m_mul * h_val - n_mul * k_val
                                if b_term <= 0:
                                    raise ValueError(f"Non-positive net RHS b={b_term}")
                                budget_b += b_term
                                for vx, vy in t_vecs:
                                    if vx > 0:
                                        g = gcd(abs(vy), vx)
                                        key = (vy // g, vx // g)
                                        if key in r_slopes:
                                            r_slopes[key][0] += m_mul * vx
                                            r_slopes[key][1] += m_mul * vy
                                        else:
                                            r_slopes[key] = [m_mul * vx, m_mul * vy]
                                    elif vx < 0:
                                        ax = -vx
                                        g = gcd(abs(vy), ax)
                                        key = (vy // g, ax // g)
                                        if key in l_slopes:
                                            l_slopes[key][0] += m_mul * ax
                                            l_slopes[key][1] += m_mul * vy
                                        else:
                                            l_slopes[key] = [m_mul * ax, m_mul * vy]
                                    elif vy < 0:
                                        bottom_rv += m_mul * vy
                                if n_mul > 0:
                                    for vx, vy in j_vecs:
                                        if vx > 0:
                                            g = gcd(abs(vy), vx)
                                            key = (vy // g, vx // g)
                                            if key in r_slopes:
                                                r_slopes[key][0] -= n_mul * vx
                                                r_slopes[key][1] -= n_mul * vy
                                            else:
                                                r_slopes[key] = [-n_mul * vx, -n_mul * vy]
                                        elif vx < 0:
                                            ax = -vx
                                            g = gcd(abs(vy), ax)
                                            key = (vy // g, ax // g)
                                            if key in l_slopes:
                                                l_slopes[key][0] -= n_mul * ax
                                                l_slopes[key][1] -= n_mul * vy
                                            else:
                                                l_slopes[key] = [-n_mul * ax, -n_mul * vy]
                                        elif vy < 0:
                                            bottom_rv -= n_mul * vy

                        if budget_b <= 0:
                            raise ValueError("Non-positive total leaf budget B")
                        trial_t = budget_b - 8
                        if trial_t <= 0:
                            raise ValueError("Non-positive trial radius T = B - 8")

                        b_r = check_chain(
                            r_slopes, bottom_rv, bounds[0][0], bounds[0][1], r_w, p_e, budget_b, trial_t
                        )
                        b_l = check_chain(
                            l_slopes, 0, bounds[1][0], bounds[1][1], l_w, p_e, budget_b, trial_t
                        )
                        if b_r + b_l < 0:
                            raise ValueError(f"Leaf {leaf_idx} failed b_R + b_L >= 0")

                        if collect_worked and leaf_idx == 0:
                            worked_info = (
                                (10**9 * b_r) // budget_b,
                                (10**9 * b_l) // budget_b,
                            )

                    expect_node = False
                else:
                    raise ValueError(f"Unknown record tag: {tag!r}")

            # Advance parent frames after completing a subtree
            if not frames:
                break
            top = frames[-1]
            if top[0] == "A":
                next_c = top[1] + 1
                if next_c < 6:
                    top[1] = next_c
                    path_stack[-1][1] = next_c
                    expect_node = True
                else:
                    frames.pop()
                    path_stack.pop()
                    expect_node = False
            else:  # "S"
                if top[1] == 0:
                    # Completed FALSE child; now do TRUE child -> replace lower endpoint with num
                    side, old_lo, old_hi, num = top[2], top[3], top[4], top[5]
                    bounds[side][0] = num
                    bounds[side][1] = old_hi
                    top[1] = 1
                    expect_node = True
                else:
                    # Completed TRUE child; restore bounds
                    side, old_lo, old_hi = top[2], top[3], top[4]
                    bounds[side][0] = old_lo
                    bounds[side][1] = old_hi
                    frames.pop()
                    expect_node = False

        # Explicit root state check
        if path_stack:
            raise ValueError("Path stack not empty at end of traversal")
        if bounds != [[None, None], [None, None]]:
            raise ValueError("Root bounds not restored at end of traversal")

        # Require exact exhaustion
        trailing = reader.next_line()
        if trailing is not None:
            raise ValueError("Trailing record after root tree finished")
        if not reader.exhausted:
            raise ValueError("XZ stream not cleanly exhausted")

        # Tree arity identity: L = 1 + 5A + S
        if l_count != 1 + 5 * a_count + s_count:
            raise ValueError(f"Tree identity failed: L={l_count} != 1 + 5*{a_count} + {s_count}")

        # Verify expected leaf share
        expected_checked = (l_count - worker_rem + worker_mod - 1) // worker_mod if l_count > worker_rem else 0
        if l_checked != expected_checked:
            raise ValueError(f"Worker leaf count mismatch: {l_checked} != {expected_checked}")

        return {
            "A": a_count,
            "S": s_count,
            "L": l_count,
            "L_checked": l_checked,
            "reflected": reflected_count,
            "signed_leaves": signed_leaf_count,
            "distinct_mats": len(distinct_mats) if distinct_mats is not None else 0,
            "worked": worked_info,
        }
    finally:
        reader.close()


def verify_tree_parallel(path, triples, allow_reflect, comp_c, n_workers, collect_worked=False):
    if n_workers == 1:
        return verify_tree_worker(path, triples, allow_reflect, comp_c, 1, 0, collect_worked)

    fds = []
    pids = []
    for rem in range(1, n_workers):
        rfd, wfd = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(rfd)
            try:
                res = verify_tree_worker(path, triples, allow_reflect, comp_c, n_workers, rem, False)
                msg = f"OK {res['A']} {res['S']} {res['L']} {res['L_checked']}\n".encode("ascii")
                os.write(wfd, msg)
                os.close(wfd)
                os._exit(0)
            except BaseException as exc:
                err = f"ERR {exc}\n".encode("utf-8", errors="replace")[:4000]
                os.write(wfd, err)
                os.close(wfd)
                os._exit(1)
        else:
            os.close(wfd)
            fds.append(rfd)
            pids.append(pid)

    parent_res = verify_tree_worker(path, triples, allow_reflect, comp_c, n_workers, 0, collect_worked)
    total_checked = parent_res["L_checked"]
    for rfd, pid in zip(fds, pids):
        data = b""
        while True:
            chunk = os.read(rfd, 4096)
            if not chunk:
                break
            data += chunk
        os.close(rfd)
        _, status = os.waitpid(pid, 0)
        if not os.WIFEXITED(status) or os.WEXITSTATUS(status) != 0:
            raise RuntimeError(f"Worker failed on {path}: {data.decode('utf-8', errors='replace').strip()}")
        parts = data.decode("ascii").strip().split(" ")
        if parts[0] != "OK":
            raise RuntimeError(f"Worker error on {path}: {data}")
        wa, ws, wl, wchk = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
        if (wa, ws, wl) != (parent_res["A"], parent_res["S"], parent_res["L"]):
            raise RuntimeError(f"Worker count mismatch on {path}")
        total_checked += wchk

    if total_checked != parent_res["L"]:
        raise RuntimeError(f"Total checked leaves {total_checked} != L={parent_res['L']}")
    parent_res["L_checked"] = total_checked
    return parent_res


# --- Exact zero-float adversarial worm testing ---

def build_rational_rotations():
    """
    Generate exact unit vectors (p/d, q/d) from Pythagorean triples covering the full circle
    evenly enough for testing arbitrary length-1 polygonal worms.
    """
    # Use rational parameter t = a/b in [-1, 1] and its reciprocal / quadrant reflections
    base = set()
    # Grid of t = a / 60 for a in 0..60
    for a in range(61):
        b = 60
        g = gcd(a, b)
        ar, br = a // g, b // g
        d = br * br + ar * ar
        p = br * br - ar * ar
        q = 2 * ar * br
        # All 8 symmetries (signed swaps of (p, q)) keep p^2 + q^2 = d^2
        for sx in (1, -1):
            for sy in (1, -1):
                base.add((sx * p, sy * q, d))
                base.add((sx * q, sy * p, d))
    return sorted(base)


def fit_worm_exact(pts, rows, triples, allow_reflect, rots, extra_angles=None):
    """
    Finds an exact Fraction motion (M, t) with M^T M = I (and det M = +1 if not allow_reflect)
    such that every vertex P in pts satisfies n_i . (M^T P + t) <= h_i.
    Verifies every vertex explicitly in exact Fraction arithmetic.
    """
    normals = [(r[0], r[1]) for r in rows]
    hs = [r[2] for r in rows]
    signs = (1, -1) if allow_reflect else (1,)

    candidates = rots
    if extra_angles:
        candidates = list(extra_angles) + rots

    for eps in signs:
        for p, q, d0 in candidates:
            # M = (1/d0) * [[eps*p, -eps*q], [q, p]]
            # Compute rhs[i] = h_i - max_P (M n_i . P)
            rhs = []
            for i in range(6):
                ux, vy = normals[i]
                mnx = Fraction(eps * p * ux - eps * q * vy, d0)
                mny = Fraction(q * ux + p * vy, d0)
                sup = mnx * pts[0][0] + mny * pts[0][1]
                for pt in pts[1:]:
                    val = mnx * pt[0] + mny * pt[1]
                    if val > sup:
                        sup = val
                rhs.append(hs[i] - sup)

            # Fast positive-triple feasibility check
            feasible = True
            for _, h_t, idxs, lams in triples:
                s_val = lams[0] * rhs[idxs[0]] + lams[1] * rhs[idxs[1]] + lams[2] * rhs[idxs[2]]
                if s_val < 0:
                    feasible = False
                    break
            if not feasible:
                continue

            # Solve for an explicit vertex t of the feasible translation polytope
            for i in range(6):
                u0, v0 = normals[i]
                r0 = rhs[i]
                for j in range(i + 1, 6):
                    u1, v1 = normals[j]
                    r1 = rhs[j]
                    det = u0 * v1 - v0 * u1
                    tx = Fraction(r0 * v1 - v0 * r1, det)
                    ty = Fraction(u0 * r1 - r0 * u1, det)
                    ok_all = True
                    for k in range(6):
                        if normals[k][0] * tx + normals[k][1] * ty > rhs[k]:
                            ok_all = False
                            break
                    if ok_all:
                        # Explicitly verify M^T P + t in K for EVERY vertex P
                        # M^T = (1/d0) * [[eps*p, q], [-eps*q, p]]
                        if eps * (p * p + q * q) != eps * d0 * d0:
                            raise ValueError("Invalid rotation matrix")
                        if not allow_reflect and eps != 1:
                            raise ValueError("Forbidden reflection used for K_S")
                        for px, py in pts:
                            qx = Fraction(eps * p, d0) * px + Fraction(q, d0) * py + tx
                            qy = Fraction(-eps * q, d0) * px + Fraction(p, d0) * py + ty
                            for k in range(6):
                                if normals[k][0] * qx + normals[k][1] * qy > hs[k]:
                                    raise ValueError("Explicit vertex check failed")
                        return (eps, p, q, d0, tx, ty)
    return None


def exact_pythagorean_step(a, b):
    """Exact rational unit vector ((b^2-a^2)/(b^2+a^2), 2ab/(b^2+a^2))."""
    d = b * b + a * a
    return (Fraction(b * b - a * a, d), Fraction(2 * a * b, d))


def poly_from_steps(steps):
    """Build exact polygonal path starting at (0,0) from list of (ux, uy, length_frac)."""
    pts = [(Fraction(0), Fraction(0))]
    total_len = Fraction(0)
    for ux, uy, l_f in steps:
        if ux * ux + uy * uy != 1:
            raise ValueError("Step direction not exact unit vector")
        if l_f < 0:
            raise ValueError("Negative step length")
        total_len += l_f
        px, py = pts[-1]
        pts.append((px + l_f * ux, py + l_f * uy))
    if total_len > 1:
        raise ValueError(f"Worm length {total_len} > 1")
    return pts, total_len


def rotate_vec(v, p, q, d):
    return (v[0] * Fraction(p, d) - v[1] * Fraction(q, d), v[0] * Fraction(q, d) + v[1] * Fraction(p, d))


def exact_align_rotation(wx, wy, dx, dy):
    """
    Pure-integer Pythagorean unit vector (p, q, d0) with p^2 + q^2 = d0^2 such that
    M^T = (1/d0)[[p, q], [-q, p]] maps (wx, wy) to align with (dx, dy) to ~1e-12.
    """
    # Scale Fraction dot/cross to integers
    dot_f = wx * dx + wy * dy
    crs_f = wx * dy - wy * dx
    if dot_f == 0 and crs_f == 0:
        return None
    # Common denominator
    lcm_d = dot_f.denominator * crs_f.denominator // gcd(dot_f.denominator, crs_f.denominator)
    a_v = dot_f.numerator * (lcm_d // dot_f.denominator)
    b_v = crs_f.numerator * (lcm_d // crs_f.denominator)
    # Handle negative a_v by rotating target by 180 deg (or using (-a_v, -b_v) and negating (p, q))
    flip = 1
    if a_v < 0:
        a_v = -a_v
        b_v = -b_v
        flip = -1
    # Half-angle tangent t = sin / (1 + cos) ~ b_v / (a_v + hypot)
    s_scale = 10**12
    a_s = a_v * s_scale
    b_s = b_v * s_scale
    r_s = isqrt(a_s * a_s + b_s * b_s)
    # M^T = [[p, q], [-q, p]] / d0 maps (1, 0) -> (p, -q)/d0, so we want -q ~ b_s
    num_a = -b_s
    den_b = a_s + r_s
    if den_b == 0:
        return None
    g = gcd(abs(num_a), den_b)
    num_a //= g
    den_b //= g
    d0 = den_b * den_b + num_a * num_a
    p = flip * (den_b * den_b - num_a * num_a)
    q = flip * (2 * num_a * den_b)
    return (p, q, d0)


def run_adversarial_worms(verts_e, triples_e, verts_s, triples_s):
    rots = build_rational_rotations()

    def extra_aligns_for(pts, verts):
        # Find farthest pair in pts and farthest pair in verts
        max_w2 = Fraction(-1)
        wx, wy = Fraction(1), Fraction(0)
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                dx = pts[j][0] - pts[i][0]
                dy = pts[j][1] - pts[i][1]
                d2 = dx * dx + dy * dy
                if d2 > max_w2:
                    max_w2 = d2
                    wx, wy = dx, dy
        extras = []
        if max_w2 > 0:
            for i in range(len(verts)):
                for j in range(i + 1, len(verts)):
                    dx = verts[j][0] - verts[i][0]
                    dy = verts[j][1] - verts[i][1]
                    if dx * dx + dy * dy >= 1:
                        r1 = exact_align_rotation(wx, wy, dx, dy)
                        if r1 is not None:
                            extras.append(r1)
                        r2 = exact_align_rotation(wx, wy, -dx, -dy)
                        if r2 is not None:
                            extras.append(r2)
        return extras

    worms = []

    # 1. Degenerate length-0 worm (repeated single point)
    worms.append(("degenerate_point", [(Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))], Fraction(0)))

    # 2. Straight unit segment (horizontal, vertical, and 3-4-5 diagonal)
    worms.append(("straight_horiz", *poly_from_steps([(Fraction(1), Fraction(0), Fraction(1))])))
    worms.append(("straight_vert", *poly_from_steps([(Fraction(0), Fraction(1), Fraction(1))])))
    worms.append(("straight_345", *poly_from_steps([(Fraction(3, 5), Fraction(4, 5), Fraction(1))])))

    # 3. Back-and-forth self-overlapping segment with zero-length pauses
    worms.append(("overlap_zero_steps", *poly_from_steps([
        (Fraction(1), Fraction(0), Fraction(2, 5)),
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(-1), Fraction(0), Fraction(1, 5)),
        (Fraction(1), Fraction(0), Fraction(2, 5)),
    ])))

    # 4. Extremal symmetric V-shapes (two segments of length 1/2 at various opening angles)
    for num, den in [(1, 2), (1, 3), (2, 3), (3, 4), (1, 1)]:
        ux, uy = exact_pythagorean_step(num, den)
        worms.append((f"V_shape_{num}_{den}", *poly_from_steps([
            (ux, uy, Fraction(1, 2)),
            (ux, -uy, Fraction(1, 2)),
        ])))

    # 5. Open equilateral-like triangle (3 segments of length 1/3 turning ~120 deg)
    # Use Pythagorean approximation near 60 deg: tan(30) ~ 4/7 -> 2*4*7/(65) = 56/65, 33/65
    u0 = (Fraction(1), Fraction(0))
    # 120 deg turn: (-1/2, sqrt(3)/2) ~ (-33/65, 56/65) (exact unit vector!)
    r120 = (Fraction(-33, 65), Fraction(56, 65))
    steps_tri = []
    cur = u0
    for _ in range(3):
        steps_tri.append((cur[0], cur[1], Fraction(1, 3)))
        cur = (cur[0] * r120[0] - cur[1] * r120[1], cur[0] * r120[1] + cur[1] * r120[0])
    worms.append(("open_triangle_1_3", *poly_from_steps(steps_tri)))

    # 6. Three-sided unit square U-shape (3 * 1/3)
    worms.append(("u_shape_3x1_3", *poly_from_steps([
        (Fraction(0), Fraction(-1), Fraction(1, 3)),
        (Fraction(1), Fraction(0), Fraction(1, 3)),
        (Fraction(0), Fraction(1), Fraction(1, 3)),
    ])))

    # 7. Four-segment near-closed square / broad curve (4 * 1/4)
    worms.append(("square_4x1_4", *poly_from_steps([
        (Fraction(1), Fraction(0), Fraction(1, 4)),
        (Fraction(0), Fraction(1), Fraction(1, 4)),
        (Fraction(-1), Fraction(0), Fraction(1, 4)),
        (Fraction(0), Fraction(-1), Fraction(1, 4)),
    ])))

    # 8. Open C-arc / semicircle (12 Pythagorean steps totaling length 1)
    # Step angle ~ 15 deg: tan(7.5 deg) ~ 1/8 -> (63/65, 16/65) (~14.25 deg)
    r15 = (Fraction(63, 65), Fraction(16, 65))
    steps_arc = []
    cur = (Fraction(1), Fraction(0))
    for _ in range(12):
        steps_arc.append((cur[0], cur[1], Fraction(1, 12)))
        cur = (cur[0] * r15[0] - cur[1] * r15[1], cur[0] * r15[1] + cur[1] * r15[0])
    worms.append(("semicircle_12seg", *poly_from_steps(steps_arc)))

    # 9. Full closed-ish circle (24 Pythagorean steps totaling length 1)
    steps_circ = []
    cur = (Fraction(1), Fraction(0))
    for _ in range(24):
        steps_circ.append((cur[0], cur[1], Fraction(1, 24)))
        cur = (cur[0] * r15[0] - cur[1] * r15[1], cur[0] * r15[1] + cur[1] * r15[0])
    worms.append(("circle_24seg", *poly_from_steps(steps_circ)))

    # 10. Oppositely turning sharp zigzags (chiral / S-curve extremal candidates for M_S!)
    for k in (3, 4, 5, 7, 10):
        u_a = (Fraction(3, 5), Fraction(4, 5))
        u_b = (Fraction(3, 5), Fraction(-4, 5))
        steps_z = [(u_a if i % 2 == 0 else u_b)[0:2] + (Fraction(1, k),) for i in range(k)]
        worms.append((f"zigzag_{k}", *poly_from_steps(steps_z)))

    # 11. Asymmetric chiral caliper / Tomar-inspired arcs (left-turn then right-turn)
    u_step = (Fraction(4, 5), Fraction(3, 5))
    u_turn_r = (Fraction(4, 5), Fraction(-3, 5))
    worms.append(("chiral_s_curve_a", *poly_from_steps([
        (Fraction(1), Fraction(0), Fraction(1, 4)),
        (Fraction(3, 5), Fraction(4, 5), Fraction(1, 4)),
        (Fraction(-3, 5), Fraction(4, 5), Fraction(1, 4)),
        (Fraction(-1), Fraction(0), Fraction(1, 4)),
    ])))
    worms.append(("chiral_s_curve_b", *poly_from_steps([
        (Fraction(1), Fraction(0), Fraction(1, 5)),
        (Fraction(3, 5), Fraction(4, 5), Fraction(1, 5)),
        (Fraction(0), Fraction(1), Fraction(1, 5)),
        (Fraction(4, 5), Fraction(3, 5), Fraction(1, 5)),
        (Fraction(1), Fraction(0), Fraction(1, 5)),
    ])))
    # Mirrored chiral arc (tests both handednesses in SE(2)!)
    worms.append(("chiral_s_curve_b_mirror", *poly_from_steps([
        (Fraction(1), Fraction(0), Fraction(1, 5)),
        (Fraction(3, 5), Fraction(-4, 5), Fraction(1, 5)),
        (Fraction(0), Fraction(-1), Fraction(1, 5)),
        (Fraction(4, 5), Fraction(-3, 5), Fraction(1, 5)),
        (Fraction(1), Fraction(0), Fraction(1, 5)),
    ])))
    # Broad-curve asymmetric 3-arm / 4-arm Moser extremal shape
    worms.append(("moser_broad_l", *poly_from_steps([
        (Fraction(-12, 13), Fraction(5, 13), Fraction(3, 10)),
        (Fraction(1), Fraction(0), Fraction(2, 5)),
        (Fraction(5, 13), Fraction(12, 13), Fraction(3, 10)),
    ])))
    worms.append(("moser_broad_l_mirror", *poly_from_steps([
        (Fraction(-12, 13), Fraction(-5, 13), Fraction(3, 10)),
        (Fraction(1), Fraction(0), Fraction(2, 5)),
        (Fraction(5, 13), Fraction(-12, 13), Fraction(3, 10)),
    ])))
    # Self-intersecting figure-8 (bow tie) of length 1
    worms.append(("figure8_self_intersect", *poly_from_steps([
        (Fraction(3, 5), Fraction(4, 5), Fraction(1, 4)),
        (Fraction(0), Fraction(-1), Fraction(1, 4)),
        (Fraction(-3, 5), Fraction(4, 5), Fraction(1, 4)),
        (Fraction(0), Fraction(-1), Fraction(1, 4)),
    ])))
    # Self-intersecting star / crossing loop of length 1
    worms.append(("crossing_loop", *poly_from_steps([
        (Fraction(4, 5), Fraction(3, 5), Fraction(1, 5)),
        (Fraction(0), Fraction(-1), Fraction(1, 5)),
        (Fraction(-4, 5), Fraction(3, 5), Fraction(1, 5)),
        (Fraction(1), Fraction(0), Fraction(1, 5)),
        (Fraction(-3, 5), Fraction(-4, 5), Fraction(1, 5)),
    ])))
    # Caliper-style 180-deg tight hairpin + tail
    worms.append(("caliper_hairpin", *poly_from_steps([
        (Fraction(1), Fraction(0), Fraction(7, 20)),
        (Fraction(0), Fraction(1), Fraction(1, 20)),
        (Fraction(-1), Fraction(0), Fraction(6, 20)),
        (Fraction(-3, 5), Fraction(4, 5), Fraction(6, 20)),
    ])))
    worms.append(("caliper_hairpin_mirror", *poly_from_steps([
        (Fraction(1), Fraction(0), Fraction(7, 20)),
        (Fraction(0), Fraction(-1), Fraction(1, 20)),
        (Fraction(-1), Fraction(0), Fraction(6, 20)),
        (Fraction(-3, 5), Fraction(-4, 5), Fraction(6, 20)),
    ])))

    # 12. 100 deterministic random length-1 polygonal worms (integers only, zero float!)
    rng = random.Random(20261219)
    for idx in range(100):
        k = rng.randint(2, 20)
        raw_w = [rng.randint(0, 100) for _ in range(k)]  # allows zero-length segments!
        s_w = sum(raw_w)
        if s_w == 0:
            raw_w[0] = 1
            s_w = 1
        steps_r = []
        for w_i in raw_w:
            a = rng.randint(-15, 15)
            b = rng.randint(1, 15)
            ux, uy = exact_pythagorean_step(a, b)
            if rng.randint(0, 1):
                ux, uy = -ux, -uy
            steps_r.append((ux, uy, Fraction(w_i, s_w)))
        worms.append((f"rand_{idx:03d}_k{k}", *poly_from_steps(steps_r)))

    # Fit EVERY worm into K_E (E(2)) and K_S (SE(2) only!)
    e_reflected_used = 0
    e_ok = 0
    s_ok = 0
    failures = []
    for name, pts, total_len in worms:
        ex_e = extra_aligns_for(pts, verts_e)
        fit_e = fit_worm_exact(pts, ROWS_E, triples_e, allow_reflect=True, rots=rots, extra_angles=ex_e)
        if fit_e is None:
            failures.append((name, "K_E"))
        else:
            e_ok += 1
            if fit_e[0] == -1:
                e_reflected_used += 1

        ex_s = extra_aligns_for(pts, verts_s)
        fit_s = fit_worm_exact(pts, ROWS_S, triples_s, allow_reflect=False, rots=rots, extra_angles=ex_s)
        if fit_s is None:
            failures.append((name, "K_S"))
        else:
            s_ok += 1

    if failures:
        raise RuntimeError(f"Adversarial worm fit failures: {failures[:10]}")
    return len(worms), e_ok, s_ok, e_reflected_used


def fmt_ms(ns):
    ms = ns // 1_000_000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def main():
    if len(sys.argv) < 2:
        raise SystemExit("Usage: verify_moser_blind.py <data_dir>")
    data_dir = sys.argv[1]
    e_path = os.path.join(data_dir, "E.xz")
    s_path = os.path.join(data_dir, "S.xz")
    if not os.path.isfile(e_path) or not os.path.isfile(s_path):
        raise SystemExit(f"Missing E.xz or S.xz in {data_dir}")

    t0 = time.monotonic_ns()
    print("=== Clean-Room Blind Verification: Moonshot 33 Step 2 (Moser's Worm) ===")
    print(f"Data dir: {data_dir}")
    print("Arithmetic: pure exact int / Fraction / math.isqrt / lzma (ZERO float)")

    # 1. Polygons, exact areas, positive triples
    verts_e, triples_e, enc_e, diam2_e, pair_e = verify_polygon_and_triples(
        "K_E", ROWS_E, EXPECTED_AREA_E, CUTOFF_E, EXPECTED_TRIPLES_E
    )
    verts_s, triples_s, enc_s, diam2_s, pair_s = verify_polygon_and_triples(
        "K_S", ROWS_S, EXPECTED_AREA_S, CUTOFF_S, EXPECTED_TRIPLES_S
    )
    pct_e_10, pct_s_10 = verify_prior_comparison_areas()
    print(f"K_E exact area enclosure: ({enc_e[0]}, {enc_e[1]}) < 2439/10000 = 0.243900 [PASS]")
    print(f"K_S exact area enclosure: ({enc_s[0]}, {enc_s[1]}) < 24849/100000 = 0.248490 [PASS]")
    print(f"K_E max vertex dist^2 (V_{pair_e[0]}, V_{pair_e[1]}) >= 1: {diam2_e >= 1} [PASS]")
    print(f"K_S max vertex dist^2 (V_{pair_s[0]}, V_{pair_s[1]}) >= 1: {diam2_s >= 1} [PASS]")
    print(f"Prior gap reductions: E > 33% ({pct_e_10 // 10}.{pct_e_10 % 10}%), S > 53% ({pct_s_10 // 10}.{pct_s_10 % 10}%) [PASS]")

    # 2. Verify S.xz (1 process, zero reflections enforced!)
    t_s0 = time.monotonic_ns()
    res_s = verify_tree_parallel(s_path, triples_s, allow_reflect=False, comp_c=8, n_workers=1, collect_worked=True)
    t_s1 = time.monotonic_ns()
    print(
        f"S.xz verified: A={res_s['A']}, reflected={res_s['reflected']}, S={res_s['S']}, "
        f"L={res_s['L']}, distinct_mats={res_s['distinct_mats']}, "
        f"signed_leaves={res_s['signed_leaves']}, time={fmt_ms(t_s1 - t_s0)} [PASS]"
    )
    if res_s["reflected"] != 0:
        raise RuntimeError("S.xz contained reflections!")
    if res_s["worked"] != (999999999, -945645944):
        raise RuntimeError(f"S.xz worked example mismatch: {res_s['worked']}")
    print(f"S.xz worked example floor(10^9 * b_s / B): {res_s['worked']} [PASS]")

    # 3. Verify E.xz (3 parallel forked processes, both signs permitted)
    t_e0 = time.monotonic_ns()
    res_e = verify_tree_parallel(e_path, triples_e, allow_reflect=True, comp_c=10, n_workers=3, collect_worked=False)
    t_e1 = time.monotonic_ns()
    print(
        f"E.xz verified: A={res_e['A']}, reflected={res_e['reflected']}, S={res_e['S']}, "
        f"L={res_e['L']}, distinct_mats={res_e['distinct_mats']}, "
        f"signed_leaves={res_e['signed_leaves']}, time={fmt_ms(t_e1 - t_e0)} [PASS]"
    )

    # 4. Adversarial exact zero-float worm checks
    t_w0 = time.monotonic_ns()
    n_worms, e_ok, s_ok, e_refl = run_adversarial_worms(verts_e, triples_e, verts_s, triples_s)
    t_w1 = time.monotonic_ns()
    print(
        f"Adversarial exact worms: tested={n_worms}, K_E(E(2))={e_ok}/{n_worms} "
        f"(reflected_used={e_refl}), K_S(SE(2))={s_ok}/{n_worms}, time={fmt_ms(t_w1 - t_w0)} [PASS]"
    )

    t1 = time.monotonic_ns()
    rss_self = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_child = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Total time: {fmt_ms(t1 - t0)} | Peak RSS self: {rss_self} KiB | children: {rss_child} KiB")
    print("Verified M_E < 2439/10000 = 0.243900")
    print("Verified M_S < 24849/100000 = 0.248490")


if __name__ == "__main__":
    main()
