#!/usr/bin/env python3
"""
Clean-Room Independent Exact-Arithmetic Verifier for 2D Hard-Core Lattice Gas Critical Fugacity:
    139/50 = 2.780 <= lambda_c(Z^2) <= 4.725 = 189/40.

Written strictly from the mathematical definitions and equations in the companion manuscript
with zero shared code and exact integer/rational standard-library Python 3.10+ only.
"""
from array import array
from bisect import bisect_right
from collections import deque
from fractions import Fraction as F
import gc
import hashlib
import lzma
from math import isqrt
import multiprocessing as mp
from pathlib import Path
import random
import sys


# ============================================================================
# DATA DIRECTORY DISCOVERY (NO HARDCODED WORKSPACE PATHS)
# ============================================================================
def find_data_dir():
    if len(sys.argv) > 1:
        p = Path(sys.argv[1])
        if (p / "lower.xz").is_file() and (p / "upper.xz").is_file():
            return p
    here = Path(__file__).resolve().parent
    for cand in (here, here / "certificate", Path.cwd(), Path.cwd() / "certificate"):
        if (cand / "lower.xz").is_file() and (cand / "upper.xz").is_file():
            return cand
    raise FileNotFoundError("Could not locate lower.xz and upper.xz; pass data directory as argv[1].")


# ============================================================================
# (a) INDEPENDENT EXACT RATIONAL LOGARITHMS & SECTION 5 LOG TABLE CHECK
# ============================================================================
Q_LOG = 10 ** 17
E_LOG = 2000


def exact_log_bounds_fraction(num, den):
    """Independent exact Fraction lower/upper bounds on log(num/den) for num >= den > 0."""
    assert num >= den > 0
    k = 0
    a, b = num, den
    while a >= 2 * b:
        b *= 2
        k += 1
    # Helper for log((1+z)/(1-z)) = 2 * sum_{j>=0} z^{2j+1}/(2j+1) for 0 <= z <= 1/3
    def _unit_bounds(z):
        if z == 0:
            return F(0), F(0)
        z2 = z * z
        pw = z
        s = F(0)
        for j in range(25):
            s += pw / (2 * j + 1)
            pw *= z2
        # Tail <= 2 * z^51 / (51 * (1 - z^2))
        tail = 2 * pw / (51 * (1 - z2))
        return 2 * s, 2 * s + tail

    ln2_lo, ln2_hi = _unit_bounds(F(1, 3))
    z = F(a - b, a + b)
    u_lo, u_hi = _unit_bounds(z)
    return k * ln2_lo + u_lo, k * ln2_hi + u_hi


def _log_unit_int(num, den):
    """Integer lower bound on Q_LOG * log(num/den) for 1 <= num/den <= 2 using Section 5 recurrence."""
    if num == den:
        return 0
    X = (Q_LOG * (num - den)) // (num + den)
    B = (X * X) // Q_LOG
    t = X
    acc = 0
    for j in range(24):
        acc += t // (2 * j + 1)
        t = (t * B) // Q_LOG
    return 2 * acc


LN2_INT = _log_unit_int(2, 1)


def log_lower_int(num, den):
    """Integer lower bound on Q_LOG * log(num/den) for num >= den > 0 with error < E_LOG."""
    assert num >= den > 0
    k = 0
    b = den
    while num >= 2 * b:
        b <<= 1
        k += 1
    return k * LN2_INT + _log_unit_int(num, b)


def verify_part_a():
    print("=== (a) Independent Exact Rational Logarithm Enclosures & Error Bound Check ===")
    # 1. Verify tail bound 2 * (1/3)^49 / (49 * 8/9) * Q_LOG < 1
    tail_scaled = F(2 * Q_LOG, 49 * (3 ** 49)) * F(9, 8)
    assert tail_scaled < 1
    # Verify LN2_INT error < 80
    ln2_lo, ln2_hi = exact_log_bounds_fraction(2, 1)
    assert F(LN2_INT, Q_LOG) <= ln2_lo
    assert ln2_hi * Q_LOG - LN2_INT < 80

    # 2. Cross-check 200 rational ratios spanning both depth-13 and depth-19 grids + worst-case ratio
    test_ratios = [
        (2, 1),
        (139, 135),  # U/l = (139/50)/(27/10)
        (139 * 226799, 50),  # max s_1 ratio at depth 19
        (27 * 73999, 10),    # max s_1 ratio at depth 13
        (226800, 60000),     # M_U at depth 19
        (74000, 20000),      # M_U at depth 13
    ]
    for D_g, K_g, U_n, U_d in ((74000, 54000, 27, 10), (226800, 166800, 139, 50)):
        step = max(1, K_g // 48)
        for i in range(1, K_g + 1, step):
            test_ratios.append((D_g, D_g - i))
            test_ratios.append((U_n * (D_g - i), U_d * i))
    max_err = F(0)
    for num, den in test_ratios:
        lo_f, hi_f = exact_log_bounds_fraction(num, den)
        v_int = log_lower_int(num, den)
        assert F(v_int, Q_LOG) <= lo_f
        err = hi_f * Q_LOG - v_int
        assert err < E_LOG
        if err > max_err:
            max_err = err
    err_int_up = (max_err.numerator + max_err.denominator - 1) // max_err.denominator
    print(f"  [a] Verified {len(test_ratios)} rational logarithms against independent Fraction series:")
    print(f"      max error = {err_int_up} / 10^17 < {E_LOG} / 10^17 = E_LOG PASS!")


# ============================================================================
# SHARED PREFIX-TREE AUTOMATON BUILDER (SECTIONS 3 & 11)
# ============================================================================
def build_forbidden_trie(words, alphabet_size):
    """Build interned prefix tree of forbidden words; 0 = empty, -1 = terminal."""
    raw_children = [[0] * alphabet_size]
    for w in words:
        node = 0
        for idx, ch in enumerate(w):
            is_last = (idx == len(w) - 1)
            nxt = raw_children[node][ch]
            if nxt == -1:
                break
            if is_last:
                raw_children[node][ch] = -1
            else:
                if nxt == 0:
                    nxt = len(raw_children)
                    raw_children.append([0] * alphabet_size)
                    raw_children[node][ch] = nxt
                node = nxt

    # Bottom-up interning so equal child tuples share an index
    intern_map = {}
    node_id = [0] * len(raw_children)

    def _intern(u):
        if u <= 0:
            return u
        row = tuple(_intern(c) for c in raw_children[u])
        if all(c == 0 for c in row):
            return 0
        res = intern_map.get(row)
        if res is None:
            res = len(intern_list)
            intern_map[row] = res
            intern_list.append(row)
        return res

    intern_list = [tuple([0] * alphabet_size)]
    root_row = tuple(_intern(c) for c in raw_children[0])
    root_id = len(intern_list)
    intern_list.append(root_row)
    return intern_list, root_id


# ============================================================================
# (b) LOW-ACTIVITY UNIQUENESS: DEPTH-13 & DEPTH-19 AUTOMATA, ENVELOPES & BOXES
# ============================================================================
def generate_deletion_forbidden_words(depth):
    """Section 3 forbidden words for Weitz deletion tree at given depth."""
    # Coordinates encoded as x + 100*y (valid for |x|, |y| <= 40)
    # Directions: 0 = forward, 1 = left, 2 = right
    # Left turn: 1 -> 100 -> -1 -> -100 -> 1
    LEFT_TURN = {1: 100, 100: -1, -1: -100, -100: 1}
    words = []

    def step_dir(cur_dir, letter):
        if letter == 0:
            return cur_dir
        ld = LEFT_TURN[cur_dir]
        return ld if letter == 1 else -ld

    def l1_norm(pos):
        # Decode x + 100*y where x in [-49, 50]
        y = (pos + 50) // 100
        x = pos - 100 * y
        return abs(x) + abs(y)

    # First move from origin (0) with incoming direction east (+1)
    for first_letter in (0, 1, 2):
        targets = {-1}
        for earlier in range(first_letter):
            targets.add(step_dir(1, earlier))
        d1 = step_dir(1, first_letter)
        p1 = d1
        blocked = {0}
        path = [first_letter]

        def dfs(pos, cur_dir, rem):
            if pos in blocked:
                return
            if pos in targets:
                words.append(tuple(path))
                return
            if rem == 0 or l1_norm(pos) > rem + 1:
                return
            added = []
            if pos not in blocked:
                blocked.add(pos)
                added.append(pos)
            for letter in (0, 1, 2):
                if letter > 0:
                    prev_nb = pos + step_dir(cur_dir, letter - 1)
                    if prev_nb not in blocked:
                        blocked.add(prev_nb)
                        added.append(prev_nb)
                nd = step_dir(cur_dir, letter)
                path.append(letter)
                dfs(pos + nd, nd, rem - 1)
                path.pop()
            for b_pos in added:
                blocked.remove(b_pos)

        dfs(p1, d1, depth - 1)
    return words


def build_deletion_quotient(depth):
    """Build raw deletion automaton and unordered partition refinement."""
    words = generate_deletion_forbidden_words(depth)
    trie, root_id = build_forbidden_trie(words, 3)
    root_children = trie[root_id]
    assert all(c > 0 for c in root_children)

    start = ()
    state_to_id = {start: 0}
    queue = deque([start])
    raw_trans = []

    while queue:
        st = queue.popleft()
        row = []
        for ch in (0, 1, 2):
            nxt_list = []
            rejected = False
            for node in st:
                c = trie[node][ch]
                if c == -1:
                    rejected = True
                    break
                if c != 0:
                    nxt_list.append(c)
            if rejected:
                row.append(-1)
                continue
            nxt_list.append(root_children[ch])
            nxt_st = tuple(nxt_list)
            sid = state_to_id.get(nxt_st)
            if sid is None:
                sid = len(state_to_id)
                state_to_id[nxt_st] = sid
                queue.append(nxt_st)
            row.append(sid)
        raw_trans.append(tuple(row))

    raw_states = len(raw_trans)
    raw_edges = sum(1 for r in raw_trans for c in r if c >= 0)

    # Unordered partition refinement
    labels = [0] * raw_states
    num_types = 1
    while True:
        sig_to_id = {}
        new_labels = [0] * raw_states
        for s_idx, row in enumerate(raw_trans):
            sig = tuple(sorted(labels[c] for c in row if c >= 0))
            lid = sig_to_id.get(sig)
            if lid is None:
                lid = len(sig_to_id)
                sig_to_id[sig] = lid
            new_labels[s_idx] = lid
        if len(sig_to_id) == num_types:
            # Build child multisets C(t) in type order
            child_rows = [None] * num_types
            for sig, lid in sig_to_id.items():
                child_rows[lid] = sig
            break
        labels = new_labels
        num_types = len(sig_to_id)

    refined_edges = sum(len(r) for r in child_rows)
    return raw_states, raw_edges, num_types, refined_edges, child_rows


def decode_envelope_table(path, expected_sha256, n_types, n_lines):
    """Decode Section 13 byte-plane XZ table and restore w_t, A_{tj}."""
    raw = lzma.decompress(path.read_bytes())
    assert hashlib.sha256(raw).hexdigest() == expected_sha256
    N = n_types * (n_lines + 1)
    assert len(raw) == 4 * N
    buf = bytearray(4 * N)
    buf[0::4] = raw[0:N]
    buf[1::4] = raw[N:2 * N]
    buf[2::4] = raw[2 * N:3 * N]
    buf[3::4] = raw[3 * N:4 * N]
    ints = array("i")
    ints.frombytes(buf)
    if sys.byteorder != "little":
        ints.byteswap()
    del raw, buf

    weights = array("i", ints[:n_types])
    A_vals = array("i", [0]) * (n_types * n_lines)
    base = n_types
    for t in range(n_types):
        w = weights[t]
        assert w > 0
        off_in = base + t * n_lines
        off_out = t * n_lines
        a0 = ints[off_in] + 2 * w
        a1 = ints[off_in + 1] + a0
        assert a0 > 0 and 4 * a0 >= w
        assert a1 > 0 and 4 * a1 >= w
        A_vals[off_out] = a0
        A_vals[off_out + 1] = a1
        prev2, prev1 = a0, a1
        for j in range(2, n_lines):
            aj = ints[off_in + j] + 2 * prev1 - prev2
            assert aj > 0 and 4 * aj >= w
            A_vals[off_out + j] = aj
            prev2, prev1 = prev1, aj
    return weights, A_vals


def build_child_hull(A_slice, w, slopes, delta_int):
    """
    Build concave lower hull of lines I_j + c_j * l over l >= 0 for a single child type.
    Slopes r_j are strictly increasing; returns (breaks, hull_a, hull_c, hull_I).
    """
    n_lines = len(slopes)
    # Effective scaled intercept I_j = Q * (1000 * A_j) + max(c_j, 0)*E + max(-c_j, 0)*(Delta + E)
    h_a = []
    h_c = []
    h_I = []
    breaks = []  # x-coordinates where line k overtakes line k-1 as l DECREASES -> wait:
    # As l INCREASES, since c_j is strictly INCREASING, smaller slopes win at LARGER l!
    # Wait: verify! If c_1 < c_2, then I_1 + c_1 l <= I_2 + c_2 l <=> (c_2 - c_1) l >= I_1 - I_2
    # <=> l >= (I_1 - I_2) / (c_2 - c_1).
    # So as l increases from -inf to +inf, the minimizing slope DECREASES!
    # Therefore iterate slopes in DECREASING order so active slopes decrease as l increases!
    for j in range(n_lines - 1, -1, -1):
        a = 1000 * A_slice[j]
        c = slopes[j] * w
        I_j = Q_LOG * a + (c * E_LOG if c >= 0 else (-c) * (delta_int + E_LOG))
        while len(h_c) >= 2:
            # Intersection of (h_I[-2], h_c[-2]) and (h_I[-1], h_c[-1]) vs (h_I[-1], h_c[-1]) and (I_j, c)
            # Note h_c[-2] > h_c[-1] > c.
            # x12 = (h_I[-1] - h_I[-2]) / (h_c[-2] - h_c[-1])
            # x23 = (I_j - h_I[-1]) / (h_c[-1] - c)
            # Pop last if x23 <= x12
            if (I_j - h_I[-1]) * (h_c[-2] - h_c[-1]) <= (h_I[-1] - h_I[-2]) * (h_c[-1] - c):
                h_a.pop()
                h_c.pop()
                h_I.pop()
            else:
                break
        h_a.append(a)
        h_c.append(c)
        h_I.append(I_j)
    # Breakpoint between k and k+1: x_k = floor((h_I[k+1] - h_I[k]) / (h_c[k] - h_c[k+1]))
    for k in range(len(h_c) - 1):
        breaks.append((h_I[k + 1] - h_I[k]) // (h_c[k] - h_c[k + 1]))
    return breaks, h_c, h_I


def verify_envelope_range(args):
    """Worker verifying Section 5 envelope inequalities on a range of parent types."""
    (t_start, t_end, child_rows, weights, A_vals, slopes, zero_idx,
     D_g, K_g, m_arr, l_arr, delta_int) = args
    n_lines = len(slopes)
    DQ = D_g * Q_LOG
    mK_plus_e = m_arr[K_g] + E_LOG
    m1_plus_e = m_arr[1] + E_LOG

    # Local lazy cache of child hulls for children referenced in this chunk
    hull_cache = {}
    max_num = 0
    max_den = 1
    checks = 0

    _bisect = bisect_right
    for t in range(t_start, t_end):
        row = child_rows[t]
        wt = weights[t]
        t_off = t * n_lines
        if not row:
            continue
        # Ensure hulls exist for all distinct children in row
        for u in row:
            if u not in hull_cache:
                u_off = u * n_lines
                hull_cache[u] = (
                    build_child_hull(A_vals[u_off:u_off + n_lines], weights[u], slopes, delta_int),
                    1000 * A_vals[u_off + zero_idx],
                )

        for j in range(n_lines):
            b = slopes[j] * wt
            atj = 1000 * A_vals[t_off + j]
            Db = D_g * b
            abs_b = -b if b < 0 else b
            B_val = (-Db) * mK_plus_e if b < 0 else 0
            tail_err = 32 * D_g * D_g * abs_b * E_LOG
            b_neg = (b < 0)

            row_sum = 0
            for u in row:
                checks += 1
                (breaks, h_c, h_I), a0_u = hull_cache[u]
                L_idx = 0
                H_idx = K_g
                saved_L_c = 0
                saved_L_h = 0
                saved_L_YX = B_val
                saved_H_YX = B_val

                while H_idx > L_idx + 1:
                    i = (L_idx + H_idx) >> 1
                    li = l_arr[i]
                    k_idx = _bisect(breaks, li)
                    c = h_c[k_idx]
                    hi = h_I[k_idx] + c * li
                    Xi = Db * (m_arr[i] + E_LOG) if b_neg else Db * m_arr[i]
                    cand1 = i * hi
                    cand2 = B_val + Xi
                    Yi = cand1 if cand1 >= cand2 else cand2
                    diff_YX = Yi - Xi
                    if (D_g - i) * Yi >= i * DQ * (b + c):
                        L_idx = i
                        saved_L_c = c
                        saved_L_h = hi
                        saved_L_YX = diff_YX
                    else:
                        H_idx = i
                        saved_H_YX = diff_YX

                # Middle interval [L_idx, H_idx]
                if L_idx > 0:
                    val_h = saved_L_h
                    if saved_L_c < 0:
                        val_h += (-saved_L_c) * (l_arr[L_idx] + E_LOG - l_arr[H_idx])
                    mid_pos = H_idx * val_h if val_h > 0 else 0
                    mid_pen = Db * (m_arr[H_idx] + E_LOG) if b_neg else Db * m_arr[L_idx]
                    mid_bound = mid_pos - mid_pen
                else:
                    mid_bound = Q_LOG * a0_u + ((-Db) * m1_plus_e if b_neg else 0)

                best_bound = saved_L_YX if saved_L_YX >= saved_H_YX else saved_H_YX
                if mid_bound > best_bound:
                    best_bound = mid_bound
                row_sum += best_bound + tail_err

            # Check row_sum <= (9999/10000) * DQ * atj
            den = DQ * atj
            assert row_sum * 10000 <= 9999 * den, f"Envelope failed at t={t}, j={j}"
            if row_sum * max_den > max_num * den:
                max_num, max_den = row_sum, den

    return max_num, max_den, checks


def verify_depth_certificate(data_dir, depth, filename, sha256, slopes, D_g, K_g, U_n, U_d, l_n, l_d,
                             exp_raw_s, exp_raw_e, exp_types, exp_ref_e, exp_checks, exp_ratio_1e9, n_workers=1):
    raw_s, raw_e, n_types, ref_e, child_rows = build_deletion_quotient(depth)
    assert (raw_s, raw_e, n_types, ref_e) == (exp_raw_s, exp_raw_e, exp_types, exp_ref_e), (
        f"Depth-{depth} automaton mismatch: {(raw_s, raw_e, n_types, ref_e)}"
    )
    n_lines = len(slopes)
    zero_idx = slopes.index(0)
    weights, A_vals = decode_envelope_table(data_dir / filename, sha256, n_types, n_lines)

    # Precompute integer log arrays m_i and l_i
    m_arr = array("q", [0]) * (K_g + 1)
    l_arr = array("q", [0]) * (K_g + 1)
    for i in range(1, K_g + 1):
        m_arr[i] = log_lower_int(D_g, D_g - i)
        l_arr[i] = log_lower_int(U_n * (D_g - i), U_d * i)
    delta_int = 0 if (U_n * l_d == l_n * U_d) else log_lower_int(U_n * l_d, U_d * l_n)

    if n_workers <= 1:
        max_num, max_den, checks = verify_envelope_range((
            0, n_types, child_rows, weights, A_vals, slopes, zero_idx,
            D_g, K_g, m_arr, l_arr, delta_int
        ))
    else:
        chunks = []
        step = (n_types + n_workers - 1) // n_workers
        for w_i in range(n_workers):
            ts = w_i * step
            te = min(n_types, ts + step)
            if ts < te:
                chunks.append((
                    ts, te, child_rows, weights, A_vals, slopes, zero_idx,
                    D_g, K_g, m_arr, l_arr, delta_int
                ))
        ctx = mp.get_context("fork")
        with ctx.Pool(processes=len(chunks)) as pool:
            results = pool.map(verify_envelope_range, chunks)
        max_num, max_den, checks = 0, 1, 0
        for mn, md, ch in results:
            checks += ch
            if mn * max_den > max_num * md:
                max_num, max_den = mn, md

    assert checks == exp_checks, f"Check count mismatch: {checks} vs {exp_checks}"
    ratio_1e9 = (max_num * (10 ** 9) + max_den - 1) // max_den
    assert ratio_1e9 < 999900000
    print(f"  [b-d{depth}] Automaton ({raw_s} -> {n_types} types, {ref_e} edges) & {checks} child maximizations VERIFIED!")
    print(f"          Max ratio (ceil 10^9): {ratio_1e9} (paper: {exp_ratio_1e9}) < 999900000 PASS!")


def verify_small_boxes():
    """Independent exact check of Section 12 small-box obstruction B_4 and B_5 at lambda = 11/4."""
    def box_B_n(n):
        h = (n - 1) // 2
        center = (h, h)
        # Inner sites V = {0..n-1}^2; outer boundary sites = 4n neighbors around V
        inner_list = [(x, y) for x in range(n) for y in range(n)]
        inner_idx = {v: i for i, v in enumerate(inner_list)}
        center_bit = 1 << inner_idx[center]
        adj_mask = [0] * (n * n)
        for i, (x, y) in enumerate(inner_list):
            m = 0
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                nb = (x + dx, y + dy)
                if nb in inner_idx:
                    m |= (1 << inner_idx[nb])
            adj_mask[i] = m

        # Memoized Z_4(bitmask) where bitmask is remaining vertices of V
        z_cache = {0: 1}

        def Z4(mask):
            res = z_cache.get(mask)
            if res is not None:
                return res
            # Pick highest-degree vertex in mask (or lowest bit) for fast branching
            lsb = mask & -mask
            v = lsb.bit_length() - 1
            nbs = adj_mask[v] & mask
            deg = nbs.bit_count()
            res = 4 * Z4(mask ^ lsb) + 11 * (1 << (2 * deg)) * Z4(mask ^ lsb ^ nbs)
            z_cache[mask] = res
            return res

        # Outer boundary sites and their unique inner neighbor
        boundary = []
        for i in range(n):
            boundary.append(((i, -1), (i, 0)))
            boundary.append(((i, n), (i, n - 1)))
            boundary.append(((-1, i), (0, i)))
            boundary.append(((n, i), (n - 1, i)))
        b_adj = {}
        b_set = {b for b, _ in boundary}
        for b, _ in boundary:
            bx, by = b
            b_adj[b] = {nb for nb in ((bx + 1, by), (bx - 1, by), (bx, by + 1), (bx, by - 1)) if nb in b_set}

        full_mask = (1 << (n * n)) - 1
        total_B = F(0)
        for z_pos, z_in in boundary:
            z_in_bit = 1 << inner_idx[z_in]
            others = [(b, inn) for b, inn in boundary if b != z_pos and b not in b_adj[z_pos]]
            # Enumerate independent subsets of others
            best_diff = F(0)
            stack = [(0, set(), full_mask)]
            while stack:
                idx, chosen, cur_mask = stack.pop()
                if idx == len(others):
                    # Compare z vacant (cur_mask) vs z occupied (cur_mask & ~z_in_bit)
                    m0 = cur_mask
                    m1 = cur_mask & ~z_in_bit
                    # Marginal = 1 - 4 * Z4(T - x) / Z4(T) -> diff = 4 * |Z4(m0-x)/Z4(m0) - Z4(m1-x)/Z4(m1)|
                    p0 = F(4 * Z4(m0 ^ center_bit), Z4(m0))
                    p1 = F(4 * Z4(m1 ^ center_bit), Z4(m1))
                    diff = abs(p0 - p1)
                    if diff > best_diff:
                        best_diff = diff
                    continue
                # Branch 1: omit others[idx]
                stack.append((idx + 1, chosen, cur_mask))
                # Branch 2: include others[idx] if compatible
                b_site, b_inn = others[idx]
                if not (b_adj[b_site] & chosen):
                    stack.append((idx + 1, chosen | {b_site}, cur_mask & ~(1 << inner_idx[b_inn])))
            total_B += best_diff
        return total_B

    B4 = box_B_n(4)
    B5 = box_B_n(5)
    fB4 = (B4.numerator * 1000) // B4.denominator
    fB5 = (B5.numerator * 1000) // B5.denominator
    assert fB4 == 2632 and fB5 == 2352
    print(f"  [b-box] Small-box obstruction at lambda=11/4: floor(1000 B_4)={fB4} (2632), floor(1000 B_5)={fB5} (2352) PASS!")


def verify_negative_slope_concavity_checks():
    """Verify exact Section 5 concavity -G_z''(s) >= 0 and contraction fraction >= 1/19."""
    # Contraction bound 3*log(1 + 139/50) < 9/2 via e^{3/2} > 1 + 3/2 + 9/8 + 9/16 = 67/16 > 189/50 = 3.78
    assert F(1) + F(3, 2) + F(9, 8) + F(9, 16) > F(189, 50)
    # Test -G_z''(s) = u(z + bx - bp) >= 0 on 1000 random signed (b, z, p) cases using exact Fraction log
    rng = random.Random(20261219)
    U_f = F(139, 50)
    MU_lo, MU_hi = exact_log_bounds_fraction(189, 50)
    for _ in range(1000):
        b = F(rng.randint(-870, 1000), 100)
        beta = max(F(0), -b * MU_hi)
        z = beta + F(rng.randint(0, 500), 100)
        # Random p in (0, U/(1+U)] = (0, 139/189]
        p = F(rng.randint(1, 1390), 1890)
        u = (1 - p) / p
        # x = -log(1 - p) = log(1 / (1 - p))
        x_lo, x_hi = exact_log_bounds_fraction(p.denominator, p.denominator - p.numerator)
        assert x_lo >= p
        # Lower bound on -G_z''(s) = u*(z + b*x - b*p)
        if b >= 0:
            neg_g2_lo = u * (z + b * (x_lo - p))
        else:
            neg_g2_lo = u * (z + b * x_hi - b * p)
        assert neg_g2_lo >= 0
    print("  [b-conc] 1000 exact Fraction signed-slope concavity checks (-G_z'' >= 0) & 3*M_U < 9/2 PASS!")


def verify_part_b(data_dir):
    print("\n=== (b) Low-Activity Uniqueness (0 <= lambda <= 139/50 = 2.780) ===")
    verify_negative_slope_concavity_checks()
    verify_small_boxes()

    B13 = (0, 115, 220, 300, 370, 450, 540, 650, 790, 1000)
    B19 = (-870, -370, -140) + B13

    verify_depth_certificate(
        data_dir, 13, "lower.xz",
        "d5601ad6e720472d0424d5febe7e565845686cfad6d5c3aff319ab42118c579c",
        B13, 74000, 54000, 27, 10, 27, 10,
        5099, 10900, 3908, 9262, 92620, 998549278, n_workers=1
    )
    gc.collect()
    verify_depth_certificate(
        data_dir, 19, "upper.xz",
        "ac674589c1e5ac78cce3405074605477f80c81535a74b70cf99f40a852018fd8",
        B19, 226800, 166800, 139, 50, 27, 10,
        539606, 1148414, 344592, 830464, 10796032, 999807279, n_workers=4
    )
    gc.collect()


# ============================================================================
# (c) HIGH-ACTIVITY COEXISTENCE (lambda >= 189/40 = 4.725):
#     LATTICE CUT STRESS TESTS + 40-EDGE AUTOMATON + COLLATZ-WIELANDT + TAIL
# ============================================================================
def verify_finite_lattice_cuts():
    """
    Directly construct ~300 diverse finite cuts W in Z^2 (including cuts touching dD_n),
    extract their exact dual cycle, turn word, forced tips Y, corners, unblocked pair graph,
    and verify (8), (10), (11), max_deg <= 2, and Section 10 boundary enlargements!
    """
    q0 = F(189, 229)
    r0 = 1 - q0 * (1 - q0) ** 2
    a_val = F(229, 40)
    g_val = q0 * q0 * (r0 ** 3) / a_val

    DIRS = ((1, 0), (0, 1), (-1, 0), (0, -1))

    def is_connected(pts):
        if not pts:
            return True
        start = next(iter(pts))
        seen = {start}
        q = deque([start])
        while q:
            x, y = q.popleft()
            for dx, dy in DIRS:
                nb = (x + dx, y + dy)
                if nb in pts and nb not in seen:
                    seen.add(nb)
                    q.append(nb)
        return len(seen) == len(pts)

    def fill_holes(W):
        """Return Z^2 \\ X where X is the infinite component of Z^2 \\ W."""
        xs = [x for x, _ in W]
        ys = [y for _, y in W]
        x0, x1 = min(xs) - 2, max(xs) + 2
        y0, y1 = min(ys) - 2, max(ys) + 2
        start = (x0, y0)
        ext = {start}
        q = deque([start])
        while q:
            x, y = q.popleft()
            for dx, dy in DIRS:
                nx, ny = x + dx, y + dy
                if x0 <= nx <= x1 and y0 <= ny <= y1 and (nx, ny) not in W and (nx, ny) not in ext:
                    ext.add((nx, ny))
                    q.append((nx, ny))
        return {(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1) if (x, y) not in ext}

    def analyze_cut(W, n_bound=None):
        """Check all geometric properties of a valid finite cut W with even inner endpoints."""
        assert is_connected(W)
        # Check complement connected and all inner endpoints even
        W_filled = fill_holes(W)
        assert W_filled == W
        cut_edges = []
        outer_in_count = {}
        for x, y in W:
            for dx, dy in DIRS:
                nb = (x + dx, y + dy)
                if nb not in W:
                    assert (x + y) % 2 == 0, f"Odd inner endpoint {(x, y)}"
                    cut_edges.append(((x, y), nb))
                    outer_in_count[nb] = outer_in_count.get(nb, 0) + 1
        L = len(cut_edges)
        evens = sum(1 for x, y in W if (x + y) % 2 == 0)
        odds = len(W) - evens
        assert L == 4 * (evens - odds)

        # Build directed dual cycle with W on the left!
        # Dual vertex = (u, v) representing square center (u + 1/2, v + 1/2) with corners (u,v),(u+1,v),(u,v+1),(u+1,v+1).
        # If cut edge goes from inner (x,y) to outer (x+dx, y+dy), direct dual edge so W is on left:
        # inner (x,y), outer (x+1,y) -> dual goes north from (x, y-1) to (x, y) (W on left = west!)
        # inner (x,y), outer (x-1,y) -> dual goes south from (x-1, y) to (x-1, y-1)
        # inner (x,y), outer (x,y+1) -> dual goes west  from (x, y) to (x-1, y)
        # inner (x,y), outer (x,y-1) -> dual goes east  from (x-1, y-1) to (x, y-1)
        dual_next = {}
        for (x, y), (ox, oy) in cut_edges:
            dx, dy = ox - x, oy - y
            if (dx, dy) == (1, 0):
                u, v = (x, y - 1), (x, y)
            elif (dx, dy) == (-1, 0):
                u, v = (x - 1, y), (x - 1, y - 1)
            elif (dx, dy) == (0, 1):
                u, v = (x, y), (x - 1, y)
            else:
                u, v = (x - 1, y - 1), (x, y - 1)
            assert u not in dual_next
            dual_next[u] = v

        # Trace single simple dual cycle
        start_d = next(iter(dual_next))
        cycle = [start_d]
        cur = dual_next[start_d]
        while cur != start_d:
            cycle.append(cur)
            cur = dual_next[cur]
        assert len(cycle) == L

        # Extract turn word: 0 = left turn (cross product > 0), 1 = right turn (cross product < 0)
        turns = []
        for idx in range(L):
            p0 = cycle[(idx - 1) % L]
            p1 = cycle[idx]
            p2 = cycle[(idx + 1) % L]
            vx1, vy1 = p1[0] - p0[0], p1[1] - p0[1]
            vx2, vy2 = p2[0] - p1[0], p2[1] - p1[1]
            cross = vx1 * vy2 - vy1 * vx2
            assert cross in (1, -1)
            turns.append(0 if cross == 1 else 1)

        # Check no 000 or 111 cyclically
        s_dbl = "".join(str(b) for b in turns) * 2
        for idx in range(L):
            sub3 = s_dbl[idx:idx + 3]
            assert sub3 != "000" and sub3 != "111"

        def count_cyc(pat):
            plen = len(pat)
            return sum(1 for i in range(L) if s_dbl[i:i + plen] == pat)

        N11 = count_cyc("11")
        N11011 = count_cyc("11011")
        N001100 = count_cyc("001100")
        J = F(N11 - N11011) - F(N001100, 2)

        # Geometric tips Y, corners, unblocked corners K, and pair graph
        tips = [v for v, cnt in outer_in_count.items() if cnt == 3]
        assert len(tips) == N11
        Y = set()
        for vx, vy in tips:
            ext_nbs = [(vx + dx, vy + dy) for dx, dy in DIRS if (vx + dx, vy + dy) not in W]
            assert len(ext_nbs) == 1
            Y.add(ext_nbs[0])
        F_cnt = len(Y)
        assert F_cnt >= J, f"(10) failed: F={F_cnt} < J={J}"

        # Corners: outer odd sites with 2 perpendicular inner neighbors
        corners = []
        for (vx, vy), cnt in outer_in_count.items():
            if cnt == 2:
                in_nbs = [(vx + dx, vy + dy) for dx, dy in DIRS if (vx + dx, vy + dy) in W]
                # Perpendicular iff sum of offsets != (0, 0)
                if in_nbs[0][0] + in_nbs[1][0] != 2 * vx or in_nbs[0][1] + in_nbs[1][1] != 2 * vy:
                    ext_nbs = [(vx + dx, vy + dy) for dx, dy in DIRS if (vx + dx, vy + dy) not in W]
                    corners.append(((vx, vy), tuple(sorted(ext_nbs))))
        assert len(corners) == count_cyc("010")

        unblocked = [(v, pr) for v, pr in corners if pr[0] not in Y and pr[1] not in Y]
        K_cnt = len(unblocked)

        # Verify pair graph max degree <= 2!
        pair_edges = set(pr for _, pr in unblocked)
        assert 2 * len(pair_edges) >= K_cnt
        deg = {}
        for u_e, v_e in pair_edges:
            deg[u_e] = deg.get(u_e, 0) + 1
            deg[v_e] = deg.get(v_e, 0) + 1
        assert all(d <= 2 for d in deg.values()), f"Pair graph degree > 2: {max(deg.values())}"

        # Verify 7-letter inequality (11): q0^F * r0^(K/2) <= q0^J * r0^(P/2) (square both sides!)
        C_cand = 0
        for idx in range(L):
            w7 = s_dbl[idx:idx + 7]
            if w7[2:5] == "010" and w7[0:2] != "11" and w7[5:7] != "11":
                C_cand += 1
        P_cnt = C_cand - count_cyc("0011010") - count_cyc("0101100")
        # Compare (q0^(2F) * r0^K) <= (q0^(2J) * r0^P) -> exact rational (2J is integer!)
        two_J = 2 * N11 - 2 * N11011 - N001100
        lhs_11 = (q0 ** (2 * F_cnt)) * (r0 ** K_cnt)
        rhs_11 = (q0 ** two_J) * (r0 ** P_cnt)
        assert lhs_11 <= rhs_11, f"(11) failed: F={F_cnt}, K={K_cnt}, 2J={two_J}, P={P_cnt}"

        return L, F_cnt, K_cnt, corners, unblocked

    # Generate 280 diverse cuts W inside D_n (n = 10, 12, 14) with m = 2
    rng = random.Random(20261226)
    cuts_tested = 0
    boundary_tests = 0

    for trial in range(280):
        n_rad = rng.choice((10, 12, 14))
        # Start with available odd set inside D_{n_rad - 1} containing all odd sites of D_2
        odd_set = {(x, y) for x in range(-2, 3) for y in range(-2, 3) if abs(x) + abs(y) <= 1 and (x + y) % 2 != 0}
        # Randomly grow connected component of available odd sites up to D_{n_rad - 1}
        target_odds = rng.randint(6, 55)
        for _ in range(target_odds):
            # Pick an odd site at distance 2 from odd_set (so its even neighbors overlap) within D_{n_rad - 1}
            cand_list = []
            for ox, oy in odd_set:
                for dx, dy in ((2, 0), (-2, 0), (0, 2), (0, -2), (1, 1), (1, -1), (-1, 1), (-1, -1)):
                    nx, ny = ox + dx, oy + dy
                    if abs(nx) + abs(ny) <= n_rad - 1 and (nx, ny) not in odd_set:
                        cand_list.append((nx, ny))
            if not cand_list:
                break
            odd_set.add(rng.choice(cand_list))
        # Build R = odd_set U their even neighbors, then W = fill_holes(R)
        R = set(odd_set)
        for ox, oy in odd_set:
            for dx, dy in DIRS:
                R.add((ox + dx, oy + dy))
        W = fill_holes(R)
        L, F_cnt, K_cnt, corners, unblocked = analyze_cut(W, n_bound=n_rad)
        cuts_tested += 1

        # If W has corners touching level n_rad + 1, test Section 10 boundary enlargement!
        lvl_contacts = [v for v, _ in corners if abs(v[0]) + abs(v[1]) == n_rad + 1]
        H_cnt = len(lvl_contacts)
        if H_cnt > 0:
            # Select S per Section 10: discard |x|<=2 or |y|<=2, take 1st, 4th, 7th per quadrant
            S_sel = []
            for sx in (1, -1):
                for sy in (1, -1):
                    q_pts = [v for v in lvl_contacts
                             if v[0] * sx > 0 and v[1] * sy > 0 and abs(v[0]) > 2 and abs(v[1]) > 2]
                    q_pts.sort(key=lambda p: abs(p[0]))
                    S_sel.extend(q_pts[0::3])
            assert len(S_sel) * 3 >= H_cnt - 16
            # Verify pairwise distance >= 6 in S_sel
            for i1 in range(len(S_sel)):
                for i2 in range(i1 + 1, len(S_sel)):
                    assert abs(S_sel[i1][0] - S_sel[i2][0]) + abs(S_sel[i1][1] - S_sel[i2][1]) >= 6

            # Test all subsets if |S| <= 4 (and verify exact sum inequality!), else 12 distinct sampled subsets
            all_enum = (len(S_sel) <= 4)
            if all_enum:
                subsets = list(range(1 << len(S_sel)))
            else:
                pool_masks = [m for m in range(1, (1 << len(S_sel)) - 1)]
                subsets = [0, (1 << len(S_sel)) - 1] + rng.sample(pool_masks, 10)
            seen_outputs = set()
            # Track sum of V(W')^4? Even simpler: check V(W') >= V(W) * g^j via rational ratio!
            # V(W') / V(W) = a^{-(L'-L)/4} * q0^{F'-F} * r0^{(K'-K)/2} -> square is exact rational!
            for mask in subsets:
                W_p = set(W)
                j_add = 0
                for bit_i, (vx, vy) in enumerate(S_sel):
                    if (mask >> bit_i) & 1:
                        j_add += 1
                        W_p.add((vx, vy))
                        sx_v = 1 if vx > 0 else -1
                        sy_v = 1 if vy > 0 else -1
                        W_p.add((vx + sx_v, vy))
                        W_p.add((vx, vy + sy_v))
                # Verify injectivity W = W' cap D_n
                assert {p for p in W_p if abs(p[0]) + abs(p[1]) <= n_rad} == W
                key = frozenset(W_p)
                assert key not in seen_outputs
                seen_outputs.add(key)
                Lp, Fp, Kp, _, _ = analyze_cut(W_p)
                assert Lp == L + 4 * j_add
                assert Fp <= F_cnt + 2 * j_add
                assert Kp <= K_cnt + 5 * j_add
                # Check V(W')^2 >= (V(W) * g^j)^2 directly
                rat_sq = (a_val ** (-2 * j_add)) * (q0 ** (2 * (Fp - F_cnt))) * (r0 ** (Kp - K_cnt))
                assert rat_sq >= (g_val ** (2 * j_add))
            boundary_tests += 1

    assert boundary_tests >= 20
    print(f"  [c-geom] Tested {cuts_tested} finite cuts in Z^2 ({boundary_tests} touching dD_n with Section 10 enlargements):")
    print("           (8), simple dual cycle, (10), max_deg<=2 pair graph, (11), & boundary injectivity ALL PASSED!")


def verify_high_activity_automaton():
    """Rebuild 40-edge dual-return automaton, B_*, 64-step Collatz-Wielandt vector v, and tail (14)."""
    # 1. Exact rational scalar checks (Sections 9, 10, 11)
    q0 = F(189, 229)
    r0 = 1 - q0 * (1 - q0) ** 2
    a_val = F(229, 40)
    g_val = q0 * q0 * (r0 ** 3) / a_val

    # Section 9 ray monotonicity check at lambda = 4 (and 189/40)
    assert -F(1, 4) + F(1, 12) + F(1, 16) < 0
    assert -F(1, 4) + F(40, 3 * 189) + F(40 * 40, 189 * 189) < 0
    assert 0 < q0 < r0 < 1

    # Section 10 boundary enlargement scalar checks
    assert ((1 + g_val) ** 2) * (r0 ** 3) > 1
    assert (r0 ** 8) > F(1, 2)

    # Section 11 padding factor: (q0^3 * r0^2)^{-7/2} < 100 <=> 1 < 10000 * q0^21 * r0^14
    assert 10000 * (q0 ** 21) * (r0 ** 14) > 1

    # 2. Generate 40-edge dual-return forbidden binary words
    # First step east (+1) from 0 to 1; left turn: 1 -> 100 -> -1 -> -100 -> 1
    LEFT_TURN = {1: 100, 100: -1, -1: -100, -100: 1}

    def l1_norm(pos):
        y = (pos + 50) // 100
        x = pos - 100 * y
        return abs(x) + abs(y)

    ret_words = []
    visited = {0, 1}
    path = []

    def dfs_ret(pos, cur_dir, rem, last1, last2):
        if rem == 0:
            return
        for bit in (0, 1):
            if last1 == bit and last2 == bit:
                continue
            ld = LEFT_TURN[cur_dir]
            nd = ld if bit == 0 else -ld
            npos = pos + nd
            nrem = rem - 1
            if npos == 0:
                path.append(bit)
                ret_words.append(tuple(path))
                path.pop()
            elif npos not in visited and l1_norm(npos) <= nrem:
                visited.add(npos)
                path.append(bit)
                dfs_ret(npos, nd, nrem, bit, last1)
                path.pop()
                visited.remove(npos)

    dfs_ret(1, 1, 39, -1, -2)

    trie, root_id = build_forbidden_trie(ret_words, 2)
    root_ch = trie[root_id]
    assert root_ch[0] > 0 and root_ch[1] > 0

    # 3. Precompute integer edge weights for every 8-bit word w
    D_star = 694154666
    R_star = 1 << 30
    w_edge_table = [0] * 256
    for w in range(256):
        if (w & 7) in (0, 7):
            continue
        e_w = 2 * ((w & 3) == 3) - 2 * ((w & 31) == 27) - ((w & 63) == 12)
        c_w = 1 if (((w >> 2) & 7) == 2 and ((w >> 5) & 3) != 3 and (w & 3) != 3) else 0
        f_w = c_w - ((w & 127) == 26) - ((w & 127) == 44)
        exact_sq = (D_star * D_star) * (q0 ** e_w) * (r0 ** f_w)
        fl = exact_sq.numerator // exact_sq.denominator
        wt = 1 + isqrt(fl)
        assert wt * wt >= exact_sq, f"Edge weight rounding failed for w={w}"
        w_edge_table[w] = wt

    # 4. Enumerate reachable states (suffix_7bit, active_tuple) in BFS discovery order
    # Pack state keys as compact bytes (uint32 array) to keep peak RAM well under 1 GiB.
    # Dummy state 0 is padded sink (value 0); real states are indexed 1..N_states!
    start_key = array("I", (0,)).tobytes()
    st_map = {start_key: 1}
    queue = deque([start_key])
    # Store transitions in compact arrays indexed by state id (1..N); index 0 = dummy sink
    next0 = array("i", [0])
    next1 = array("i", [0])
    wt0 = array("i", [0])
    wt1 = array("i", [0])
    n_trans = 0
    r0_ch, r1_ch = root_ch[0], root_ch[1]

    while queue:
        key_b = queue.popleft()
        cur_arr = array("I")
        cur_arr.frombytes(key_b)
        suf = cur_arr[0]
        t_pair0 = 0
        t_pair1 = 0
        w_pair0 = 0
        w_pair1 = 0
        for bit in (0, 1):
            w8 = (suf << 1) | bit
            if (w8 & 7) in (0, 7):
                continue
            nxt_list = [w8 & 127]
            rejected = False
            for idx_n in range(1, len(cur_arr)):
                c = trie[cur_arr[idx_n]][bit]
                if c == -1:
                    rejected = True
                    break
                if c != 0:
                    nxt_list.append(c)
            if rejected:
                continue
            nxt_list.append(r0_ch if bit == 0 else r1_ch)
            nkey = array("I", nxt_list).tobytes()
            sid = st_map.get(nkey)
            if sid is None:
                sid = len(st_map) + 1
                st_map[nkey] = sid
                queue.append(nkey)
            if bit == 0:
                t_pair0 = sid
                w_pair0 = w_edge_table[w8]
            else:
                t_pair1 = sid
                w_pair1 = w_edge_table[w8]
            n_trans += 1
        next0.append(t_pair0)
        next1.append(t_pair1)
        wt0.append(w_pair0)
        wt1.append(w_pair1)

    n_states = len(st_map)
    del st_map, queue, trie, ret_words
    gc.collect()
    assert n_states == 1963719 and n_trans == 2993307, f"Contour automaton mismatch: {n_states}, {n_trans}"
    print(f"  [c-auto] 40-edge dual-return automaton rebuilt: {n_states} states, {n_trans} transitions EXACT MATCH!")

    # 5. 64-step Collatz-Wielandt positive vector iteration: v <- 1 + floor(B_* v / R_*)
    # Slice off index-0 placeholder once before iterating (v[0] stays 0 for dummy sink)
    w0_s, n0_s, w1_s, n1_s = wt0[1:], next0[1:], wt1[1:], next1[1:]
    del wt0, next0, wt1, next1
    gc.collect()
    v = [10 ** 14] * (n_states + 1)
    v[0] = 0
    for _ in range(64):
        v = [0] + [1 + ((w0 * v[n0] + w1 * v[n1]) >> 30)
                   for w0, n0, w1, n1 in zip(w0_s, n0_s, w1_s, n1_s)]

    # Direct verification of min v, max v, and max ceil((B_* v)_i / v_i)
    min_v = v[1]
    max_v = v[1]
    max_ratio = 0
    for idx_0, (w0, n0, w1, n1) in enumerate(zip(w0_s, n0_s, w1_s, n1_s)):
        vi = v[idx_0 + 1]
        if vi < min_v:
            min_v = vi
        if vi > max_v:
            max_v = vi
        bv = w0 * v[n0] + w1 * v[n1]
        rat = (bv + vi - 1) // vi
        if rat > max_ratio:
            max_ratio = rat

    assert min_v == 1
    assert max_v == 175758568859730
    assert max_ratio == 1073712447
    assert max_ratio < R_star
    assert max_v <= 2 * (10 ** 14)

    # 6. Fourth-power margin, decay test, and tail sum (14) < 1/3
    margin4 = 229 * (D_star ** 4) - 40 * (R_star ** 4)
    assert margin4 == 122475057937619800758198842017104
    k_dec = 2000000
    # rho^4 < a * (1 - 1/k)^4 <=> 40 * R_*^4 * k^4 < 229 * D_*^4 * (k - 1)^4
    assert 40 * (R_star ** 4) * (k_dec ** 4) < 229 * (D_star ** 4) * ((k_dec - 1) ** 4)
    # Tail bound (14): C * (N + 1)^2 * 2 * k^3 * 2^{-300} < 1/3
    m_rad = 75000000
    N_len = 8 * m_rad
    assert N_len == 300 * k_dec
    C_const = 2 * 100 * 16 * 2 * (10 ** 14)
    assert 3 * C_const * ((N_len + 1) ** 2) * 2 * (k_dec ** 3) < (1 << 300)

    print(f"  [c-vec]  Collatz-Wielandt 64-step vector verified:")
    print(f"           min_v={min_v} (1), max_v={max_v} (175758568859730), max_ceil_Bv/v={max_ratio} (1073712447) < {R_star} PASS!")
    print(f"  [c-tail] 229 D_*^4 - 40 R_*^4 = {margin4}, decay k={k_dec}, tail (14) < 1/3 PASS!")


def verify_part_c():
    print("\n=== (c) High-Activity Coexistence (lambda >= 189/40 = 4.725) ===")
    verify_finite_lattice_cuts()
    verify_high_activity_automaton()


if __name__ == "__main__":
    data_dir = find_data_dir()
    print("Clean-Room Exact Verification of 2D Hard-Core Lattice Gas: 2.780 <= lambda_c(Z^2) <= 4.725")
    verify_part_a()
    verify_part_b(data_dir)
    verify_part_c()
    print("\nALL CLEAN-ROOM BLIND REFEREE CHECKS FOR 2D HARD-CORE LATTICE GAS (2.780 / 4.725) PASSED!")
