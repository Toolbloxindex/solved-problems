#!/usr/bin/env python3
"""Standalone clean-room verifier for:
'Quantitative Log-Rank Upper Bound for General Column-Quadratic Boolean Matrices'

Runs under `python3 -I` with Python standard library only (zero external packages,
zero external paths, zero floating-point operations in all algebraic and integer
certificates; high-precision integer bit-length scaling is used only for logging
and floating-point cross-checks alongside exact integer inequalities).
"""

from __future__ import annotations

import math
import random
import time
from fractions import Fraction
from math import comb, factorial


ASSERTIONS = 0


def check(cond: bool, msg: str = "") -> None:
    global ASSERTIONS
    if not cond:
        raise AssertionError(f"Verification failed: {msg}")
    ASSERTIONS += 1


# =============================================================================
# 1. Exact Linear Algebra over Q and F_2 (Zero Floating Point)
# =============================================================================

def rank_Q(matrix: list[list[int | Fraction]]) -> int:
    """Exact rank over Q via rational Gaussian elimination."""
    if not matrix or not matrix[0]:
        return 0
    rows, cols = len(matrix), len(matrix[0])
    M = [[Fraction(x) for x in row] for row in matrix]
    r = 0
    for c in range(cols):
        pivot = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if pivot is None:
            continue
        M[r], M[pivot] = M[pivot], M[r]
        pv = M[r][c]
        for j in range(c, cols):
            M[r][j] /= pv
        for i in range(rows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                for j in range(c, cols):
                    M[i][j] -= fac * M[r][j]
        r += 1
    return r


def row_basis_Q(matrix: list[list[int | Fraction]]) -> list[int]:
    """Exact row-basis indices over Q via rational elimination on the transpose."""
    if not matrix or not matrix[0]:
        return []
    rows, cols = len(matrix), len(matrix[0])
    T = [[Fraction(matrix[i][j]) for i in range(rows)] for j in range(cols)]
    basis: list[int] = []
    r = 0
    for c in range(rows):
        pivot = next((i for i in range(r, cols) if T[i][c] != 0), None)
        if pivot is None:
            continue
        T[r], T[pivot] = T[pivot], T[r]
        pv = T[r][c]
        for j in range(c, rows):
            T[r][j] /= pv
        for i in range(cols):
            if i != r and T[i][c] != 0:
                fac = T[i][c]
                for j in range(c, rows):
                    T[i][j] -= fac * T[r][j]
        basis.append(c)
        r += 1
    return basis


def rank_F2(mat: list[list[int]]) -> int:
    """Exact rank over F_2 using packed integer bitmasks."""
    m = len(mat)
    if m == 0 or not mat[0]:
        return 0
    n = len(mat[0])
    rows = []
    for i in range(m):
        mask = 0
        for j in range(n):
            if mat[i][j] & 1:
                mask |= (1 << j)
        rows.append(mask)
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if (rows[i] >> c) & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(m):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= rows[r]
        r += 1
    return r


def dot_F2(u: int, v: int) -> int:
    return (u & v).bit_count() & 1


def wht_exact_Q(g_vec: list[int | Fraction], a: int) -> list[Fraction]:
    """Exact Walsh-Hadamard transform over Q."""
    n = 1 << a
    check(len(g_vec) == n, "WHT length mismatch")
    res = [Fraction(x) for x in g_vec]
    h = 1
    while h < n:
        for i in range(0, n, h << 1):
            for j in range(i, i + h):
                u, v = res[j], res[j + h]
                res[j] = u + v
                res[j + h] = u - v
        h <<= 1
    inv_n = Fraction(1, n)
    return [x * inv_n for x in res]


# =============================================================================
# 2. Quadratic Functions, Dickson Normal Form, and Exact Fourier Duality
# =============================================================================

def eval_quad_table(a: int, c0: int, lin_mask: int, pairs: list[tuple[int, int]]) -> list[int]:
    n = 1 << a
    out = [0] * n
    for x in range(n):
        val = c0 ^ dot_F2(lin_mask, x)
        for i, j in pairs:
            if ((x >> i) & 1) and ((x >> j) & 1):
                val ^= 1
        out[x] = val
    return out


def alternating_matrix_from_table(table: list[int], a: int) -> list[list[int]]:
    c0 = table[0]
    M = [[0] * a for _ in range(a)]
    for i in range(a):
        ei = 1 << i
        for j in range(i + 1, a):
            ej = 1 << j
            b = table[ei ^ ej] ^ table[ei] ^ table[ej] ^ c0
            M[i][j] = b
            M[j][i] = b
    lin_mask = 0
    for i in range(a):
        if table[1 << i] ^ c0:
            lin_mask |= (1 << i)
    pairs = [(i, j) for i in range(a) for j in range(i + 1, a) if M[i][j]]
    check(eval_quad_table(a, c0, lin_mask, pairs) == table, "Function is not F_2-degree <= 2")
    return M


def mat_vec_F2(M: list[list[int]], v_mask: int, a: int) -> int:
    out = 0
    for i in range(a):
        s = 0
        row = M[i]
        for j in range(a):
            if row[j] and ((v_mask >> j) & 1):
                s ^= 1
        if s:
            out |= (1 << i)
    return out


def bilinear_F2(M: list[list[int]], u_mask: int, v_mask: int, a: int) -> int:
    return dot_F2(u_mask, mat_vec_F2(M, v_mask, a))


def dickson_canonical_form(table: list[int], a: int) -> tuple[int, list[int], int, int]:
    """Constructive hyperbolic decomposition verifying Lemma 1 on all 2^a inputs."""
    M = alternating_matrix_from_table(table, a)
    rk = rank_F2(M)
    check(rk % 2 == 0, "Alternating rank over F_2 must be even")
    k = rk // 2
    W_basis = [1 << i for i in range(a)]
    e_list: list[int] = []
    f_list: list[int] = []
    while True:
        pair = None
        for i1 in range(len(W_basis)):
            for i2 in range(i1 + 1, len(W_basis)):
                if bilinear_F2(M, W_basis[i1], W_basis[i2], a) == 1:
                    pair = (W_basis[i1], W_basis[i2])
                    break
            if pair is not None:
                break
        if pair is None:
            break
        e_vec, f_vec = pair
        e_list.append(e_vec)
        f_list.append(f_vec)
        new_W = []
        for w in W_basis:
            wp = w
            if bilinear_F2(M, w, f_vec, a):
                wp ^= e_vec
            if bilinear_F2(M, w, e_vec, a):
                wp ^= f_vec
            if wp != 0:
                new_W.append(wp)
        reduced: list[int] = []
        for v in new_W:
            cur = v
            for b in reduced:
                hb = b.bit_length() - 1
                if (cur >> hb) & 1:
                    cur ^= b
            if cur != 0:
                reduced.append(cur)
                reduced.sort(reverse=True)
        W_basis = reduced
    check(len(e_list) == k, "Hyperbolic plane count mismatch")
    u_list: list[int] = []
    for i in range(k):
        u_list.append(mat_vec_F2(M, f_list[i], a))
        u_list.append(mat_vec_F2(M, e_list[i], a))
    c0 = table[0]
    w0 = 0
    for j in range(a):
        ej = 1 << j
        q_std_ej = 0
        for i in range(k):
            q_std_ej ^= (dot_F2(u_list[2 * i], ej) & dot_F2(u_list[2 * i + 1], ej))
        if (table[ej] ^ q_std_ej ^ c0) == 1:
            w0 |= ej
    for x in range(1 << a):
        val = c0 ^ dot_F2(w0, x)
        for i in range(k):
            val ^= (dot_F2(u_list[2 * i], x) & dot_F2(u_list[2 * i + 1], x))
        check(val == table[x], "Dickson normal form evaluation mismatch")
    return k, u_list, w0, c0


def verify_fourier_duality(table: list[int], a: int) -> tuple[int, list[int], int, int, list[Fraction]]:
    """Exact verification of Lemma 2 over Q."""
    k, u_list, w0, c0 = dickson_canonical_form(table, a)
    g = [1 - 2 * b for b in table]
    hat_g = wht_exact_Q(g, a)
    expected = [Fraction(0)] * (1 << a)
    amp = Fraction(1, 1 << k)
    for lam in range(1 << (2 * k)):
        alpha = w0
        phase = c0
        for idx in range(2 * k):
            if (lam >> idx) & 1:
                alpha ^= u_list[idx]
        for i in range(k):
            if ((lam >> (2 * i)) & 1) and ((lam >> (2 * i + 1)) & 1):
                phase ^= 1
        check(expected[alpha] == 0, "Non-bijective Fourier support parameterization")
        expected[alpha] = amp if phase == 0 else -amp
    check(hat_g == expected, "Walsh-Hadamard transform disagrees with Lemma 2")
    check(sum(1 for v in hat_g if v != 0) == (1 << (2 * k)), "Fourier support size mismatch")
    check(abs(hat_g[0]) in (Fraction(0), amp), "Bias dichotomy violated")
    return k, u_list, w0, c0, hat_g


def canonical_affine_basis_F2(points: set[int] | list[int]) -> tuple[tuple[int, ...], set[int]]:
    """Canonical affine basis depending only on the affine subspace B itself."""
    pts = sorted(set(points))
    s0 = pts[0]
    basis_pts = [s0]
    echelon: list[tuple[int, int]] = []
    for p in pts[1:]:
        rem = p ^ s0
        for pb, bv in echelon:
            if (rem >> pb) & 1:
                rem ^= bv
        if rem != 0:
            pb = rem.bit_length() - 1
            echelon.append((pb, rem))
            echelon.sort(reverse=True)
            basis_pts.append(p)
    d = len(basis_pts) - 1
    diffs = [p ^ s0 for p in basis_pts[1:]]
    hull: set[int] = set()
    for mu in range(1 << d):
        val = s0
        for t in range(d):
            if (mu >> t) & 1:
                val ^= diffs[t]
        hull.add(val)
    # Recompute basis canonically from sorted(hull) so iota_B depends ONLY on B
    hpts = sorted(hull)
    c0 = hpts[0]
    c_basis = [c0]
    c_ech: list[tuple[int, int]] = []
    for p in hpts[1:]:
        rem = p ^ c0
        for pb, bv in c_ech:
            if (rem >> pb) & 1:
                rem ^= bv
        if rem != 0:
            pb = rem.bit_length() - 1
            c_ech.append((pb, rem))
            c_ech.sort(reverse=True)
            c_basis.append(p)
    check(len(c_basis) - 1 == d, "Canonical affine basis dimension mismatch")
    return tuple(c_basis), hull


def Phi_exact(r_p: int) -> int:
    k0 = (r_p.bit_length() - 1) // 2
    eps2_inv = 1 << (2 * k0 + 2)
    m_max = (r_p * (eps2_inv - 1)) // (eps2_inv - r_p)
    d_max = min(2 * k0, r_p - 1)
    pc = sum(comb(r_p, d + 1) * (1 << (d * (d + 1) // 2 + 1)) for d in range(d_max + 1))
    return m_max * pc


def ceil_log2_int(n: int) -> int:
    check(n >= 1, "ceil_log2_int requires positive integer")
    return (n - 1).bit_length()


def exact_log2_bigint(n: int) -> float:
    """High-precision log2 of an arbitrarily large positive integer."""
    bl = n.bit_length()
    if bl <= 500:
        return math.log2(n)
    shift = bl - 100
    return shift + math.log2(n >> shift)


# =============================================================================
# 3. End-to-End Matrix Pipeline Verifier (Lemmas 1-5, Theorem 1, One-Way Protocol)
# =============================================================================

def verify_matrix_instance(
    name: str,
    M_cols: list[list[int]],
    a: int,
    full_dickson_on_cols: bool = True,
    verbose: bool = True,
) -> dict[str, int | bool]:
    n_rows = 1 << a
    unique_cols: list[list[int]] = []
    col_to_uid: dict[tuple[int, ...], int] = {}
    orig_to_uid: list[int] = []
    for col in M_cols:
        t = tuple(col)
        if t not in col_to_uid:
            col_to_uid[t] = len(unique_cols)
            unique_cols.append(col)
        orig_to_uid.append(col_to_uid[t])
    N_col = len(unique_cols)

    M_mat = [[unique_cols[j][i] for j in range(N_col)] for i in range(n_rows)]
    A_mat = [[1 - 2 * unique_cols[j][i] for j in range(N_col)] for i in range(n_rows)]
    r = rank_Q(M_mat)
    r_p = rank_Q(A_mat)
    check(max(1, r - 1) <= r_p <= r + 1, f"{name}: rank shift violation")

    if full_dickson_on_cols:
        for col in unique_cols:
            verify_fourier_duality(col, a)

    k0 = (r_p.bit_length() - 1) // 2
    check((1 << (2 * k0)) <= r_p < (1 << (2 * k0 + 2)), f"{name}: k0 range violation")
    B_mats = [alternating_matrix_from_table(col, a) for col in unique_cols]

    # Greedy quadratic-rank clustering (Lemma 4)
    uncovered = list(range(N_col))
    centers: list[int] = []
    clusters: list[list[int]] = []
    while uncovered:
        center = uncovered[0]
        centers.append(center)
        cluster: list[int] = []
        still: list[int] = []
        for idx in uncovered:
            diff_B = [[B_mats[idx][i][j] ^ B_mats[center][i][j] for j in range(a)] for i in range(a)]
            rk_diff = rank_F2(diff_B)
            check(rk_diff % 2 == 0, f"{name}: odd alternating rank")
            if rk_diff <= 2 * k0:
                cluster.append(idx)
            else:
                still.append(idx)
        clusters.append(cluster)
        uncovered = still

    m = len(centers)
    eps2_inv = 1 << (2 * k0 + 2)
    m_max = (r_p * (eps2_inv - 1)) // (eps2_inv - r_p)
    check(1 <= m <= m_max <= r_p * r_p, f"{name}: cluster count bound failed")

    # Exact PSD Gram matrix Frobenius inequality (Lemma 3)
    Gamma = [[Fraction(0)] * m for _ in range(m)]
    frob_sq = Fraction(0)
    for u in range(m):
        cu = unique_cols[centers[u]]
        for v in range(m):
            cv = unique_cols[centers[v]]
            s = sum(1 if cu[x] == cv[x] else -1 for x in range(n_rows))
            val = Fraction(s, n_rows)
            Gamma[u][v] = val
            frob_sq += val * val
            if u == v:
                check(val == 1, f"{name}: Gram diagonal != 1")
            else:
                check(val * val <= Fraction(1, eps2_inv), f"{name}: Gram off-diagonal > eps")
    check(rank_Q(Gamma) <= r_p, f"{name}: Gram rank > r'")
    check(
        Fraction(m * m, r_p) <= frob_sq <= Fraction(m) + Fraction(m * (m - 1), eps2_inv),
        f"{name}: Gram Cauchy-Schwarz inequality failed",
    )

    # Shifted Fourier row-basis projection and Projective-Parseval injectivity (Lemma 5)
    per_cluster_bound = sum(
        comb(r_p, d + 1) * (1 << (d * (d + 1) // 2 + 1))
        for d in range(min(2 * k0, r_p - 1) + 1)
    )
    seen_proper_subspace = False
    seen_full_subspace = False
    same_B_diff_k = 0
    for j, cluster in enumerate(clusters):
        center_col = unique_cols[centers[j]]
        hat_cols: list[list[Fraction]] = []
        shifted_k: list[int] = []
        for idx in cluster:
            st = [unique_cols[idx][x] ^ center_col[x] for x in range(n_rows)]
            k_y, _, _, _, hg = verify_fourier_duality(st, a)
            hat_cols.append(hg)
            shifted_k.append(k_y)
        hat_mat = [[hat_cols[c][row] for c in range(len(cluster))] for row in range(n_rows)]
        S_j = row_basis_Q(hat_mat)
        r_j = len(S_j)
        check(1 <= r_j <= r_p, f"{name}: row basis size out of bounds")
        S_j_set = set(S_j)
        signatures: set[tuple[frozenset[int], tuple[int, ...]]] = set()
        B_to_ks: dict[frozenset[int], set[int]] = {}
        for local_i, hg in enumerate(hat_cols):
            A_y = {alpha for alpha, val in enumerate(hg) if val != 0}
            inter = S_j_set & A_y
            check(len(inter) >= 1, f"{name}: empty support intersection with row basis")
            basis_pts, B_y = canonical_affine_basis_F2(inter)
            d_y = len(basis_pts) - 1
            k_y = shifted_k[local_i]
            check(0 <= d_y <= min(2 * k_y, r_j - 1), f"{name}: affine hull dimension bound failed")
            if d_y < 2 * k_y:
                seen_proper_subspace = True
            if k_y > 0 and d_y == 2 * k_y:
                seen_full_subspace = True
            check((S_j_set & B_y) == inter, f"{name}: S_j cap B_y != I_y")
            s0 = basis_pts[0]
            diffs = [p ^ s0 for p in basis_pts[1:]]
            h_table: list[int] = []
            for mu in range(1 << d_y):
                alpha = s0
                for t in range(d_y):
                    if (mu >> t) & 1:
                        alpha ^= diffs[t]
                check(hg[alpha] != 0, f"{name}: zero entry inside affine hull B_y")
                h_table.append(0 if hg[alpha] > 0 else 1)
            alternating_matrix_from_table(h_table, d_y)
            B_key = frozenset(B_y)
            B_to_ks.setdefault(B_key, set()).add(k_y)
            sig = (B_key, tuple(h_table))
            check(sig not in signatures, f"{name}: Lemma 5 injectivity collision")
            signatures.add(sig)
        for kset in B_to_ks.values():
            if len(kset) > 1:
                same_B_diff_k += 1
        check(len(cluster) <= per_cluster_bound, f"{name}: cluster size exceeds Lemma 5 bound")

    Phi = m_max * per_cluster_bound
    check(Phi == Phi_exact(r_p), f"{name}: Phi mismatch")
    check(N_col <= Phi, f"{name}: N_col > Phi(r')")

    # Theorem 1 numeric bounds
    L = math.log2(r_p)
    Lp = math.log2(r + 1)
    check(math.log2(N_col) < 1.5 * L * L + 37 / 8, f"{name}: universal bound failed")
    bit_len = ceil_log2_int(N_col)
    max_bits = ceil_log2_int(Phi)
    check(bit_len <= max_bits, f"{name}: one-way bit bound failed")
    check(bit_len <= 1.5 * L * L + 6, f"{name}: universal one-way bound failed")
    check(bit_len <= 1.5 * Lp * Lp + 6, f"{name}: universal one-way L_+ bound failed")
    if r_p >= 2:
        check(math.log2(N_col) < 1.5 * L * L - L * math.log2(L) + 4.1 * L + 2, f"{name}: subleading L bound")
    if r >= 1:
        check(math.log2(N_col) < 1.5 * Lp * Lp - Lp * math.log2(Lp) + 4.1 * Lp + 2, f"{name}: subleading L_+ bound")

    # Exhaustive verification of the constructive one-way Bob-to-Alice protocol
    for y_orig, col in enumerate(M_cols):
        msg = orig_to_uid[y_orig]
        check(msg.bit_length() <= bit_len, f"{name}: message too long")
        for x in range(n_rows):
            check(unique_cols[msg][x] == col[x], f"{name}: protocol output mismatch")

    if verbose:
        print(
            f"[PASS] {name:36s} | a={a} r={r:2d} r'={r_p:2d} k0={k0} | "
            f"m={m:2d}<={m_max:3d} | N_col={N_col:4d}<=Phi | "
            f"proper={str(seen_proper_subspace):5s} full={str(seen_full_subspace):5s} "
            f"sameB_diffK={same_B_diff_k}"
        )
    return {
        "r": r,
        "r_p": r_p,
        "k0": k0,
        "m": m,
        "m_max": m_max,
        "N_col": N_col,
        "Phi": Phi,
        "proper": seen_proper_subspace,
        "full": seen_full_subspace,
        "same_B_diff_k": same_B_diff_k,
    }


def all_quad_columns(a: int) -> list[list[int]]:
    cols = []
    pair_list = [(i, j) for i in range(a) for j in range(i + 1, a)]
    num_pairs = len(pair_list)
    for q_mask in range(1 << num_pairs):
        pairs = [pair_list[idx] for idx in range(num_pairs) if (q_mask >> idx) & 1]
        for lin_mask in range(1 << a):
            for c0 in (0, 1):
                cols.append(eval_quad_table(a, c0, lin_mask, pairs))
    return cols


def bent_lift_cols(base_cols: list[list[int]], a_base: int, K: int) -> list[list[int]]:
    a_tot = a_base + 2 * K
    bent_pairs = [(a_base + 2 * i, a_base + 2 * i + 1) for i in range(K)]
    bent_tbl = eval_quad_table(a_tot, 0, 0, bent_pairs)
    return [
        [col[xf & ((1 << a_base) - 1)] ^ bent_tbl[xf] for xf in range(1 << a_tot)]
        for col in base_cols
    ]


def main() -> None:
    t0 = time.perf_counter()

    # =========================================================================
    # MODULE 1: Core Matrix Families & Constructive End-to-End Proofs
    # =========================================================================
    print("=== MODULE 1: Core Matrix Families (Reed-Muller, Bent-Lifted, Multi-Cluster, Edge Cases) ===")
    for a in (1, 2, 3):
        cols = all_quad_columns(a)
        W2 = [x for x in range(1 << a) if x.bit_count() <= 2]
        check(len(W2) == a * (a - 1) // 2 + a + 1, "W_{<=2} size mismatch")
        check(len({tuple(col[x] for x in W2) for col in cols}) == (1 << len(W2)), "W_{<=2} not shattered")
        res = verify_matrix_instance(f"Reed-Muller M^(2)_{a}", cols, a)
        check(res["r"] == (1 << a) and res["r_p"] == (1 << a), "Reed-Muller ranks mismatch")

    for a_b, K in [(1, 1), (2, 1), (2, 2), (3, 1)]:
        lifted = bent_lift_cols(all_quad_columns(a_b), a_b, K)
        a_tot = a_b + 2 * K
        x_test = ((1 << (2 * K)) - 1) << a_b
        sens = sum(1 for bit in range(a_tot) if lifted[0][x_test ^ (1 << bit)] != lifted[0][x_test])
        check(sens >= 2 * K, "Bent-lift sensitivity bound")
        path_vals = [lifted[0][((1 << t) - 1) << a_b] for t in range(2 * K + 1)]
        alts = sum(1 for t in range(2 * K) if path_vals[t] != path_vals[t + 1])
        check(alts == K, "Bent-lift alternation bound")
        res = verify_matrix_instance(f"Bent-Lifted M~_{a_b},{K} (s>={2*K})", lifted, a_tot)
        check(res["r_p"] == (1 << a_b) and res["r"] == (1 << a_b) + 1, "Bent-lift ranks mismatch")

    a6 = 6
    c1 = eval_quad_table(a6, 0, 0, [])
    c2 = eval_quad_table(a6, 0, 0, [(0, 1), (2, 3)])
    c3 = eval_quad_table(a6, 0, 0, [(0, 1), (4, 5)])
    c4 = eval_quad_table(a6, 0, 0, [(2, 3), (4, 5)])
    res4 = verify_matrix_instance("Multi-Cluster 4-Center (a=6)", [c1, c2, c3, c4], a6)
    check(res4["m"] == 4, "4-center cluster count")

    c1_quads = [
        eval_quad_table(a6, c0, lm, [(0, 1)] if qm else [])
        for qm in (0, 1) for lm in range(4) for c0 in (0, 1)
    ]
    c1_extra = [eval_quad_table(a6, 0, 0, [(4, 5)])]
    res_pf = verify_matrix_instance("Multi-Cluster Proper+Full (a=6)", c1_quads + c1_extra + [c2, c3, c4], a6)
    check(bool(res_pf["proper"]) and bool(res_pf["full"]), "Expected both proper and full affine hulls")

    verify_matrix_instance("Edge r=0 (All-Zero, dup cols)", [[0] * 8, [0] * 8], 3)
    verify_matrix_instance("Edge a=0 (1x3 matrix)", [[0], [1], [0]], 0)
    verify_matrix_instance("Edge r'=1 (Constant 0/1)", [[1] * 16, [0] * 16, [1] * 16], 4)

    # =========================================================================
    # MODULE 2: Exhaustive Lemma 1 & Lemma 2 on All 2,048 Quadratics on F_2^4
    # =========================================================================
    print("\n=== MODULE 2: Exhaustive Lemma 1 & Lemma 2 Audit on All 2,048 Quadratics on F_2^4 ===")
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    count_by_rank: dict[int, int] = {}
    for qm in range(1 << 6):
        ps = [pairs4[idx] for idx in range(6) if (qm >> idx) & 1]
        M = [[0] * 4 for _ in range(4)]
        for i, j in ps:
            M[i][j] = M[j][i] = 1
        rk = rank_F2(M)
        check(rk % 2 == 0, "F_2^4 alternating rank even")
        k = rk // 2
        for lm in range(16):
            for c0 in (0, 1):
                tbl = eval_quad_table(4, c0, lm, ps)
                g = [1 - 2 * b for b in tbl]
                hg = wht_exact_Q(g, 4)
                supp = [idx for idx, val in enumerate(hg) if val != 0]
                check(len(supp) == (1 << (2 * k)), "F_2^4 support size")
                amp = Fraction(1, 1 << k)
                for idx in supp:
                    check(abs(hg[idx]) == amp, "F_2^4 flat spectrum")
                s0 = supp[0]
                shifted = {s ^ s0 for s in supp}
                for u in shifted:
                    for v in shifted:
                        check((u ^ v) in shifted, "F_2^4 affine support closure")
                check(abs(hg[0]) in (Fraction(0), amp), "F_2^4 bias dichotomy")
                count_by_rank[rk] = count_by_rank.get(rk, 0) + 1
    check(sum(count_by_rank.values()) == 2048, "Total quadratics on F_2^4 == 2048")
    check(count_by_rank == {0: 32, 2: 1120, 4: 896}, f"Unexpected rank distribution: {count_by_rank}")
    print(f"[PASS] All 2,048 quadratics on F_2^4 verified. Distribution by F_2-rank: {count_by_rank}")

    # =========================================================================
    # MODULE 3: Adversarial Matrices (Rank Shifts, Kerdock K(4), sameB_diffK, Random)
    # =========================================================================
    print("\n=== MODULE 3: Adversarial Rank Shifts, Kerdock K(4), sameB_diffK, and Random Matrices ===")
    verify_matrix_instance(
        "r'=r-1 minimal (a=1, x1 & 1+x1)",
        [eval_quad_table(1, 0, 1, []), eval_quad_table(1, 1, 1, [])],
        1,
    )
    bents4 = [
        eval_quad_table(4, 0, 0, [(0, 1), (2, 3)]),
        eval_quad_table(4, 1, 0, [(0, 1), (2, 3)]),
        eval_quad_table(4, 0, 0, [(0, 2), (1, 3)]),
        eval_quad_table(4, 1, 0, [(0, 2), (1, 3)]),
        eval_quad_table(4, 0, 0, [(0, 3), (1, 2)]),
        eval_quad_table(4, 1, 0, [(0, 3), (1, 2)]),
    ]
    res_b4 = verify_matrix_instance("r'=r-1 3 bent complement pairs (a=4)", bents4, 4)
    check(int(res_b4["r_p"]) == int(res_b4["r"]) - 1, "Expected r' = r - 1")

    cols_rp_plus = (
        [eval_quad_table(4, 0, 0, [])]
        + [eval_quad_table(4, 0, 1 << i, []) for i in range(4)]
        + [eval_quad_table(4, 0, 0, [(0, 1)]), eval_quad_table(4, 0, 0, [(2, 3)])]
    )
    res_rp = verify_matrix_instance("r'=r+1 zero-row + zero-col (a=4)", cols_rp_plus, 4)
    check(int(res_rp["r_p"]) == int(res_rp["r"]) + 1, "Expected r' = r + 1")

    # Construct a maximal Kerdock set K(4) of 8 pairwise rank-4 alternating forms on F_2^4
    all_alt4 = []
    for qm in range(64):
        ps = [pairs4[idx] for idx in range(6) if (qm >> idx) & 1]
        Bm = [[0] * 4 for _ in range(4)]
        for i, j in ps:
            Bm[i][j] = Bm[j][i] = 1
        all_alt4.append((qm, ps, Bm))

    def find_kerdock(curr: list[int]) -> list[int] | None:
        if len(curr) == 8:
            return curr
        last = curr[-1]
        for nxt in range(last + 1, 64):
            ok = True
            for prev in curr:
                diff = [[all_alt4[nxt][2][i][j] ^ all_alt4[prev][2][i][j] for j in range(4)] for i in range(4)]
                if rank_F2(diff) != 4:
                    ok = False
                    break
            if ok:
                res = find_kerdock(curr + [nxt])
                if res is not None:
                    return res
        return None

    k4 = find_kerdock([0])
    check(k4 is not None and len(k4) == 8, "Kerdock K(4) search failed")
    assert k4 is not None
    k4_cols = [eval_quad_table(4, 0, 0, all_alt4[idx][1]) for idx in k4]
    res_k4 = verify_matrix_instance("Kerdock K(4) 8 pairwise-rank4 (a=4)", k4_cols, 4)
    check(res_k4["m"] == 8, "Kerdock K(4) should yield 8 distinct centers")

    k4_full = [eval_quad_table(4, c0, lm, all_alt4[idx][1]) for idx in k4 for lm in range(16) for c0 in (0, 1)]
    res_k4f = verify_matrix_instance("Full Kerdock code (256 cols, a=4)", k4_full, 4, full_dickson_on_cols=False)
    check(res_k4f["N_col"] == 256, "Full Kerdock code has 256 codewords")

    # Adversarial sameB_diffK matrix (a=6, r'=17, k0=2):
    # y1 (k=1, |A_1|=4) and y2 (k=2, |A_2|=16) share IDENTICAL B = {0, 1, 2, 3}
    sameB_cols = [
        eval_quad_table(6, 0, 0, []),                   # y0: k=0
        eval_quad_table(6, 0, 0, [(0, 1)]),             # y1: k=1, full B={0,1,2,3}
        eval_quad_table(6, 0, 1, [(0, 1), (2, 3)]),     # y2: k=2, proper B={0,1,2,3}
    ] + [eval_quad_table(6, 0, alpha, []) for alpha in range(16, 30)]
    res_sb = verify_matrix_instance("Adversarial sameB_diffK (a=6, r'=17)", sameB_cols, 6)
    check(res_sb["r_p"] == 17 and res_sb["k0"] == 2 and res_sb["m"] == 1, "sameB_diffK parameters")
    check(int(res_sb["same_B_diff_k"]) >= 1, "Expected shared B_y with distinct k_y")
    check(bool(res_sb["proper"]) and bool(res_sb["full"]), "sameB_diffK exercises both proper and full B_y")
    # Directly verify the shared affine hull B = {0,1,2,3} and distinct phases h1 != h2 for y1, y2
    sb_hcols = [wht_exact_Q([1 - 2 * b for b in col], 6) for col in sameB_cols]
    sb_hmat = [[sb_hcols[c][row] for c in range(len(sameB_cols))] for row in range(64)]
    sb_Sj = set(row_basis_Q(sb_hmat))
    A1 = {idx for idx, v in enumerate(sb_hcols[1]) if v != 0}
    A2 = {idx for idx, v in enumerate(sb_hcols[2]) if v != 0}
    _, B1 = canonical_affine_basis_F2(sb_Sj & A1)
    _, B2 = canonical_affine_basis_F2(sb_Sj & A2)
    check(len(A1) == 4 and len(A2) == 16, "sameB_diffK support sizes |A1|=4, |A2|=16")
    check(B1 == B2 == {0, 1, 2, 3}, "sameB_diffK shared affine hull B={0,1,2,3}")
    h1 = tuple(0 if sb_hcols[1][pt] > 0 else 1 for pt in (0, 1, 2, 3))
    h2 = tuple(0 if sb_hcols[2][pt] > 0 else 1 for pt in (0, 1, 2, 3))
    check(h1 != h2, "Projective-Parseval must force h1 != h2 on shared B")

    # 30 seeded random column-quadratic matrices across a in {4, 5, 6}
    rng = random.Random(20261211)
    for trial in range(30):
        a_r = rng.choice([4, 5, 6])
        n_cols_r = rng.randint(2, 22)
        all_pairs = [(i, j) for i in range(a_r) for j in range(i + 1, a_r)]
        r_cols = []
        for _ in range(n_cols_r):
            c0 = rng.randint(0, 1)
            lm = rng.randrange(1 << a_r)
            k_pick = rng.randint(0, min(len(all_pairs), 5))
            ps = rng.sample(all_pairs, k_pick)
            r_cols.append(eval_quad_table(a_r, c0, lm, ps))
        verify_matrix_instance(f"Random trial #{trial+1:02d}", r_cols, a_r, full_dickson_on_cols=False, verbose=False)
    print("[PASS] All 30 seeded random adversarial matrices (a in {4,5,6}) verified.")

    # =========================================================================
    # MODULE 4: Pure-Integer Analytic Certificates (Lemmas 3 & 6, Theorem 1)
    # =========================================================================
    print("\n=== MODULE 4: Pure-Integer Exact Certificates (Zero Floating Point) ===")
    claimed_phi = {
        1: 2,
        2: 12,
        3: 54,
        4: 480,
        8: 15360,
        16: 192950016,
        64: 221892395973186560,
    }
    for rp, expected_val in claimed_phi.items():
        check(Phi_exact(rp) == expected_val, f"Phi({rp}) mismatch")

    # Lemma 3 exact factorization identity
    for rp in range(1, 501):
        k0 = (rp.bit_length() - 1) // 2
        p = 1 << (2 * k0 + 2)
        check(rp * (p - rp) - (p - 1) == (rp - 1) * (p - rp - 1) >= 0, f"Lemma 3 identity at r'={rp}")

    # Lemma 6 Step B super-geometric domination ratios
    for rp in range(4, 16):
        T = [comb(rp, d + 1) * (1 << (d * (d + 1) // 2 + 1)) for d in range(3)]
        check(2 * sum(T) <= 3 * T[2], f"Step B k0=1 at r'={rp}")
    for rp in range(16, 300):
        k0 = (rp.bit_length() - 1) // 2
        T = [comb(rp, d + 1) * (1 << (d * (d + 1) // 2 + 1)) for d in range(2 * k0 + 1)]
        for d in range(2 * k0):
            check(T[d + 1] >= 15 * T[d], f"Step B ratio at r'={rp}, d={d}")
        check(14 * sum(T) < 15 * T[2 * k0], f"Step B sum at r'={rp}")

    # Lemma 6 Step A and Steps C-E integer certificates
    check((12 ** 5) < (1 << 18), "log2(12) < 18/5")
    check(3 ** 2 > 2 ** 3 and 3 ** 5 < 2 ** 8, "1.5 < log2(3) < 1.6")
    check((21 ** 8) > (1 << 35), "log2(512/21) < 37/8")
    check((21 ** 23) > (1 << 101), "log2(512/21) < 106/23")
    for k0 in range(2, 100):
        check((2 * k0 + 2) * (2 * k0 + 3) > 32, f"E_1 decay at k0={k0}")
    check(64 * 21 < 3 * 512, "E_1(1) < E_1(2)")
    check(Fraction(20 * (1 << 10), 7 * factorial(5)) == Fraction(512, 21), "E_1(2) exact")
    check(20 * (1 << 31) < 7 * factorial(13), "E_1(6) < -1")
    check(20 * (1 << 38) < 7 * factorial(15), "E_1(7) < -3")
    check((1 << 13) < (factorial(3) ** 2) * (1 << 8), "E_2(1) < 4")
    check((1 << 35) < (factorial(9) ** 2), "E_2(4) < -2")
    check(factorial(11) > (1 << 25), "E_2(5) < -6.5")
    check(factorial(13) > (1 << 32), "E_2(6) < -10.5")
    check(6 * (2 * 14 + 1) < (1 << 14), "r >= 16384 slack certificate")
    for n in range(1, 51):
        check(factorial(n) * (3 ** n) > n ** n, f"n! > (n/3)^n at n={n}")

    # Pure-integer power-of-4 certificates up to k0 = 30
    for k0 in range(0, 31):
        val = Phi_exact(1 << (2 * k0))
        base = 1 << (6 * k0 * k0)
        check(val < 16 * base, f"Power-of-4 universal bound at k0={k0}")
        if k0 >= 6:
            check(2 * val < base, f"Power-of-4 (-1) threshold at k0={k0}")
        if k0 >= 7:
            check(8 * val < base, f"Power-of-4 (-3) threshold at k0={k0}")
    print("[PASS] All pure-integer Lemma 3, Lemma 6, and power-of-4 (k0 <= 30) certificates verified.")

    # =========================================================================
    # MODULE 5: Exhaustive Phi(r') Scan over r' in [1, 25000] & Walls to 10^18
    # =========================================================================
    print("\n=== MODULE 5: Exhaustive Phi(r') Scan for r' in [1, 25000] and Power-of-4 Walls to 10^18 ===")
    const_512_21 = math.log2(512 / 21)
    max_excess = (-1e9, -1)
    last_fail_minus1 = -1
    last_fail_minus3 = -1
    last_fail_1way_zero = -1
    last_fail_2way_zero = -1
    prev_phi = 0

    for rp in range(1, 25001):
        phi = Phi_exact(rp)
        if rp > 1:
            check(phi > prev_phi, f"Monotonicity failed at r'={rp}")
        prev_phi = phi
        L = math.log2(rp)
        lp = exact_log2_bigint(phi)
        exc = lp - 1.5 * L * L
        if exc > max_excess[0]:
            max_excess = (exc, rp)
        check(exc < const_512_21 < 37 / 8, f"Lemma 6 Claim 1 at r'={rp}")
        if rp >= 2:
            sub_rhs = 1.5 * L * L - L * math.log2(L) + 4.1 * L + 2
            check(lp < sub_rhs, f"Lemma 6 Claim 2 at r'={rp}")
        if exc >= -1.0:
            last_fail_minus1 = rp
        if exc >= -3.0:
            last_fail_minus3 = rp
        d1 = (phi - 1).bit_length()
        if d1 >= 1.5 * L * L:
            last_fail_1way_zero = rp
        if d1 + 1 >= 1.5 * L * L:
            last_fail_2way_zero = rp
        if rp >= 4095:
            check(exc < -1.0, f"Lemma 6 Claim 3 (-1) at r'={rp}")
        if rp >= 16383:
            check(exc < -3.0, f"Lemma 6 Claim 3 (-3) at r'={rp}")

    check(max_excess[1] == 64 and abs(max_excess[0] - 3.622638) < 1e-5, "Global max excess at r'=64")
    check(last_fail_minus1 == 1110, f"Expected last_fail_minus1=1110, got {last_fail_minus1}")
    check(last_fail_minus3 == 4344, f"Expected last_fail_minus3=4344, got {last_fail_minus3}")
    check(last_fail_1way_zero == 1097, f"Expected last_fail_1way_zero=1097, got {last_fail_1way_zero}")
    check(last_fail_2way_zero == 4175, f"Expected last_fail_2way_zero=4175, got {last_fail_2way_zero}")

    # Power-of-4 transitions up to k0 = 30 (r' ~ 4^30 > 1.15e18)
    for k0 in range(1, 31):
        p4 = 1 << (2 * k0)
        check(Phi_exact(p4 - 1) < Phi_exact(p4), f"Wall monotonicity at k0={k0}")
        for rp in (p4 - 1, p4, p4 + 1, 2 * p4, 2 * p4 + 1):
            phi = Phi_exact(rp)
            L = math.log2(rp)
            lp = exact_log2_bigint(phi)
            exc = lp - 1.5 * L * L
            check(exc < const_512_21 < 37 / 8, f"Wall Claim 1 at r'={rp}")
            check(lp < 1.5 * L * L - L * math.log2(L) + 4.1 * L + 2, f"Wall Claim 2 at r'={rp}")
            if rp >= 4095:
                check(exc < -1.0, f"Wall Claim 3 (-1) at r'={rp}")
            if rp >= 16383:
                check(exc < -3.0, f"Wall Claim 3 (-3) at r'={rp}")
    print(
        f"[PASS] Scanned ALL r' in [1, 25000] + walls to 4^30 = {4**30}: "
        f"max excess = {max_excess[0]:.6f} at r'={max_excess[1]}; "
        f"last fails = ({last_fail_minus1}, {last_fail_minus3}, {last_fail_1way_zero}, {last_fail_2way_zero})."
    )

    # =========================================================================
    # MODULE 6: Scope Boundary & Obstruction Witnesses (Section 5)
    # =========================================================================
    print("\n=== MODULE 6: Scope Boundary and Section 5 Obstruction Witnesses ===")
    # Proper row subset X = {e_1, ..., e_100} subsetneq F_2^100 breaks Theorem 1 exponentially
    lp_101 = exact_log2_bigint(Phi_exact(101))
    check(100 > lp_101, "Expected exponential violation on proper row subset X of size 100")

    # Block-diagonal counterexample M = diag(M_1, M_2) for s = 1..5
    for s in range(1, 6):
        m1_rows = 1 << s
        tot = m1_rows + s
        M = [[0] * tot for _ in range(tot)]
        for i in range(m1_rows):
            for j in range(s):
                M[i][j] = (i >> j) & 1
        for i in range(s):
            for j in range(m1_rows):
                M[m1_rows + i][s + j] = (j >> i) & 1
        rk = rank_Q(M)
        nrow = len({tuple(row) for row in M})
        ncol = len({tuple(M[i][j] for i in range(tot)) for j in range(tot)})
        check(rk == 2 * s, f"Block-diagonal rank at s={s}")
        check(nrow == (1 << s) + s and ncol == (1 << s) + s, f"Block-diagonal distinct count at s={s}")
        check(ceil_log2_int(ncol) == s + 1, f"Block-diagonal one-way complexity at s={s}")

    # Cubic monomial x_1 x_2 x_3 on F_2^3 breaks flat-spectrum / projective-Parseval uniformity
    cub = [1 if x == 7 else 0 for x in range(8)]
    hg_cub = wht_exact_Q([1 - 2 * b for b in cub], 3)
    check(hg_cub[0] == Fraction(3, 4), "Cubic monomial WHT(0) != 3/4")
    for idx in range(1, 8):
        check(abs(hg_cub[idx]) == Fraction(1, 4), f"Cubic monomial |WHT({idx})| != 1/4")
    print(f"[PASS] Scope boundary (a=100: 100 > {lp_101:.2f}), block-diagonal (s=1..5), and cubic WHT verified.")

    dt = time.perf_counter() - t0
    print(f"\nALL {ASSERTIONS} EXACT AND ADVERSARIAL ASSERTIONS PASSED! (elapsed {dt:.2f}s)")


if __name__ == "__main__":
    main()
