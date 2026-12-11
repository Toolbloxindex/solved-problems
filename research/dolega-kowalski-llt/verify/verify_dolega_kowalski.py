#!/usr/bin/env python3
"""Clean-room exact verification suite for:
  "Cospin LLT cumulant positivity for unicellular and ribbon skew diagrams
   via Hessenberg twin manifolds"

Run with: python3 -I verify_dolega_kowalski.py

Independently verifies in exact arithmetic (Python stdlib only):
  (a) Theorem 1 & Corollary 1.1: column-height cospin correction vs raw-y
      failures across small skew pairs (including ((1),(2,2)/(1)) and
      ((2,2)/(2),(1,1))) and pairwise additivity of m(nu).
  (b) Suite 4 high-complexity non-Macdonald Schur expansions + Dołęga-Kowalski
      Example 2.8 + Section 4.2 q-Jacobi-Trudi identity and (2,2,2) 1-indexed
      Bruhat non-inclusion.
  (c) Theorem 2: direct GKM linear algebra for all 7 unit interval graphs at
      n = 3, 4 (matching exact LLT_H(x; q) with no omega-twist) and exact
      degree-3 Hilbert deficiencies (-2 for K_{1,3}, -3 for C_4).
  (d) Lemma 3.3 (prism-and-cone homotopy dh + hd = id for r = 2, 3, 4),
      Proposition 3.6 (mixed-hypercube exactness), Lemma 3.7 (G_a-translation
      divisibility including m = 2 at n = 5), and Theorem 4 (rescaled
      complexes over R including non-injective colorings and exact S_4
      Frobenius character of H^1).
  (e) Corollary 4.1: pairwise ribbon dominance m(R_a, R_b) >= m_Mac(R_a, R_b)
      across all 225 column pairs of heights <= 4, plus exact Tutte-polynomial
      Macdonald cumulant expansion checks.
"""

from __future__ import annotations

import itertools
import math
import time
from collections import defaultdict
from fractions import Fraction

PRIME = 1_000_000_007  # Large prime for exact finite-field linear algebra


# =============================================================================
# Polynomials in Z[q] represented as dict[int, int]
# =============================================================================

def poly_clean(p: dict[int, int]) -> dict[int, int]:
    return {k: v for k, v in p.items() if v != 0}


def poly_add(a: dict[int, int], b: dict[int, int], sign: int = 1) -> dict[int, int]:
    res = dict(a)
    for k, v in b.items():
        res[k] = res.get(k, 0) + sign * v
    return poly_clean(res)


def poly_scale(a: dict[int, int], c: int) -> dict[int, int]:
    if c == 0:
        return {}
    return poly_clean({k: v * c for k, v in a.items()})


def poly_mul(a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
    res: dict[int, int] = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            res[k1 + k2] = res.get(k1 + k2, 0) + v1 * v2
    return poly_clean(res)


def poly_shift(a: dict[int, int], shift: int) -> dict[int, int]:
    return {k + shift: v for k, v in a.items() if v != 0}


def poly_div_q_minus_1(a: dict[int, int], power: int) -> dict[int, int]:
    """Exact division of p(q) in Z[q] by (q - 1)^power; raises if not exact."""
    cur = poly_clean(a)
    for _ in range(power):
        if not cur:
            continue
        if min(cur) < 0:
            raise ValueError(f"Negative q-degree before division: {cur}")
        max_d = max(cur)
        q_out: dict[int, int] = {}
        rem = dict(cur)
        for d in range(max_d, 0, -1):
            c = rem.get(d, 0)
            if c:
                q_out[d - 1] = c
                rem[d] = 0
                rem[d - 1] = rem.get(d - 1, 0) + c
        if rem.get(0, 0) != 0:
            raise ValueError(f"Not divisible by (q - 1): remainder {rem.get(0, 0)}")
        cur = poly_clean(q_out)
    return cur


def poly_str(p: dict[int, int]) -> str:
    if not p:
        return "0"
    parts = []
    for k in sorted(p):
        v = p[k]
        if k == 0:
            parts.append(str(v))
        elif k == 1:
            parts.append("q" if v == 1 else f"{v}q")
        else:
            parts.append(f"q^{k}" if v == 1 else f"{v}q^{k}")
    return " + ".join(parts)


# =============================================================================
# Partitions, Kostka matrices, symmetric functions, and skew diagrams
# =============================================================================

def partitions(n: int, max_part: int | None = None) -> list[tuple[int, ...]]:
    if n == 0:
        return [()]
    if max_part is None:
        max_part = n
    out = []
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            out.append((first,) + rest)
    return out


def set_partitions(items: list[int]) -> list[tuple[tuple[int, ...], ...]]:
    if not items:
        return [()]
    first = items[0]
    res = []
    for p in set_partitions(items[1:]):
        res.append(((first,),) + p)
        for i in range(len(p)):
            new_b = (first,) + p[i]
            res.append(p[:i] + (new_b,) + p[i + 1:])
    return res


def skew_cells(lam: tuple[int, ...], mu: tuple[int, ...] = ()) -> list[tuple[int, int]]:
    """Return cells (x, y) (1-indexed col x, row y) of French skew diagram lam/mu."""
    cells = []
    for y_idx, row_len in enumerate(lam):
        y = y_idx + 1
        start = mu[y_idx] if y_idx < len(mu) else 0
        for x in range(start + 1, row_len + 1):
            cells.append((x, y))
    return cells


def col_heights(cells: list[tuple[int, int]]) -> dict[tuple[int, int], int]:
    """Column height h(x, y) = |{y' <= y : (x, y') in cells}|."""
    by_col: dict[int, list[int]] = defaultdict(list)
    for x, y in cells:
        by_col[x].append(y)
    h: dict[tuple[int, int], int] = {}
    for x, ys in by_col.items():
        for idx, y in enumerate(sorted(ys), start=1):
            h[(x, y)] = idx
    return h


def attacking_pairs(
    shapes: list[list[tuple[int, int]]],
    shifts: list[int] | None = None,
) -> list[tuple[tuple[int, tuple[int, int]], tuple[int, tuple[int, int]]]]:
    """Return all ordered attacking pairs ((k, box), (k', box')) with 0 < c~' - c~ < l."""
    ell = len(shapes)
    if shifts is None:
        shifts = [0] * ell
    all_boxes = []
    for k, cells in enumerate(shapes):
        sk = shifts[k]
        for (x, y) in cells:
            ctilde = ell * (x - y + sk) + k
            all_boxes.append((ctilde, k, (x, y)))
    pairs = []
    for c1, k1, b1 in all_boxes:
        for c2, k2, b2 in all_boxes:
            if 0 < c2 - c1 < ell:
                pairs.append(((k1, b1), (k2, b2)))
    return pairs


def enum_ssyt_single(cells: list[tuple[int, int]], max_val: int) -> list[dict[tuple[int, int], int]]:
    """Enumerate all SSYTs of a single skew diagram with entries in 1..max_val."""
    ordered = sorted(cells, key=lambda b: (b[1], b[0]))
    cell_set = set(cells)
    res: list[dict[tuple[int, int], int]] = []
    cur: dict[tuple[int, int], int] = {}

    def bt(idx: int) -> None:
        if idx == len(ordered):
            res.append(dict(cur))
            return
        x, y = ordered[idx]
        lo = 1
        if (x - 1, y) in cell_set:
            lo = max(lo, cur[(x - 1, y)])
        if (x, y - 1) in cell_set:
            lo = max(lo, cur[(x, y - 1)] + 1)
        for v in range(lo, max_val + 1):
            cur[(x, y)] = v
            bt(idx + 1)
        cur.pop((x, y), None)

    bt(0)
    return res


def enum_syt_tuple(shapes: list[list[tuple[int, int]]]) -> list[dict[tuple[int, tuple[int, int]], int]]:
    """Enumerate all standard fillings SYT(nu) of an l-tuple of skew shapes."""
    cell_sets = [set(s) for s in shapes]
    n = sum(len(s) for s in shapes)
    # Build prerequisite map: box -> boxes that must be filled strictly earlier
    # In SSYT standardized by reading order, rows increase weakly -> in SYT rows increase strictly,
    # columns increase strictly.
    all_boxes = [(k, b) for k, cells in enumerate(shapes) for b in cells]
    res: list[dict[tuple[int, tuple[int, int]], int]] = []
    filled: dict[tuple[int, tuple[int, int]], int] = {}

    # Track available boxes (both left and down neighbors already filled)
    def bt(val: int) -> None:
        if val > n:
            res.append(dict(filled))
            return
        for k, (x, y) in all_boxes:
            if (k, (x, y)) in filled:
                continue
            if (x - 1, y) in cell_sets[k] and (k, (x - 1, y)) not in filled:
                continue
            if (x, y - 1) in cell_sets[k] and (k, (x, y - 1)) not in filled:
                continue
            filled[(k, (x, y))] = val
            bt(val + 1)
            del filled[(k, (x, y))]

    bt(1)
    return res


_KOSTKA_CACHE: dict[int, tuple[list[tuple[int, ...]], list[list[int]], list[list[int]]]] = {}


def get_kostka_data(n: int) -> tuple[list[tuple[int, ...]], list[list[int]], list[list[int]]]:
    """Return (parts_list, K, K_inv) where K[i][j] = K_{parts[i], parts[j]} (unitriangular)."""
    if n in _KOSTKA_CACHE:
        return _KOSTKA_CACHE[n]
    parts = partitions(n)  # Descending lex order
    m = len(parts)
    part_idx = {p: i for i, p in enumerate(parts)}
    K = [[0] * m for _ in range(m)]
    for i, lam in enumerate(parts):
        cells = skew_cells(lam)
        ordered = sorted(cells, key=lambda b: (b[1], b[0]))
        cset = set(cells)
        for j in range(i, m):
            mu = parts[j]
            rem = list(mu)
            k_mu = len(mu)
            cur: dict[tuple[int, int], int] = {}
            cnt = 0

            def bt(idx: int) -> None:
                nonlocal cnt
                if idx == len(ordered):
                    cnt += 1
                    return
                x, y = ordered[idx]
                lo = 1
                if (x - 1, y) in cset:
                    lo = max(lo, cur[(x - 1, y)])
                if (x, y - 1) in cset:
                    lo = max(lo, cur[(x, y - 1)] + 1)
                for v in range(lo, k_mu + 1):
                    if rem[v - 1] > 0:
                        rem[v - 1] -= 1
                        cur[(x, y)] = v
                        bt(idx + 1)
                        rem[v - 1] += 1
                cur.pop((x, y), None)

            bt(0)
            K[i][j] = cnt

    # Invert upper-triangular unitriangular matrix K over Z
    K_inv = [[0] * m for _ in range(m)]
    for i in range(m):
        K_inv[i][i] = 1
    for i in range(m - 1, -1, -1):
        for j in range(i + 1, m):
            s = 0
            for k in range(i + 1, j + 1):
                s += K[i][k] * K_inv[k][j]
            K_inv[i][j] = -s

    _KOSTKA_CACHE[n] = (parts, K, K_inv)
    return parts, K, K_inv


def fundamental_to_schur(n: int, fund_coeffs: dict[frozenset[int], dict[int, int]]) -> dict[tuple[int, ...], dict[int, int]]:
    """Convert a symmetric function given in Gessel's fundamental basis F_{n, D} to Schur basis."""
    if n == 0:
        return {(): fund_coeffs.get(frozenset(), {0: 1})}
    parts, _, K_inv = get_kostka_data(n)
    # Compute monomial coefficients [m_mu] = sum_{D subset C(mu)} coeff(F_{n, D})
    m_coeffs: list[dict[int, int]] = []
    for mu in parts:
        cuts = set()
        acc = 0
        for part in mu[:-1]:
            acc += part
            cuts.add(acc)
        c: dict[int, int] = {}
        for D, poly in fund_coeffs.items():
            if D.issubset(cuts):
                c = poly_add(c, poly)
        m_coeffs.append(c)
    # s = K^{-1} m (wait: s_lam = sum_mu K_{lam,mu} m_mu => m_mu = sum_lam (K^{-1})_{mu,lam} s_lam
    # so [s_lam] = sum_mu [m_mu] * (K^{-1})_{mu, lam} = sum_mu (K_inv^T)[lam][mu] * m_coeffs[mu])
    # Wait: check! G = sum_lam a_lam s_lam = sum_lam a_lam sum_mu K_{lam, mu} m_mu
    # => [m_mu] G = sum_lam a_lam K_{lam, mu} => m^T = a^T K => a^T = m^T K^{-1}
    # => a_lam = sum_mu m_mu * (K^{-1})_{mu, lam}!
    out: dict[tuple[int, ...], dict[int, int]] = {}
    for j, lam in enumerate(parts):
        acc_p: dict[int, int] = {}
        for i in range(len(parts)):
            if K_inv[i][j] != 0 and m_coeffs[i]:
                acc_p = poly_add(acc_p, poly_scale(m_coeffs[i], K_inv[i][j]))
        if acc_p:
            out[lam] = acc_p
    return out


def schur_to_h(n: int, s_coeffs: dict[tuple[int, ...], dict[int, int]]) -> dict[tuple[int, ...], dict[int, int]]:
    """Convert from Schur basis to complete homogeneous h-basis (h_mu = sum_lam K_{lam,mu} s_lam)."""
    if n == 0:
        return dict(s_coeffs)
    parts, _, K_inv = get_kostka_data(n)
    # h = K^T s => s = (K^T)^{-1} h => sum_lam a_lam s_lam = sum_mu (sum_lam a_lam (K_inv)_{mu, lam}) h_mu?
    # Check: s_lam = sum_mu (K^{-1})_{mu, lam} h_mu because
    # sum_lam K_{lam, nu} s_lam = h_nu => K^T s = h => s = (K^{-1})^T h => s_lam = sum_mu (K_inv)[mu][lam] h_mu!
    pidx = {p: i for i, p in enumerate(parts)}
    out: dict[tuple[int, ...], dict[int, int]] = {}
    for mu_i, mu in enumerate(parts):
        acc_p: dict[int, int] = {}
        for lam, poly in s_coeffs.items():
            lam_i = pidx[lam]
            c = K_inv[mu_i][lam_i]
            if c != 0:
                acc_p = poly_add(acc_p, poly_scale(poly, c))
        if acc_p:
            out[mu] = acc_p
    return out


def h_to_schur(n: int, h_coeffs: dict[tuple[int, ...], dict[int, int]]) -> dict[tuple[int, ...], dict[int, int]]:
    """Convert from h-basis to Schur basis: [s_lam] = sum_mu K_{lam, mu} [h_mu]."""
    if n == 0:
        return dict(h_coeffs)
    parts, K, _ = get_kostka_data(n)
    pidx = {p: i for i, p in enumerate(parts)}
    out: dict[tuple[int, ...], dict[int, int]] = {}
    for lam_i, lam in enumerate(parts):
        acc_p: dict[int, int] = {}
        for mu, poly in h_coeffs.items():
            c = K[lam_i][pidx[mu]]
            if c != 0:
                acc_p = poly_add(acc_p, poly_scale(poly, c))
        if acc_p:
            out[lam] = acc_p
    return out


def h_mul(a: dict[tuple[int, ...], dict[int, int]], b: dict[tuple[int, ...], dict[int, int]]) -> dict[tuple[int, ...], dict[int, int]]:
    out: dict[tuple[int, ...], dict[int, int]] = {}
    for p1, q1 in a.items():
        for p2, q2 in b.items():
            p = tuple(sorted(p1 + p2, reverse=True))
            out[p] = poly_add(out.get(p, {}), poly_mul(q1, q2))
    return {k: v for k, v in out.items() if v}


def llt_schur(
    shapes: list[list[tuple[int, int]]],
    shifts: list[int] | None = None,
    cospin: bool = True,
) -> tuple[dict[tuple[int, ...], dict[int, int]], int]:
    """Compute exact Schur expansion of LLT(nu) or LLT^cospin(nu), returning (schur_dict, m_nu)."""
    ell = len(shapes)
    if shifts is None:
        shifts = [0] * ell
    n = sum(len(s) for s in shapes)
    if n == 0:
        return {(): {0: 1}}, 0

    # Reading order: (ctilde, -y) ascending
    all_boxes = []
    for k, cells in enumerate(shapes):
        sk = shifts[k]
        for (x, y) in cells:
            ctilde = ell * (x - y + sk) + k
            all_boxes.append(((ctilde, -y), k, (x, y)))
    all_boxes.sort()
    pos_map = {(k, b): idx for idx, (_, k, b) in enumerate(all_boxes)}

    att = attacking_pairs(shapes, shifts)
    # Compute m(nu) via T_min = col_heights
    h_map: dict[tuple[int, tuple[int, int]], int] = {}
    for k, cells in enumerate(shapes):
        hk = col_heights(cells)
        for b, hv in hk.items():
            h_map[(k, b)] = hv
    m_nu = sum(1 for u, v in att if h_map[u] > h_map[v])

    syts = enum_syt_tuple(shapes)
    fund: dict[frozenset[int], dict[int, int]] = {}
    min_inv_seen = None
    for T in syts:
        inv_cnt = sum(1 for u, v in att if T[u] > T[v])
        if min_inv_seen is None or inv_cnt < min_inv_seen:
            min_inv_seen = inv_cnt
        inv_pos = [0] * (n + 1)
        for box, val in T.items():
            inv_pos[val] = pos_map[box]
        des = frozenset(i for i in range(1, n) if inv_pos[i + 1] < inv_pos[i])
        deg = inv_cnt - m_nu if cospin else inv_cnt
        fund[des] = poly_add(fund.get(des, {}), {deg: 1})

    assert min_inv_seen == m_nu or not cospin
    # Note: min over SSYT can be <= min over SYT; m_nu = inv(T_min) is the true SSYT min!
    return fundamental_to_schur(n, fund), m_nu


def cospin_llt_cumulant_schur(
    shapes: list[list[tuple[int, int]]],
    coloring: list[int],
    shifts: list[int] | None = None,
    cospin: bool = True,
) -> dict[tuple[int, ...], dict[int, int]]:
    """Compute exact normalized cospin (or raw) LLT cumulant in the Schur basis."""
    ell = len(shapes)
    if shifts is None:
        shifts = [0] * ell
    r = max(coloring)
    assert set(coloring) == set(range(1, r + 1))
    n = sum(len(s) for s in shapes)

    # Precompute h-basis expansion for each nonempty subset B of [r]
    block_h: dict[tuple[int, ...], dict[tuple[int, ...], dict[int, int]]] = {}
    for sz in range(1, r + 1):
        for B in itertools.combinations(range(1, r + 1), sz):
            idxs = [i for i in range(ell) if coloring[i] in B]
            sub_shapes = [shapes[i] for i in idxs]
            sub_shifts = [shifts[i] for i in idxs]
            sub_n = sum(len(s) for s in sub_shapes)
            s_exp, _ = llt_schur(sub_shapes, sub_shifts, cospin=cospin)
            block_h[B] = schur_to_h(sub_n, s_exp)

    total_h: dict[tuple[int, ...], dict[int, int]] = {}
    for pi in set_partitions(list(range(1, r + 1))):
        mu_val = ((-1) ** (len(pi) - 1)) * math.factorial(len(pi) - 1)
        prod_h: dict[tuple[int, ...], dict[int, int]] = {(): {0: 1}}
        for B in pi:
            prod_h = h_mul(prod_h, block_h[tuple(sorted(B))])
        for mu, poly in prod_h.items():
            total_h[mu] = poly_add(total_h.get(mu, {}), poly_scale(poly, mu_val))

    total_s = h_to_schur(n, total_h)
    out: dict[tuple[int, ...], dict[int, int]] = {}
    for lam, poly in total_s.items():
        q_poly = poly_div_q_minus_1(poly, r - 1)
        if q_poly:
            out[lam] = q_poly
    return out


# =============================================================================
# PART (a): Column-height cospin correction & pairwise additivity
# =============================================================================

def verify_part_a() -> None:
    print("=== (a) Column-Height Cospin Correction & Pairwise Additivity ===")

    def test_pair(s1: list[tuple[int, int]], s2: list[tuple[int, int]], max_val: int = 4) -> tuple[bool, bool, int]:
        shapes = [s1, s2]
        att = attacking_pairs(shapes)
        csets = [set(s1), set(s2)]
        hmaps = [col_heights(s1), col_heights(s2)]
        h_all = {(k, b): hmaps[k][b] for k, s in enumerate(shapes) for b in s}
        m_pred = sum(1 for u, v in att if h_all[u] > h_all[v])

        ssyts1 = enum_ssyt_single(s1, max_val)
        ssyts2 = enum_ssyt_single(s2, max_val)
        raw_diffs = set()
        h_diffs = set()
        min_inv = None

        for T1 in ssyts1:
            for T2 in ssyts2:
                T = {(0, b): v for b, v in T1.items()}
                T.update({(1, b): v for b, v in T2.items()})
                inv_set = {(u, v) for u, v in att if T[u] > T[v]}
                inv_cnt = len(inv_set)
                if min_inv is None or inv_cnt < min_inv:
                    min_inv = inv_cnt
                cospin_raw = 0
                cospin_h = 0
                for (u, v) in inv_set:
                    vk, (vx, vy) = v
                    v_up = (vk, (vx, vy + 1))
                    up_cond = ((vx, vy + 1) not in csets[vk]) or ((v_up, u) in inv_set)
                    if up_cond:
                        if u[1][1] <= vy:
                            cospin_raw += 1
                        if h_all[u] <= h_all[v]:
                            cospin_h += 1
                raw_diffs.add(inv_cnt - cospin_raw)
                h_diffs.add(inv_cnt - cospin_h)

        assert min_inv == m_pred
        return (raw_diffs == {m_pred}), (h_diffs == {m_pred}), m_pred

    # Explicit counterexamples from Section 1
    r1, h1, m1 = test_pair(skew_cells((1,)), skew_cells((2, 2), (1,)), max_val=4)
    assert (not r1) and h1 and m1 == 0
    print(f"  ((1), (2,2)/(1)): m={m1}, raw-y PASS={r1} (expected False), col-h PASS={h1}")

    r2, h2, m2 = test_pair(skew_cells((2, 2), (2,)), skew_cells((1, 1)), max_val=4)
    assert (not r2) and h2 and m2 == 1
    print(f"  ((2,2)/(2), (1,1)): m={m2}, raw-y PASS={r2} (expected False), col-h PASS={h2}")

    # Exhaustive sweep over skew shapes lam/mu with lam inside (3,3,3), |lam/mu| <= 4, pair total <= 5
    small_shapes: list[list[tuple[int, int]]] = []
    seen_cell_sets: set[frozenset[tuple[int, int]]] = set()
    all_lam = [p for sz in range(1, 7) for p in partitions(sz) if len(p) <= 3 and p[0] <= 3]
    for lam in all_lam:
        all_mu = [()] + [p for sz in range(1, sum(lam)) for p in partitions(sz)
                         if len(p) <= len(lam) and all(p[i] <= lam[i] for i in range(len(p)))]
        for mu in all_mu:
            cells = skew_cells(lam, mu)
            if 1 <= len(cells) <= 4:
                key = frozenset(cells)
                if key not in seen_cell_sets:
                    seen_cell_sets.add(key)
                    small_shapes.append(cells)

    tested_pairs = 0
    raw_failures = 0
    col_h_failures = 0
    for s1 in small_shapes:
        for s2 in small_shapes:
            if len(s1) + len(s2) <= 5:
                tested_pairs += 1
                ok_raw, ok_h, _ = test_pair(s1, s2, max_val=3)
                if not ok_raw:
                    raw_failures += 1
                if not ok_h:
                    col_h_failures += 1

    assert col_h_failures == 0 and raw_failures > 0
    print(f"  Exhaustive sweep ({tested_pairs} skew pairs, n <= 5): raw-y failures = {raw_failures}, col-h failures = {col_h_failures}")

    # Verify pairwise additivity m(nu) = sum_{a<b} m(nu^a, nu^b) on 216 skew triples
    triple_pool = [
        skew_cells((1,)),
        skew_cells((2,)),
        skew_cells((1, 1)),
        skew_cells((2, 1)),
        skew_cells((2, 2), (1,)),
        skew_cells((2, 2), (2,)),
    ]
    triple_count = 0
    for s1, s2, s3 in itertools.product(triple_pool, repeat=3):
        shapes = [s1, s2, s3]
        att = attacking_pairs(shapes)
        h_all = {(k, b): hv for k, s in enumerate(shapes) for b, hv in col_heights(s).items()}
        m_total = sum(1 for u, v in att if h_all[u] > h_all[v])
        m_pair_sum = 0
        for a, b in [(0, 1), (0, 2), (1, 2)]:
            att_ab = attacking_pairs([shapes[a], shapes[b]])
            h_ab = {(0, x): h_all[(a, x)] for x in shapes[a]}
            h_ab.update({(1, x): h_all[(b, x)] for x in shapes[b]})
            m_pair_sum += sum(1 for u, v in att_ab if h_ab[u] > h_ab[v])
        assert m_total == m_pair_sum
        triple_count += 1
    print(f"  Pairwise additivity verified on {triple_count}/{triple_count} skew triples. [PASS]\n")


# =============================================================================
# PART (b): DK22 Example 2.8, Suite 4 Schur expansions, q-JT & (2,2,2) obstruction
# =============================================================================

def verify_part_b() -> None:
    print("=== (b) DK22 Example 2.8, Suite 4 Schur Expansions & Section 4.2 ===")

    # 1. Validate against DK22 Example 2.8: nu = ((2,2)/(1), (2), (1,1)), f=(1,2,3) and f'=(1,2,1)
    ex_shapes = [skew_cells((2, 2), (1,)), skew_cells((2,)), skew_cells((1, 1))]
    for f_col in ([1, 2, 3], [1, 2, 1]):
        cum = cospin_llt_cumulant_schur(ex_shapes, f_col)
        for lam, poly in cum.items():
            assert all(v > 0 for v in poly.values()), f"Negative coeff at {lam}: {poly}"
        print(f"  DK22 Ex 2.8 f={f_col}: {len(cum)} Schur terms, all in Z_>=0[q]")

    # 2. Suite 4 high-complexity non-Macdonald instances
    suite4 = [
        (
            "((2,2),(2,2)), f=(1,2)",
            [skew_cells((2, 2)), skew_cells((2, 2))],
            [1, 2],
            3,
            5,
            {
                (4, 3, 1): {0: 1},
                (4, 2, 2): {0: 1, 1: 1},
                (3, 3, 1, 1): {0: 1, 1: 1},
                (3, 2, 2, 1): {0: 1, 1: 1, 2: 1},
            },
        ),
        (
            "((2,2),(2,2)/(1),(1)), f=(1,2,3)",
            [skew_cells((2, 2)), skew_cells((2, 2), (1,)), skew_cells((1,))],
            [1, 2, 3],
            4,
            9,
            {
                (4, 3, 1): {0: 1},
                (4, 2, 2): {0: 1},
                (4, 2, 1, 1): {0: 2, 1: 1},
                (3, 3, 2): {0: 2, 1: 1},
            },
        ),
        (
            "((3,3)/(1),(2,2)/(1)), f=(1,2)",
            [skew_cells((3, 3), (1,)), skew_cells((2, 2), (1,))],
            [1, 2],
            2,
            8,
            {
                (5, 2, 1): {0: 1},
                (4, 4): {0: 1},
                (4, 3, 1): {0: 2, 1: 1},
                (4, 2, 2): {0: 1, 1: 1},
            },
        ),
        (
            "((2,2,2)/(1,1),(2,2,2)/(1,1)), f=(1,2)",
            [skew_cells((2, 2, 2), (1, 1)), skew_cells((2, 2, 2), (1, 1))],
            [1, 2],
            2,
            10,
            {
                (4, 2, 1, 1): {0: 1},
                (4, 1, 1, 1, 1): {0: 1, 1: 1},
                (3, 3, 2): {0: 1},
                (3, 3, 1, 1): {0: 1, 1: 1},
            },
        ),
    ]
    for label, shapes, f_col, exp_m, exp_terms, exp_leading in suite4:
        _, m_nu = llt_schur(shapes, cospin=True)
        cum = cospin_llt_cumulant_schur(shapes, f_col, cospin=True)
        assert m_nu == exp_m, f"{label}: expected m={exp_m}, got {m_nu}"
        assert len(cum) == exp_terms, f"{label}: expected {exp_terms} terms, got {len(cum)}"
        for lam, poly in cum.items():
            assert all(v > 0 for v in poly.values()), f"Negative coeff in {label} at {lam}"
        ordered_terms = sorted(cum.keys(), reverse=True)[:4]
        for lam, exp_poly in exp_leading.items():
            assert lam in ordered_terms and cum[lam] == exp_poly, f"Mismatch at {label} {lam}: {cum.get(lam)}"
        print(f"  Suite 4 {label}: m={m_nu}, {len(cum)} Schur terms, leading 4 match verbatim.")

    # 3. Section 4.2 q-Jacobi-Trudi identity & (2,2,2) 1-indexed Bruhat non-inclusion
    def q_jt_check(lam: tuple[int, ...], mu: tuple[int, ...], ext: list[list[tuple[int, int]]], exp_int: int) -> None:
        k = len(lam)
        mu_pad = mu + (0,) * (k - len(mu))
        cells = skew_cells(lam, mu)
        int_cnt = sum(
            1
            for (x1, y1) in cells
            for (x2, y2) in cells
            if y2 > y1 and (x2 - y2) == (x1 - y1 - 1)
        )
        assert int_cnt == exp_int
        rhs_s, _ = llt_schur([cells] + ext, cospin=False)
        rhs_shifted = {p: poly_shift(poly, int_cnt) for p, poly in rhs_s.items()}

        L = [mu_pad[i] - i for i in range(k)]  # leftmost content - 1: Wait, leftmost cell has x=mu_i+1, y=i+1 -> c = mu_i - i
        R = [lam[i] - (i + 1) for i in range(k)]  # rightmost cell has x=lam_i, y=i+1 -> c = lam_i - i - 1
        lhs_s: dict[tuple[int, ...], dict[int, int]] = {}
        for perm in itertools.permutations(range(k)):
            # sign of perm
            inv_p = sum(1 for a in range(k) for b in range(a + 1, k) if perm[a] > perm[b])
            sgn = -1 if inv_p % 2 else 1
            strips = []
            shifts = []
            valid = True
            for i in range(k):
                length = R[perm[i]] - L[i] + 1
                if length < 0:
                    valid = False
                    break
                if length == 0:
                    strips.append([])
                    shifts.append(0)
                else:
                    strips.append([(x, 1) for x in range(1, length + 1)])
                    # cell (1,1) has x-y = 0, want content L[i] => shift = L[i]
                    shifts.append(L[i])
            if not valid:
                continue
            term_s, _ = llt_schur(strips + ext, shifts + [0] * len(ext), cospin=False)
            for p, poly in term_s.items():
                lhs_s[p] = poly_add(lhs_s.get(p, {}), poly_scale(poly, sgn))
        lhs_s = {p: poly for p, poly in lhs_s.items() if poly}
        assert lhs_s == rhs_shifted, f"q-JT mismatch for {lam}/{mu}"

    q_jt_check((2, 2), (), [skew_cells((1,))], 2)
    q_jt_check((3, 2), (), [skew_cells((1,))], 2)
    q_jt_check((2, 2, 2), (), [], 5)
    print("  q-Jacobi-Trudi verified on (2,2)+(1) [int=2], (3,2)+(1) [int=2], (2,2,2) [int=5].")

    # 1-indexed Bruhat non-inclusion for (2,2,2): compare perm (1,0,2) vs (2,0,1)
    def base_graph_for_perm_222(perm: tuple[int, int, int]) -> set[tuple[int, int]]:
        L = [0, -1, -2]
        R = [1, 0, -1]
        # Build non-empty strips in order (or keeping index k in 0,1,2)
        ell = 3
        boxes = []
        for k in range(3):
            length = R[perm[k]] - L[k] + 1
            assert length >= 0
            for t in range(length):
                c = L[k] + t
                ctilde = ell * c + k
                boxes.append((ctilde, k, t))
        boxes.sort()
        assert len(boxes) == 6
        edges = set()
        for i in range(6):
            for j in range(i + 1, 6):
                ci, ki, ti = boxes[i]
                cj, kj, tj = boxes[j]
                if 0 < cj - ci < ell:  # attacking edge
                    edges.add((i + 1, j + 1))
                elif ki == kj and tj == ti + 1:  # horizontal strip edge D_hor
                    edges.add((i + 1, j + 1))
        return edges

    E_102 = base_graph_for_perm_222((1, 0, 2))
    E_201 = base_graph_for_perm_222((2, 0, 1))
    diff_a = E_201 - E_102
    diff_b = E_102 - E_201
    assert diff_a == {(4, 6)} and diff_b == {(2, 5)}, f"Got {diff_a}, {diff_b}"
    print(f"  (2,2,2) 1-indexed Bruhat non-inclusion: E(201)\\E(102)={diff_a}, E(102)\\E(201)={diff_b}. [PASS]\n")


# =============================================================================
# Finite-field exact linear algebra helpers (mod PRIME)
# =============================================================================

def modinv(a: int) -> int:
    return pow(a % PRIME, PRIME - 2, PRIME)


def rref_mod(rows: list[list[int]], ncols: int, total_cols: int | None = None) -> tuple[list[list[int]], list[int]]:
    """Return (reduced_nonzero_rows, pivot_cols) over F_PRIME, pivoting on 0..ncols-1
    while updating all columns 0..total_cols-1."""
    if total_cols is None:
        total_cols = ncols
    mat = [r[:] for r in rows]
    pivots: list[int] = []
    r_idx = 0
    nrows = len(mat)
    for col in range(ncols):
        piv = -1
        for i in range(r_idx, nrows):
            if mat[i][col] % PRIME != 0:
                piv = i
                break
        if piv == -1:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        inv_v = modinv(mat[r_idx][col])
        row_p = mat[r_idx]
        for j in range(col, total_cols):
            row_p[j] = (row_p[j] * inv_v) % PRIME
        for i in range(nrows):
            if i != r_idx and mat[i][col] != 0:
                f = mat[i][col]
                row_i = mat[i]
                for j in range(col, total_cols):
                    row_i[j] = (row_i[j] - f * row_p[j]) % PRIME
        pivots.append(col)
        r_idx += 1
        if r_idx == nrows:
            break
    return mat[:r_idx], pivots


def nullspace_mod(rows: list[list[int]], ncols: int) -> list[list[int]]:
    """Return basis vectors of {v in F_PRIME^ncols : A v = 0}."""
    rref, pivots = rref_mod(rows, ncols)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for r_i, pc in enumerate(pivots):
            if rref[r_i][fc]:
                vec[pc] = (-rref[r_i][fc]) % PRIME
        basis.append(vec)
    return basis


def span_basis_mod(vecs: list[list[int]], ncols: int) -> tuple[list[list[int]], list[int]]:
    if not vecs:
        return [], []
    return rref_mod(vecs, ncols)


def monomials_of_deg(n: int, d: int) -> list[tuple[int, ...]]:
    """All exponent tuples (e_0, ..., e_{n-1}) summing to d."""
    if n == 1:
        return [(d,)]
    out = []
    for e0 in range(d, -1, -1):
        for rest in monomials_of_deg(n - 1, d - e0):
            out.append((e0,) + rest)
    return out


def compute_gkm_space(n: int, edges: list[tuple[int, int]], d: int) -> tuple[list[list[int]], list[tuple[int, ...]], list[tuple[int, ...]]]:
    """Compute exact F_PRIME basis of M(H)_d inside S_d^{n!} (edges are 1-indexed pairs i<j)."""
    perms = list(itertools.permutations(range(n)))
    pidx = {p: idx for idx, p in enumerate(perms)}
    mons = monomials_of_deg(n, d)
    midx = {m: idx for idx, m in enumerate(mons)}
    n_mons = len(mons)
    ncols = len(perms) * n_mons

    # Constraint: for each edge (i, j) (0-indexed a < b) and each coset {w, w(a,b)},
    # g_w - g_{w(a,b)} vanishes when x_b = x_a.
    mons_sub = monomials_of_deg(n - 1, d)
    sub_idx = {m: idx for idx, m in enumerate(mons_sub)}

    # Build sparse rows then reduce incrementally via pivot table (super fast!)
    pivots: dict[int, dict[int, int]] = {}

    def add_sparse_row(row: dict[int, int]) -> None:
        while row:
            c = min(row)
            v = row[c] % PRIME
            if v == 0:
                del row[c]
                continue
            if c in pivots:
                prow = pivots[c]
                for pc, pv in prow.items():
                    nv = (row.get(pc, 0) - v * pv) % PRIME
                    if nv:
                        row[pc] = nv
                    elif pc in row:
                        del row[pc]
            else:
                inv_v = modinv(v)
                pivots[c] = {pc: (pv * inv_v) % PRIME for pc, pv in row.items()}
                return

    for (i1, j1) in edges:
        a, b = i1 - 1, j1 - 1
        # Map each n-var monomial to its (n-1)-var monomial under x_b -> x_a
        mon_to_sub = []
        for m in mons:
            mlist = list(m)
            mlist[a] += mlist[b]
            del mlist[b]
            mon_to_sub.append(sub_idx[tuple(mlist)])

        for w_idx, w in enumerate(perms):
            if w[a] > w[b]:
                continue  # handle each pair {w, w(a,b)} once
            w2 = list(w)
            w2[a], w2[b] = w2[b], w2[a]
            w2_idx = pidx[tuple(w2)]
            # Group by sub_monomial
            buckets: dict[int, list[int]] = defaultdict(list)
            for m_i, sm_i in enumerate(mon_to_sub):
                buckets[sm_i].append(m_i)
            for m_list in buckets.values():
                row: dict[int, int] = {}
                off1 = w_idx * n_mons
                off2 = w2_idx * n_mons
                for m_i in m_list:
                    row[off1 + m_i] = 1
                    row[off2 + m_i] = PRIME - 1
                add_sparse_row(row)

    # Back-substitute sparse pivots to extract nullspace basis
    piv_cols = sorted(pivots.keys(), reverse=True)
    for c in piv_cols:
        row = pivots[c]
        # eliminate higher pivot cols in row in ascending order (since higher pivots are already reduced)
        for c2 in sorted(k for k in row if k > c and k in pivots):
            f = row.get(c2, 0)
            if f:
                for k2, v2 in pivots[c2].items():
                    nv = (row.get(k2, 0) - f * v2) % PRIME
                    if nv:
                        row[k2] = nv
                    elif k2 in row:
                        del row[k2]

    piv_set = set(pivots.keys())
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for pc, prow in pivots.items():
            if fc in prow:
                vec[pc] = (-prow[fc]) % PRIME
        basis.append(vec)
    return basis, perms, mons


def graph_llt_schur(n: int, edges: list[tuple[int, int]]) -> dict[tuple[int, ...], dict[int, int]]:
    """Compute unicellular LLT_H(x; q) in Schur basis via Gessel fundamentals on S_n."""
    # For a graph H on [n], LLT_H(x; q) = sum_{kappa} q^{asc_H(kappa)} x^kappa
    # where asc_H(kappa) = |{(i < j) in E(H) : kappa(i) > kappa(j)}| (or < depending on convention).
    # Wait: check exact convention with Lemma 1 / Section 1!
    # In Section 1, boxes 1..n have shifted content c~_1 < ... < c~_n, and i attacks j (i < j)
    # when {i, j} in E(H), with inversion T(i) > T(j)!
    # Under standardization of T to permutation w in S_n (where w(i) is the standard value at vertex i):
    # inv(w) = |{(i < j) in E(H) : w(i) > w(j)}|,
    # and a descent of w is k in [n-1] such that pos(k+1) < pos(k), i.e., w^{-1}(k+1) < w^{-1}(k).
    fund: dict[frozenset[int], dict[int, int]] = {}
    for w in itertools.permutations(range(1, n + 1)):
        inv_cnt = sum(1 for (i, j) in edges if w[i - 1] > w[j - 1])
        inv_w = [0] * (n + 1)
        for pos, val in enumerate(w):
            inv_w[val] = pos
        des = frozenset(k for k in range(1, n) if inv_w[k + 1] < inv_w[k])
        fund[des] = poly_add(fund.get(des, {}), {inv_cnt: 1})
    return fundamental_to_schur(n, fund)


def trace_dagger_on_subspace(
    n: int,
    basis: list[list[int]],
    perms: list[tuple[int, ...]],
    n_mons: int,
    sigma: tuple[int, ...],
) -> int:
    """Compute exact trace (mod PRIME) of left dagger action (sigma^dagger g)_w = g_{sigma^{-1} w} on span(basis)."""
    if not basis:
        return 0
    k = len(basis)
    ncols = len(basis[0])
    # Compute RREF of basis to find pivot columns and coordinate extraction
    rref, pivs = rref_mod(basis, ncols)
    assert len(rref) == k
    # Inverse of sigma
    sig_inv = [0] * n
    for i, v in enumerate(sigma):
        sig_inv[v] = i
    pidx = {p: idx for idx, p in enumerate(perms)}
    # Precompute permutation on block indices: new block w receives old block sigma^{-1} o w
    block_src = []
    for w in perms:
        sw = tuple(sig_inv[x] for x in w)
        block_src.append(pidx[sw])

    # Because rref has 1 at pivs[r] and 0 at all other pivs[r'],
    # the (r, r) diagonal entry of sigma^dagger in the rref basis is simply (sigma^dagger(rref[r]))[pivs[r]]!
    tr = 0
    for r in range(k):
        pcol = pivs[r]
        w_idx = pcol // n_mons
        m_idx = pcol % n_mons
        src_w = block_src[w_idx]
        tr = (tr + rref[r][src_w * n_mons + m_idx]) % PRIME
    return tr


def char_to_schur(n: int, class_traces: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    """Convert S_n class function (by cycle type) to Schur (irrep) multiplicities."""
    # Hardcoded exact character tables for S_3 and S_4 (100% standard)
    if n == 3:
        # Cycle types: (1,1,1), (2,1), (3,)
        # Class sizes: 1, 3, 2
        ct_order = [(1, 1, 1), (2, 1), (3,)]
        sizes = [1, 3, 2]
        table = {
            (3,): [1, 1, 1],
            (2, 1): [2, 0, -1],
            (1, 1, 1): [1, -1, 1],
        }
    elif n == 4:
        ct_order = [(1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,)]
        sizes = [1, 6, 3, 8, 6]
        table = {
            (4,): [1, 1, 1, 1, 1],
            (3, 1): [3, 1, -1, 0, -1],
            (2, 2): [2, 0, 2, -1, 0],
            (2, 1, 1): [3, -1, -1, 0, 1],
            (1, 1, 1, 1): [1, -1, 1, 1, -1],
        }
    else:
        raise NotImplementedError
    order = math.factorial(n)
    out = {}
    for lam, row in table.items():
        s = sum(sizes[i] * row[i] * class_traces[ct_order[i]] for i in range(len(ct_order)))
        assert s % order == 0
        mult = s // order
        if mult != 0:
            out[lam] = mult
    return out


def signed_mod(x: int) -> int:
    x %= PRIME
    return x - PRIME if x > PRIME // 2 else x


def verify_part_c() -> None:
    print("=== (c) Direct GKM Linear Algebra (Theorem 2 + K_{1,3}, C_4 Obstructions) ===")

    # Representative permutations for each conjugacy class of S_3 and S_4
    reps = {
        3: {
            (1, 1, 1): (0, 1, 2),
            (2, 1): (1, 0, 2),
            (3,): (1, 2, 0),
        },
        4: {
            (1, 1, 1, 1): (0, 1, 2, 3),
            (2, 1, 1): (1, 0, 2, 3),
            (2, 2): (1, 0, 3, 2),
            (3, 1): (1, 2, 0, 3),
            (4,): (1, 2, 3, 0),
        },
    }

    graphs = [
        ("E_3", 3, [], True, [0, 0, 0, 0, 0]),
        ("K_2+K_1", 3, [(1, 2)], True, [0, 0, 0, 0, 0]),
        ("P_3", 3, [(1, 2), (2, 3)], True, [0, 0, 0, 0, 0]),
        ("K_3", 3, [(1, 2), (2, 3), (1, 3)], True, [0, 0, 0, 0, 0]),
        ("P_4", 4, [(1, 2), (2, 3), (3, 4)], True, [0, 0, 0, 0, 0]),
        ("Paw", 4, [(1, 2), (1, 3), (2, 3), (3, 4)], True, [0, 0, 0, 0, 0]),
        ("Diamond", 4, [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)], True, [0, 0, 0, 0, 0]),
        ("K_{1,3}", 4, [(1, 2), (1, 3), (1, 4)], False, [0, 0, 0, -2, -8]),
        ("C_4", 4, [(1, 2), (2, 3), (3, 4), (1, 4)], False, [0, 0, 0, -3, -15]),
    ]

    for name, n, edges, is_uig, exp_diff in graphs:
        max_d = 4
        bases: list[list[list[int]]] = []
        mons_by_d: list[list[tuple[int, ...]]] = []
        perms: list[tuple[int, ...]] = []
        for d in range(max_d + 1):
            b, perms, mons = compute_gkm_space(n, edges, d)
            bases.append(b)
            mons_by_d.append(mons)

        # Compute (m_S M)_d and quotient character
        m_dims = [len(b) for b in bases]
        q_dims = []
        ch_quot: dict[tuple[int, ...], dict[int, int]] = {}
        for d in range(max_d + 1):
            mons_d = mons_by_d[d]
            midx_d = {m: idx for idx, m in enumerate(mons_d)}
            n_mons_d = len(mons_d)
            ncols_d = len(perms) * n_mons_d
            if d == 0:
                sub_basis: list[list[int]] = []
            else:
                mons_prev = mons_by_d[d - 1]
                n_mons_prev = len(mons_prev)
                prod_vecs = []
                for v_var in range(n):
                    # map prev monomial index -> cur monomial index after multiplying by x_{v_var}
                    m_map = []
                    for m in mons_prev:
                        ml = list(m)
                        ml[v_var] += 1
                        m_map.append(midx_d[tuple(ml)])
                    for vec in bases[d - 1]:
                        nv = [0] * ncols_d
                        for w_i in range(len(perms)):
                            src_off = w_i * n_mons_prev
                            dst_off = w_i * n_mons_d
                            for mi, dmi in enumerate(m_map):
                                val = vec[src_off + mi]
                                if val:
                                    nv[dst_off + dmi] = val
                        prod_vecs.append(nv)
                sub_basis, _ = span_basis_mod(prod_vecs, ncols_d)
            q_dims.append(len(bases[d]) - len(sub_basis))

            # Exact S_n character of M_d / (m_S M)_d
            tr_quot = {}
            for ct, sig in reps[n].items():
                t_full = trace_dagger_on_subspace(n, bases[d], perms, n_mons_d, sig)
                t_sub = trace_dagger_on_subspace(n, sub_basis, perms, n_mons_d, sig)
                tr_quot[ct] = signed_mod(t_full - t_sub)
            schur_d = char_to_schur(n, tr_quot)
            for lam, mult in schur_d.items():
                ch_quot[lam] = poly_add(ch_quot.get(lam, {}), {d: mult})

        # Compute Nakayama free-module benchmark E = (1-q)^{-n} * Hilb(M / m_S M)
        exp_free_dims = [
            sum(q_dims[k] * math.comb(n - 1 + d - k, n - 1) for k in range(d + 1))
            for d in range(max_d + 1)
        ]
        h_diff = [m_dims[d] - exp_free_dims[d] for d in range(max_d + 1)]
        assert h_diff == exp_diff, f"{name}: expected diff {exp_diff}, got {h_diff}"

        if is_uig:
            # Verify exact ch_q(M/m_S M) == LLT_H in degrees <= max_d (note Diamond has 1 dim in deg 5)
            llt_h = graph_llt_schur(n, edges)
            llt_trunc = {
                lam: poly_clean({k: v for k, v in p.items() if k <= max_d})
                for lam, p in llt_h.items()
            }
            llt_trunc = {lam: p for lam, p in llt_trunc.items() if p}
            assert ch_quot == llt_trunc, f"{name}: char mismatch!\n  got: {ch_quot}\n  exp: {llt_trunc}"
            print(f"  {name:8s} (n={n}): dim M={m_dims}, dim(M/mM)={q_dims}, diff={h_diff}, ch_q == LLT_H EXACT")
        else:
            # Also verify exact degree-3 S_4 syzygy character ch(M_3) - ch((S * M/mM)_3)
            tr_m3 = {ct: signed_mod(trace_dagger_on_subspace(n, bases[3], perms, len(mons_by_d[3]), sig))
                     for ct, sig in reps[n].items()}
            ch_m3 = char_to_schur(n, tr_m3)
            ch_e3: dict[tuple[int, ...], int] = {}
            for lam, poly in ch_quot.items():
                for k, mult in poly.items():
                    if k <= 3:
                        ch_e3[lam] = ch_e3.get(lam, 0) + mult * math.comb(n - 1 + 3 - k, n - 1)
            syz3 = {lam: ch_m3.get(lam, 0) - ch_e3.get(lam, 0)
                    for lam in set(ch_m3) | set(ch_e3)
                    if ch_m3.get(lam, 0) - ch_e3.get(lam, 0) != 0}
            exp_syz3 = {(2, 2): -1} if name == "K_{1,3}" else {(3, 1): -1}
            assert syz3 == exp_syz3, f"{name}: syz3={syz3} != {exp_syz3}"
            print(f"  {name:8s} (n={n}): dim M={m_dims}, dim(M/mM)={q_dims}, diff={h_diff}, deg-3 syz={syz3} EXACT")
    print("  All 7 unit interval graphs + K_{1,3} (-2) and C_4 (-3) verified. [PASS]\n")


# =============================================================================
# PART (d): Lemma 3.3 homotopy, Prop. 3.6, Lemma 3.7 G_a divisibility, Thm 4
# =============================================================================

def verify_lemma_3_3() -> None:
    print("  [D1] Lemma 3.3 one-formula prism-and-cone homotopy (r = 2, 3, 4)...")
    for r in (2, 3, 4):
        raw_parts = set_partitions(list(range(1, r + 1)))
        # Canonicalize each partition as sorted tuple of sorted tuples
        parts = sorted(
            tuple(sorted(tuple(sorted(b)) for b in p))
            for p in raw_parts
        )
        top = (tuple(range(1, r + 1)),)

        def refines(p1: tuple[tuple[int, ...], ...], p2: tuple[tuple[int, ...], ...]) -> bool:
            s2 = [set(b) for b in p2]
            return all(any(set(b1).issubset(b2) for b2 in s2) for b1 in p1)

        def meet(p1: tuple[tuple[int, ...], ...], p2: tuple[tuple[int, ...], ...]) -> tuple[tuple[int, ...], ...]:
            blocks = []
            for b1 in p1:
                s1 = set(b1)
                for b2 in p2:
                    inter = tuple(sorted(s1.intersection(b2)))
                    if inter:
                        blocks.append(inter)
            return tuple(sorted(blocks))

        # Enumerate all strictly decreasing chains starting at top
        chains_by_p: list[list[tuple]] = [[(top,)]]
        for p in range(1, r):
            nxt = []
            for ch in chains_by_p[-1]:
                last = ch[-1]
                for cand in parts:
                    if cand != last and refines(cand, last):
                        nxt.append(ch + (cand,))
            chains_by_p.append(nxt)

        # Test EVERY tau < top with nontrivial rational scaling factors phi_pi
        phi_scale = {pi: Fraction(idx + 2, idx + 1) for idx, pi in enumerate(parts)}
        taus = [pi for pi in parts if pi != top]
        checked_chains = 0
        for tau in taus:
            # Functor F(pi) = Q with iota_{sigma, pi} = phi_pi / phi_sigma (strictly functorial,
            # nontrivial isomorphisms phi_{pi, c(pi)} = phi_{c(pi)} / phi_pi)
            def iota(sig, pi) -> Fraction:
                return phi_scale[pi] / phi_scale[sig]

            def phi_inv(pi) -> Fraction:
                return phi_scale[pi] / phi_scale[meet(pi, tau)]

            def apply_d(p: int, g: dict[tuple, Fraction]) -> dict[tuple, Fraction]:
                if p + 1 >= r:
                    return {}
                out: dict[tuple, Fraction] = {}
                for ch in chains_by_p[p + 1]:
                    val = Fraction(0)
                    for j in range(1, p + 1):
                        sub = ch[:j] + ch[j + 1:]
                        val += ((-1) ** j) * g.get(sub, Fraction(0))
                    val += ((-1) ** (p + 1)) * iota(ch[p], ch[p + 1]) * g.get(ch[:-1], Fraction(0))
                    if val != 0:
                        out[ch] = val
                return out

            def apply_h(p: int, g: dict[tuple, Fraction]) -> dict[tuple, Fraction]:
                if p <= 0 or p >= r:
                    return {}
                out: dict[tuple, Fraction] = {}
                for alpha in chains_by_p[p - 1]:
                    val = Fraction(0)
                    for j in range(p):
                        beta = alpha[:j + 1] + tuple(meet(alpha[t], tau) for t in range(j, p))
                        # strictly decreasing check
                        if all(beta[t] != beta[t + 1] for t in range(len(beta) - 1)):
                            val += ((-1) ** (j + 1)) * phi_inv(alpha[-1]) * g.get(beta, Fraction(0))
                    if val != 0:
                        out[alpha] = val
                return out

            for p in range(r):
                for ch in chains_by_p[p]:
                    g = {ch: Fraction(1)}
                    # Check d^2 = 0
                    dg = apply_d(p, g)
                    ddg = apply_d(p + 1, dg)
                    assert ddg == {}, f"d^2 != 0 at r={r}, tau={tau}, ch={ch}"
                    # Check (dh + hd)(g) = g
                    hdg = apply_h(p + 1, dg)
                    dhg = apply_d(p - 1, apply_h(p, g)) if p > 0 else {}
                    comb: dict[tuple, Fraction] = dict(hdg)
                    for k2, v2 in dhg.items():
                        comb[k2] = comb.get(k2, Fraction(0)) + v2
                    comb = {k2: v2 for k2, v2 in comb.items() if v2 != 0}
                    assert comb == g, f"dh+hd != id at r={r}, tau={tau}, ch={ch}: got {comb}"
                    checked_chains += 1
        print(f"       r={r}: {len(taus)} partitions tau < 1_hat, {checked_chains} basis chains: d^2=0 & dh+hd=id EXACT")


def ribbon_graph_data(shapes: list[list[tuple[int, int]]], shifts: list[int] | None = None):
    """For an l-tuple of connected ribbons, return (n, box_shape, E0, D_vert, D_hor)."""
    ell = len(shapes)
    if shifts is None:
        shifts = [0] * ell
    boxes = []
    for k, cells in enumerate(shapes):
        sk = shifts[k]
        for (x, y) in cells:
            ctilde = ell * (x - y + sk) + k
            boxes.append((ctilde, k, (x, y)))
    boxes.sort()
    n = len(boxes)
    # Verify pairwise distinct shifted contents
    assert len({b[0] for b in boxes}) == n
    box_shape = [b[1] for b in boxes]
    E0 = []
    D_vert = []
    D_hor = []
    for i in range(n):
        ci, ki, (xi, yi) = boxes[i]
        for j in range(i + 1, n):
            cj, kj, (xj, yj) = boxes[j]
            if 0 < cj - ci < ell:
                E0.append((i + 1, j + 1))
            elif ki == kj and cj - ci == ell:
                if xi == xj and yi == yj + 1:
                    D_vert.append((i + 1, j + 1))
                elif xj == xi + 1 and yj == yi:
                    D_hor.append((i + 1, j + 1))
    return n, box_shape, E0, D_vert, D_hor


def build_V_and_check_K(
    n: int,
    E0: list[tuple[int, int]],
    D_vert: list[tuple[int, int]],
    D_hor: list[tuple[int, int]],
    max_d: int,
    check_exactness: bool = True,
):
    """Build mixed-hypercube K_bullet(nu) and quotient V(nu) = H_0(K_bullet) in degrees 0..max_d.
    Returns (V_ambient_bases, V_rel_bases, perms, mons_by_d)."""
    perms = list(itertools.permutations(range(n)))
    mons_by_d = [monomials_of_deg(n, d) for d in range(max_d + 1)]
    base_edges = sorted(set(E0) | set(D_hor))

    # Cache M(H)_d for needed subsets
    M_cache: dict[tuple[tuple[int, int], ...], list[list[list[int]]]] = {}

    def get_M(edges_set: set[tuple[int, int]]) -> list[list[list[int]]]:
        key = tuple(sorted(edges_set))
        if key not in M_cache:
            M_cache[key] = [compute_gkm_space(n, list(key), d)[0] for d in range(max_d + 1)]
        return M_cache[key]

    def mul_by_x_diff(vecs: list[list[int]], i1: int, j1: int, d_src: int) -> list[list[int]]:
        """Multiply each vector in S_{d_src}^{n!} by (x_{i1} - x_{j1}) into S_{d_src+1}^{n!}."""
        if not vecs:
            return []
        mons_src = mons_by_d[d_src]
        mons_dst = mons_by_d[d_src + 1]
        midx_dst = {m: idx for idx, m in enumerate(mons_dst)}
        n_src = len(mons_src)
        n_dst = len(mons_dst)
        ncols_dst = len(perms) * n_dst
        a, b = i1 - 1, j1 - 1
        map_a = []
        map_b = []
        for m in mons_src:
            ma = list(m)
            ma[a] += 1
            map_a.append(midx_dst[tuple(ma)])
            mb = list(m)
            mb[b] += 1
            map_b.append(midx_dst[tuple(mb)])
        out = []
        for vec in vecs:
            nv = [0] * ncols_dst
            for w_i in range(len(perms)):
                so = w_i * n_src
                do = w_i * n_dst
                for mi in range(n_src):
                    v = vec[so + mi]
                    if v:
                        nv[do + map_a[mi]] = (nv[do + map_a[mi]] + v) % PRIME
                        nv[do + map_b[mi]] = (nv[do + map_b[mi]] - v) % PRIME
            out.append(nv)
        return out

    M_base = get_M(set(base_edges))
    rel_bases: list[list[list[int]]] = []
    for d in range(max_d + 1):
        ncols_d = len(perms) * len(mons_by_d[d])
        rel_vecs: list[list[int]] = []
        for e in D_vert:
            rel_vecs.extend(get_M(set(base_edges) | {e})[d])
        if d >= 1:
            for e in D_hor:
                sub_M = get_M(set(base_edges) - {e})[d - 1]
                rel_vecs.extend(mul_by_x_diff(sub_M, e[0], e[1], d - 1))
        rb, _ = span_basis_mod(rel_vecs, ncols_d)
        rel_bases.append(rb)

    if check_exactness:
        D_all = [("V", e) for e in D_vert] + [("H", e) for e in D_hor]
        dim_D = len(D_all)
        for d in range(max_d + 1):
            # Build K_p at degree d for p = 0..dim_D
            # Each vertex S = (A, B) has basis of M(H_S)_{d - |B|}
            vertex_bases: dict[int, list[list[int]]] = {}
            vertex_info: dict[int, tuple[set[tuple[int, int]], int]] = {}
            by_p: list[list[int]] = [[] for _ in range(dim_D + 1)]
            for mask in range(1 << dim_D):
                A = set()
                B = set()
                for bit, (kind, e) in enumerate(D_all):
                    if (mask >> bit) & 1:
                        if kind == "V":
                            A.add(e)
                        else:
                            B.add(e)
                p = len(A) + len(B)
                by_p[p].append(mask)
                H_s = (set(E0) | A | (set(D_hor) - B))
                deg_s = d - len(B)
                vertex_info[mask] = (H_s, deg_s)
                raw_b = get_M(H_s)[deg_s] if deg_s >= 0 else []
                if raw_b:
                    rr_b, _ = rref_mod(raw_b, len(raw_b[0]))
                    vertex_bases[mask] = rr_b
                else:
                    vertex_bases[mask] = []

            # Build matrices for partial_p: K_p -> K_{p-1}
            dims_p = [sum(len(vertex_bases[m]) for m in by_p[p]) for p in range(dim_D + 1)]
            ranks_p = [0] * (dim_D + 1)
            prev_mat = None
            for p in range(1, dim_D + 1):
                if dims_p[p] == 0 or dims_p[p - 1] == 0:
                    ranks_p[p] = 0
                    prev_mat = None
                    continue
                # Map each target mask in by_p[p-1] to RREF coordinates
                tgt_rref = {}
                tgt_pivs = {}
                tgt_off = {}
                cur_off = 0
                for m_t in by_p[p - 1]:
                    bt = vertex_bases[m_t]
                    tgt_off[m_t] = cur_off
                    cur_off += len(bt)
                    if bt:
                        rr, pv = rref_mod(bt, len(bt[0]))
                        tgt_rref[m_t] = rr
                        tgt_pivs[m_t] = pv
                cols_mat = []
                for m_s in by_p[p]:
                    bs = vertex_bases[m_s]
                    if not bs:
                        continue
                    _, deg_s = vertex_info[m_s]
                    bits_on = [bit for bit in range(dim_D) if (m_s >> bit) & 1]
                    for v_idx, vec in enumerate(bs):
                        col = [0] * dims_p[p - 1]
                        for pos_bit, bit in enumerate(bits_on):
                            sgn = -1 if pos_bit % 2 else 1
                            m_t = m_s ^ (1 << bit)
                            if not vertex_bases[m_t]:
                                continue
                            kind, e = D_all[bit]
                            img_vec = vec if kind == "V" else mul_by_x_diff([vec], e[0], e[1], deg_s)[0]
                            pvs = tgt_pivs[m_t]
                            off = tgt_off[m_t]
                            for r_i, pc in enumerate(pvs):
                                if img_vec[pc]:
                                    col[off + r_i] = (col[off + r_i] + sgn * img_vec[pc]) % PRIME
                        cols_mat.append(col)
                # Compute rank of cols_mat (transposed -> rows are columns of partial_p)
                rr_c, _ = rref_mod(cols_mat, dims_p[p - 1])
                ranks_p[p] = len(rr_c)
                # Check partial_{p-1} o partial_p == 0 implicitly via exactness & explicit check below
                if prev_mat is not None:
                    # prev_mat has rows = columns of partial_{p-1}, length = dims_p[p-2]
                    # Check every col in cols_mat maps to 0 under prev_mat
                    for col in cols_mat:
                        for j in range(len(prev_mat[0])):
                            s_val = 0
                            for i_r, c_val in enumerate(col):
                                if c_val:
                                    s_val = (s_val + c_val * prev_mat[i_r][j]) % PRIME
                            assert s_val == 0, f"partial^2 != 0 at p={p}, d={d}"
                prev_mat = cols_mat

            # Exactness at p >= 1: dim K_p = rank(partial_p) + rank(partial_{p+1})
            for p in range(1, dim_D + 1):
                r_next = ranks_p[p + 1] if p + 1 <= dim_D else 0
                assert dims_p[p] == ranks_p[p] + r_next, (
                    f"H_{p}(K_bullet) != 0 at deg {d}: dim={dims_p[p]}, r_p={ranks_p[p]}, r_next={r_next}"
                )

    return M_base, rel_bases, perms, mons_by_d


def verify_part_d() -> None:
    print("=== (d) Homotopy, Mixed Hypercube, G_a Divisibility & Theorem 4 Complexes ===")
    verify_lemma_3_3()

    # [D2] Proposition 3.6 mixed-hypercube exactness across representative ribbon tuples
    print("  [D2] Proposition 3.6 mixed-hypercube exactness H_{p>=1}(K_bullet) = 0...")
    prop36_cases = [
        ("((1,1),)", [skew_cells((1, 1))], 3),
        ("((2,),)", [skew_cells((2,))], 3),
        ("((2,1),)", [skew_cells((2, 1))], 3),
        ("((2,2)/(1),)", [skew_cells((2, 2), (1,))], 3),
        ("((1,1),(1,1))", [skew_cells((1, 1)), skew_cells((1, 1))], 2),
        ("((2,),(1,1))", [skew_cells((2,)), skew_cells((1, 1))], 2),
        ("((1,),(1,),(1,1))", [skew_cells((1,)), skew_cells((1,)), skew_cells((1, 1))], 2),
    ]
    for label, shapes, max_d in prop36_cases:
        n, _, E0, Dv, Dh = ribbon_graph_data(shapes)
        M_base, rel_bases, _, _ = build_V_and_check_K(n, E0, Dv, Dh, max_d, check_exactness=True)
        v_dims = [len(M_base[d]) - len(rel_bases[d]) for d in range(max_d + 1)]
        # Expected Hilbert series: (1-q)^{-ell} * LLT(nu)(1^n; q)
        s_exp, _ = llt_schur(shapes, cospin=False)
        # Evaluate s_lambda(1^n) = f^lambda? No, we want dim of S_n-module = sum_lam f^lam * [s_lam]
        # Wait: ch_q(V) = sum_lam [s_lam] s_lam, and dim of Specht module S^lam is f^lam = |SYT(lam)|.
        # Equivalently, dim of zero-fiber at deg k = #{T in SYT(nu) : inv(T) = k}!
        att = attacking_pairs(shapes)
        syts = enum_syt_tuple(shapes)
        llt_dim: dict[int, int] = {}
        for T in syts:
            iv = sum(1 for u, v in att if T[u] > T[v])
            llt_dim[iv] = llt_dim.get(iv, 0) + 1
        ell = len(shapes)
        exp_dims = [
            sum(llt_dim.get(k, 0) * math.comb(ell - 1 + d - k, ell - 1) for k in range(d + 1))
            for d in range(max_d + 1)
        ]
        assert v_dims == exp_dims, f"{label}: V dims {v_dims} != expected {exp_dims}"
        print(f"       {label:20s}: H_{{>=1}}=0, dim V_{{0..{max_d}}}={v_dims} EXACT")

    # [D3] Lemma 3.7 G_a-translation divisibility by (w_1 - w_2)^{m(nu^1, nu^2)}
    print("  [D3] Lemma 3.7 G_a-translation divisibility (including m=2 at n=5)...")

    def check_two_ribbon_div(label: str, s1: list[tuple[int, int]], s2: list[tuple[int, int]], deg_check: int) -> None:
        shapes = [s1, s2]
        n, box_shape, E0, Dv, Dh = ribbon_graph_data(shapes)
        _, m_val = llt_schur(shapes, cospin=True)
        # Pick representative vertex v1 in ribbon 0 and v2 in ribbon 1
        v1 = box_shape.index(0) + 1
        v2 = box_shape.index(1) + 1
        M_top, rel_top, perms, mons_by_d = build_V_and_check_K(n, E0, Dv, Dh, deg_check, check_exactness=False)
        M_dis, rel_dis, _, _ = build_V_and_check_K(n, [], Dv, Dh, deg_check, check_exactness=False)

        # Check every vector in M_top[deg_check] lies in (x_{v1}-x_{v2})^m * M_dis[deg_check - m] + rel_dis[deg_check]
        def mul_power(vecs: list[list[int]], pwr: int, d0: int) -> list[list[int]]:
            cur = vecs
            for step in range(pwr):
                ms = mons_by_d[d0 + step]
                md = mons_by_d[d0 + step + 1]
                midx = {m: idx for idx, m in enumerate(md)}
                a, b = v1 - 1, v2 - 1
                ma_map = []
                mb_map = []
                for m in ms:
                    ml = list(m)
                    ml[a] += 1
                    ma_map.append(midx[tuple(ml)])
                    ml2 = list(m)
                    ml2[b] += 1
                    mb_map.append(midx[tuple(ml2)])
                nxt = []
                ns, nd = len(ms), len(md)
                nc = len(perms) * nd
                for vec in cur:
                    nv = [0] * nc
                    for wi in range(len(perms)):
                        so, do = wi * ns, wi * nd
                        for mi in range(ns):
                            val = vec[so + mi]
                            if val:
                                nv[do + ma_map[mi]] = (nv[do + ma_map[mi]] + val) % PRIME
                                nv[do + mb_map[mi]] = (nv[do + mb_map[mi]] - val) % PRIME
                    nxt.append(nv)
                cur = nxt
            return cur

        ncols_d = len(perms) * len(mons_by_d[deg_check])
        scaled_dis = mul_power(M_dis[deg_check - m_val], m_val, deg_check - m_val)
        target_basis, _ = span_basis_mod(scaled_dis + rel_dis[deg_check], ncols_d)
        comb_basis, _ = span_basis_mod(target_basis + M_top[deg_check], ncols_d)
        assert len(comb_basis) == len(target_basis), f"{label}: divisibility failed!"
        dim_top = len(M_top[deg_check]) - len(rel_top[deg_check])
        dim_dis0 = len(M_dis[0]) - len(rel_dis[0])
        print(f"       {label:20s}: m={m_val}, deg={deg_check}, dim V_top={dim_top}, dim V_dis(0)={dim_dis0}: div EXACT")

    check_two_ribbon_div("((1,1),(1,1))", skew_cells((1, 1)), skew_cells((1, 1)), 2)
    check_two_ribbon_div("((2,),(1,1))", skew_cells((2,)), skew_cells((1, 1)), 2)
    check_two_ribbon_div("((2,2)/(1),(1,))", skew_cells((2, 2), (1,)), skew_cells((1,)), 2)
    check_two_ribbon_div("((1,1),(1,1,1))", skew_cells((1, 1)), skew_cells((1, 1, 1)), 2)

    # [D4] Theorem 4 explicit rescaled complexes C_tilde^bullet(nu, f) over R + S_4 Frobenius character
    print("  [D4] Theorem 4 rescaled complexes over R & exact S_4 Frobenius character...")

    def check_thm4_complex(
        label: str,
        shapes: list[list[tuple[int, int]]],
        coloring: list[int],
        max_d: int,
        check_s4_char: bool = False,
    ) -> None:
        r = max(coloring)
        ell = len(shapes)
        n, box_shape, E0_all, Dv, Dh = ribbon_graph_data(shapes)
        perms = list(itertools.permutations(range(n)))
        mons_by_d = [monomials_of_deg(n, d) for d in range(max_d + 3)]  # extra headroom for e_pi shifts

        # Pairwise m(nu^a, nu^b)
        m_pair: dict[tuple[int, int], int] = {}
        for a in range(ell):
            for b in range(a + 1, ell):
                _, mab = llt_schur([shapes[a], shapes[b]], cospin=True)
                m_pair[(a, b)] = mab

        # Representative vertex per ribbon
        rep_v = [box_shape.index(k) + 1 for k in range(ell)]

        # Set partitions of [r]
        pi_list = sorted(
            tuple(sorted(tuple(sorted(b)) for b in p))
            for p in set_partitions(list(range(1, r + 1)))
        )
        top = (tuple(range(1, r + 1)),)

        def same_block(pi, c1: int, c2: int) -> bool:
            return any(c1 in b and c2 in b for b in pi)

        def refines(p1, p2) -> bool:
            s2 = [set(b) for b in p2]
            return all(any(set(b1).issubset(b2) for b2 in s2) for b1 in p1)

        e_pi: dict[tuple, int] = {}
        for pi in pi_list:
            e_pi[pi] = sum(
                m_pair[(a, b)]
                for a in range(ell)
                for b in range(a + 1, ell)
                if same_block(pi, coloring[a], coloring[b])
            )

        # Build V(nu_pi) and base-change modulo ker(S_nu -> R):
        # ker(S_nu -> R) is generated by (w_a - w_b) for f(a) = f(b), plus sum_{c=1}^r z_c = 0.
        # In S = C[x_1..x_n], this adds linear relations:
        #   - x_{rep_v[a]} - x_{rep_v[b]} whenever f(a) == f(b)
        #   - sum_{c=1}^r x_{rep_color[c]} = 0
        rep_color = {}
        for a in range(ell):
            if coloring[a] not in rep_color:
                rep_color[coloring[a]] = rep_v[a]

        def mul_linform(vecs: list[list[int]], coeffs: list[tuple[int, int]], d_src: int) -> list[list[int]]:
            """Multiply vectors in S_{d_src}^{n!} by sum (coef * x_{v1})."""
            if not vecs:
                return []
            ms = mons_by_d[d_src]
            md = mons_by_d[d_src + 1]
            midx = {m: idx for idx, m in enumerate(md)}
            ns, nd = len(ms), len(md)
            nc = len(perms) * nd
            maps = []
            for v1, cf in coeffs:
                a = v1 - 1
                m_map = []
                for m in ms:
                    ml = list(m)
                    ml[a] += 1
                    m_map.append(midx[tuple(ml)])
                maps.append((m_map, cf % PRIME))
            out = []
            for vec in vecs:
                nv = [0] * nc
                for wi in range(len(perms)):
                    so, do = wi * ns, wi * nd
                    for mi in range(ns):
                        val = vec[so + mi]
                        if val:
                            for m_map, cf in maps:
                                nv[do + m_map[mi]] = (nv[do + m_map[mi]] + val * cf) % PRIME
                out.append(nv)
            return out

        R_rel_forms: list[list[tuple[int, int]]] = []
        for a in range(ell):
            c = coloring[a]
            if rep_v[a] != rep_color[c]:
                R_rel_forms.append([(rep_v[a], 1), (rep_color[c], -1)])
        R_rel_forms.append([(rep_color[c], 1) for c in range(1, r + 1)])

        # For each pi, compute V(nu_pi) over S_nu up to degree max_d + e_pi[pi]
        # and V_tilde_pi = V(nu_pi)(+e_pi) tensor_{S_nu} R in degrees 0..max_d.
        V_M = {}
        V_rel = {}
        Vtilde_basis = {}  # pi -> list (by deg d=0..max_d) of quotient reps in S_{d+e_pi}^{n!}
        Vtilde_rel = {}    # pi -> list (by deg d=0..max_d) of RREF rels in S_{d+e_pi}^{n!}
        for pi in pi_list:
            E0_pi = [
                (i, j)
                for (i, j) in E0_all
                if same_block(pi, coloring[box_shape[i - 1]], coloring[box_shape[j - 1]])
            ]
            lim_d = max_d + e_pi[top]
            M_b, r_b, _, _ = build_V_and_check_K(n, E0_pi, Dv, Dh, lim_d, check_exactness=False)
            V_M[pi] = M_b
            V_rel[pi] = r_b

            vt_b = []
            vt_r = []
            for d in range(max_d + 1):
                raw_d = d + e_pi[pi]
                ncols = len(perms) * len(mons_by_d[raw_d])
                all_rels = list(r_b[raw_d])
                if raw_d >= 1:
                    for lf in R_rel_forms:
                        all_rels.extend(mul_linform(M_b[raw_d - 1], lf, raw_d - 1))
                rr_rel, piv_rel = span_basis_mod(all_rels, ncols)
                # Extract quotient basis vectors from M_b[raw_d] modulo rr_rel
                q_reps = []
                aug_rows = [row[:] for row in rr_rel]
                aug_pivs = list(piv_rel)
                for vec in M_b[raw_d]:
                    v = vec[:]
                    for row, pc in zip(aug_rows, aug_pivs):
                        if v[pc]:
                            f = v[pc]
                            for j in range(pc, ncols):
                                v[j] = (v[j] - f * row[j]) % PRIME
                    nz = next((j for j in range(ncols) if v[j]), -1)
                    if nz != -1:
                        q_reps.append(vec[:])
                        inv_v = modinv(v[nz])
                        v = [(x * inv_v) % PRIME for x in v]
                        aug_rows.append(v)
                        aug_pivs.append(nz)
                vt_b.append(q_reps)
                vt_r.append((rr_rel, piv_rel))
            Vtilde_basis[pi] = vt_b
            Vtilde_rel[pi] = vt_r

        # Compute exact transition matrices iota_tilde_{sig, pi} at each degree d in 0..max_d
        # Solve: P_{sig, pi}(w) * y === vec (mod V_rel[pi][raw_d_sig]) for y in M(pi)[raw_d_pi],
        # then project y into Vtilde_basis[pi][d]!
        # Because V(nu_pi) is free over S_nu, y mod V_rel[pi] is UNIQUE!
        def mul_P_univ(vecs: list[list[int]], sig, pi, d_src: int) -> list[list[int]]:
            cur = vecs
            cur_d = d_src
            for a in range(ell):
                for b in range(a + 1, ell):
                    if same_block(sig, coloring[a], coloring[b]) and not same_block(pi, coloring[a], coloring[b]):
                        for _ in range(m_pair[(a, b)]):
                            cur = mul_linform(cur, [(rep_v[a], 1), (rep_v[b], -1)], cur_d)
                            cur_d += 1
            return cur

        trans_mat: dict[tuple[int, tuple, tuple], list[list[int]]] = {}
        for d in range(max_d + 1):
            for sig in pi_list:
                for pi in pi_list:
                    if sig == pi or not refines(pi, sig):
                        continue
                    src_vecs = Vtilde_basis[sig][d]
                    tgt_vecs = Vtilde_basis[pi][d]
                    if not src_vecs or not tgt_vecs:
                        trans_mat[(d, sig, pi)] = [[0] * len(tgt_vecs) for _ in range(len(src_vecs))]
                        continue
                    raw_d_sig = d + e_pi[sig]
                    raw_d_pi = d + e_pi[pi]
                    ncols_sig = len(perms) * len(mons_by_d[raw_d_sig])
                    ncols_pi = len(perms) * len(mons_by_d[raw_d_pi])

                    # Build basis of V(nu_pi)_{raw_d_pi} modulo V_rel[pi][raw_d_pi]
                    rel_pi_rr, rel_pi_pivs = span_basis_mod(V_rel[pi][raw_d_pi], ncols_pi)
                    vpi_reps = []
                    aug_r = [row[:] for row in rel_pi_rr]
                    aug_p = list(rel_pi_pivs)
                    for vec in V_M[pi][raw_d_pi]:
                        v = vec[:]
                        for row, pc in zip(aug_r, aug_p):
                            if v[pc]:
                                f = v[pc]
                                for j in range(pc, ncols_pi):
                                    v[j] = (v[j] - f * row[j]) % PRIME
                        nz = next((j for j in range(ncols_pi) if v[j]), -1)
                        if nz != -1:
                            vpi_reps.append(vec[:])
                            inv_v = modinv(v[nz])
                            v = [(x * inv_v) % PRIME for x in v]
                            aug_r.append(v)
                            aug_p.append(nz)

                    # Image of vpi_reps under P_{sig, pi}(w) modulo V_rel[pi][raw_d_sig]
                    scaled_reps = mul_P_univ(vpi_reps, sig, pi, raw_d_pi)
                    rel_sig_rr, rel_sig_pivs = span_basis_mod(V_rel[pi][raw_d_sig], ncols_sig)

                    def reduce_mod(vec: list[int], rr: list[list[int]], pivs: list[int], nc: int) -> list[int]:
                        v = vec[:]
                        for row, pc in zip(rr, pivs):
                            if v[pc]:
                                f = v[pc]
                                for j in range(pc, nc):
                                    v[j] = (v[j] - f * row[j]) % PRIME
                        return v

                    red_scaled = [reduce_mod(v, rel_sig_rr, rel_sig_pivs, ncols_sig) for v in scaled_reps]
                    # Linear system: sum_j c_j * red_scaled[j] = red_src (unique solution c_j!)
                    # Find pivot columns of red_scaled (each vector is a column; transpose)
                    # Build augmented matrix with columns = red_scaled + red_srcs
                    red_srcs = [reduce_mod(v, rel_sig_rr, rel_sig_pivs, ncols_sig) for v in src_vecs]
                    # Solve by row-reducing the transposed matrix? Easier: find pivot coordinates of red_scaled!
                    k_rep = len(red_scaled)
                    # Row-reduce matrix where rows = active coordinates, or simply RREF on rows = red_scaled with identity tracking!
                    # Track transformation matrix T such that T * red_scaled = RREF(red_scaled)
                    aug_sys = [red_scaled[j] + [1 if j == i else 0 for i in range(k_rep)] for j in range(k_rep)]
                    rr_sys, piv_sys = rref_mod(aug_sys, ncols_sig, ncols_sig + k_rep)
                    assert len(piv_sys) == k_rep, "Multiplication by P_univ was not injective!"
                    # For any target vector u in span(red_scaled):
                    # subtract u[piv_sys[r]] * rr_sys[r][:ncols_sig] -> must become 0, and coeffs are -sum u[piv_sys[r]] * rr_sys[r][ncols_sig:]!
                    # Wait: rr_sys[r][:ncols_sig] = sum_j T[r][j] * red_scaled[j],
                    # so u = sum_r u[piv_sys[r]] * rr_sys[r][:ncols_sig] = sum_j (sum_r u[piv_sys[r]] * T[r][j]) * red_scaled[j]!

                    # Also prepare projection of vpi_reps onto Vtilde_basis[pi][d] modulo Vtilde_rel[pi][d]
                    vt_rr, vt_pivs = Vtilde_rel[pi][d]
                    red_tgt = [reduce_mod(v, vt_rr, vt_pivs, ncols_pi) for v in tgt_vecs]
                    k_tgt = len(red_tgt)
                    aug_tgt = [red_tgt[j] + [1 if j == i else 0 for i in range(k_tgt)] for j in range(k_tgt)]
                    rr_tgt, piv_tgt = rref_mod(aug_tgt, ncols_pi, ncols_pi + k_tgt)
                    assert len(piv_tgt) == k_tgt

                    mat = []
                    for u_vec in red_srcs:
                        # Solve u_vec = sum_j c_j * red_scaled[j]
                        rem = u_vec[:]
                        coeffs = [0] * k_rep
                        for r_i, pc in enumerate(piv_sys):
                            val = rem[pc]
                            if val:
                                for j in range(pc, ncols_sig):
                                    rem[j] = (rem[j] - val * rr_sys[r_i][j]) % PRIME
                                for j in range(k_rep):
                                    coeffs[j] = (coeffs[j] + val * rr_sys[r_i][ncols_sig + j]) % PRIME
                        assert all(x == 0 for x in rem), f"{label}: P_univ divisibility failed!"
                        # Reconstruct y = sum_j coeffs[j] * vpi_reps[j] in S_{raw_d_pi}^{n!}
                        y_vec = [0] * ncols_pi
                        for j, cf in enumerate(coeffs):
                            if cf:
                                rep = vpi_reps[j]
                                for col_i in range(ncols_pi):
                                    if rep[col_i]:
                                        y_vec[col_i] = (y_vec[col_i] + cf * rep[col_i]) % PRIME
                        # Express y_vec in Vtilde_basis[pi][d] modulo Vtilde_rel[pi][d]
                        rem_y = reduce_mod(y_vec, vt_rr, vt_pivs, ncols_pi)
                        out_row = [0] * k_tgt
                        for r_i, pc in enumerate(piv_tgt):
                            val = rem_y[pc]
                            if val:
                                for j in range(pc, ncols_pi):
                                    rem_y[j] = (rem_y[j] - val * rr_tgt[r_i][j]) % PRIME
                                for j in range(k_tgt):
                                    out_row[j] = (out_row[j] + val * rr_tgt[r_i][ncols_pi + j]) % PRIME
                        assert all(x == 0 for x in rem_y)
                        mat.append(out_row)
                    trans_mat[(d, sig, pi)] = mat

        # Assemble partition-chain complex C_tilde^bullet(nu, f) at each degree d
        chains_by_p: list[list[tuple]] = [[(top,)]]
        for p in range(1, r):
            nxt = []
            for ch in chains_by_p[-1]:
                last = ch[-1]
                for cand in pi_list:
                    if cand != last and refines(cand, last):
                        nxt.append(ch + (cand,))
            chains_by_p.append(nxt)

        h_top_dims = []
        s4_ch: dict[tuple[int, ...], dict[int, int]] = {}
        for d in range(max_d + 1):
            dims_p = []
            ch_offsets: list[dict[tuple, int]] = []
            for p in range(r):
                off = 0
                om = {}
                for ch in chains_by_p[p]:
                    om[ch] = off
                    off += len(Vtilde_basis[ch[-1]][d])
                dims_p.append(off)
                ch_offsets.append(om)

            d_mats = []
            ranks = []
            for p in range(r - 1):
                rows_p = []  # each row corresponds to a basis element of C^p, length dims_p[p+1]
                for ch_src in chains_by_p[p]:
                    k_src = len(Vtilde_basis[ch_src[-1]][d])
                    for bi in range(k_src):
                        row = [0] * dims_p[p + 1]
                        for ch_tgt in chains_by_p[p + 1]:
                            # Check deletions j = 1..p
                            for j in range(1, p + 1):
                                if ch_tgt[:j] + ch_tgt[j + 1:] == ch_src:
                                    sgn = -1 if j % 2 else 1
                                    pos = ch_offsets[p + 1][ch_tgt] + bi
                                    row[pos] = (row[pos] + sgn) % PRIME
                            # Check final transition j = p+1
                            if ch_tgt[:-1] == ch_src:
                                sgn = -1 if (p + 1) % 2 else 1
                                tm = trans_mat[(d, ch_tgt[p], ch_tgt[p + 1])]
                                off_t = ch_offsets[p + 1][ch_tgt]
                                for bj, val in enumerate(tm[bi]):
                                    if val:
                                        row[off_t + bj] = (row[off_t + bj] + sgn * val) % PRIME
                        rows_p.append(row)
                d_mats.append(rows_p)
                if rows_p and dims_p[p + 1] > 0:
                    rr_d, _ = rref_mod(rows_p, dims_p[p + 1])
                    ranks.append(len(rr_d))
                else:
                    ranks.append(0)

            # Verify d^{p+1} o d^p = 0
            for p in range(r - 2):
                M1 = d_mats[p]
                M2 = d_mats[p + 1]
                for row1 in M1:
                    for col2 in range(dims_p[p + 2]):
                        s_val = 0
                        for mid, v1 in enumerate(row1):
                            if v1:
                                s_val = (s_val + v1 * M2[mid][col2]) % PRIME
                        assert s_val == 0, f"{label}: d_tilde^2 != 0 at deg {d}"

            # Verify H^p = 0 for 0 <= p <= r - 2
            for p in range(r - 1):
                r_prev = ranks[p - 1] if p > 0 else 0
                ker_dim = dims_p[p] - ranks[p]
                assert ker_dim == r_prev, f"{label}: H^{p} != 0 at deg {d}: ker={ker_dim}, im={r_prev}"

            h_top = dims_p[r - 1] - (ranks[r - 2] if r >= 2 else 0)
            h_top_dims.append(h_top)

            if check_s4_char and r == 2 and n == 4:
                # For r = 2, C^1 = Vtilde_{bottom}[d], im(d^0) = span(rows of d_mats[0]) in Vtilde_{bottom}[d]
                bot = chains_by_p[1][0][-1]
                raw_d = d + e_pi[bot]
                n_mons_raw = len(mons_by_d[raw_d])
                ncols_raw = len(perms) * n_mons_raw
                vt_rr, vt_pivs = Vtilde_rel[bot][d]
                vt_vecs = Vtilde_basis[bot][d]
                # Represent C^1 = span(vt_vecs + vt_rr) / span(vt_rr)
                # and im(d^0) = span(im_vecs + vt_rr) / span(vt_rr)
                im_vecs = []
                for row in d_mats[0]:
                    acc = [0] * ncols_raw
                    for bi, cf in enumerate(row):
                        if cf:
                            bv = vt_vecs[bi]
                            for c_i in range(ncols_raw):
                                if bv[c_i]:
                                    acc[c_i] = (acc[c_i] + cf * bv[c_i]) % PRIME
                    im_vecs.append(acc)
                top_sp, _ = span_basis_mod(vt_vecs + vt_rr, ncols_raw)
                im_sp, _ = span_basis_mod(im_vecs + vt_rr, ncols_raw)
                reps_4 = {
                    (1, 1, 1, 1): (0, 1, 2, 3),
                    (2, 1, 1): (1, 0, 2, 3),
                    (2, 2): (1, 0, 3, 2),
                    (3, 1): (1, 2, 0, 3),
                    (4,): (1, 2, 3, 0),
                }
                tr_h1 = {}
                for ct, sig in reps_4.items():
                    t_top = trace_dagger_on_subspace(4, top_sp, perms, n_mons_raw, sig)
                    t_im = trace_dagger_on_subspace(4, im_sp, perms, n_mons_raw, sig)
                    tr_h1[ct] = signed_mod(t_top - t_im)
                sch_d = char_to_schur(4, tr_h1)
                for lam, mult in sch_d.items():
                    s4_ch[lam] = poly_add(s4_ch.get(lam, {}), {d: mult})

        # Compare h_top_dims with exact cospin LLT cumulant!
        cum_s = cospin_llt_cumulant_schur(shapes, coloring, cospin=True)
        # Dimension of S_n irrep lambda = |SYT(lambda)|
        f_lam = {}
        for lam in cum_s:
            f_lam[lam] = len(enum_syt_tuple([skew_cells(lam)]))
        exp_h_dims = [
            sum(f_lam[lam] * poly.get(d, 0) for lam, poly in cum_s.items())
            for d in range(max_d + 1)
        ]
        assert h_top_dims == exp_h_dims, f"{label}: dim H^{r-1}={h_top_dims} != expected {exp_h_dims}"
        print(f"       {label:28s}: d^2=0, H^{{<{r-1}}}=0, dim H^{r-1}={h_top_dims} EXACT")

        if check_s4_char:
            assert s4_ch == cum_s, f"S_4 char mismatch: {s4_ch} vs {cum_s}"
            print(f"       -> Full S_4 Frobenius char of H^1 = { {k: poly_str(v) for k, v in s4_ch.items()} } EXACT!")

    check_thm4_complex("((1,),(1,),(1,1)), f=(1,2,3)", [skew_cells((1,)), skew_cells((1,)), skew_cells((1, 1))], [1, 2, 3], 3)
    check_thm4_complex("((1,),(1,),(1,1)), f=(1,1,2)", [skew_cells((1,)), skew_cells((1,)), skew_cells((1, 1))], [1, 1, 2], 3)
    check_thm4_complex("((1,),(1,),(1,1)), f=(1,2,1)", [skew_cells((1,)), skew_cells((1,)), skew_cells((1, 1))], [1, 2, 1], 3)
    check_thm4_complex("((1,1),(1,1)), f=(1,2)", [skew_cells((1, 1)), skew_cells((1, 1))], [1, 2], 3, check_s4_char=True)
    check_thm4_complex("((2,),(1,1)), f=(1,2)", [skew_cells((2,)), skew_cells((1, 1))], [1, 2], 2)
    print("  All Lemma 3.3, Prop. 3.6, Lemma 3.7, and Theorem 4 checks passed. [PASS]\n")


# =============================================================================
# PART (e): Corollary 4.1 pairwise ribbon dominance & Tutte expansion
# =============================================================================

def build_hhl_ribbon(h: int, descents: set[int]) -> tuple[list[tuple[int, int]], int]:
    """Construct connected ribbon R of size h with descent set D subset {2..h},
    together with integer shift s so that the y-th box b_y (y=1..h) has content -y."""
    # Start b_1 at (h, 1); move up (+y) if y in D, left (-x) if y not in D.
    x, y_coord = h, 1
    cells = [(x, y_coord)]
    for y in range(2, h + 1):
        if y in descents:
            y_coord += 1
        else:
            x -= 1
        cells.append((x, y_coord))
    # Box b_1 = (h, 1) has x - y = h - 1; we want content c(b_1) = -1, so shift = -h.
    shift = -h
    for idx, (cx, cy) in enumerate(cells, start=1):
        assert cx - cy + shift == -idx
    return cells, shift


def tutte_at_1_q(vertices: list[int], edges: list[tuple[int, int]]) -> dict[int, int]:
    """Compute T_G(1, q) for a connected multigraph G=(vertices, edges) with no self-loops
    via the spanning-subgraph expansion (q-1)^{|V|-1} T_G(1, q) = sum_{A connected} (q-1)^{|A|}."""
    v = len(vertices)
    if v == 1:
        return {0: 1}
    m = len(edges)
    vidx = {u: i for i, u in enumerate(vertices)}

    def is_connected(mask: int) -> bool:
        parent = list(range(v))

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        comps = v
        for i in range(m):
            if (mask >> i) & 1:
                a = find(vidx[edges[i][0]])
                b = find(vidx[edges[i][1]])
                if a != b:
                    parent[a] = b
                    comps -= 1
        return comps == 1

    # Sum (q - 1)^{|A| - (v - 1)} over all connected A
    res: dict[int, int] = {}
    for mask in range(1 << m):
        k = mask.bit_count()
        if k < v - 1:
            continue
        if is_connected(mask):
            excess = k - (v - 1)
            # (q - 1)^excess
            term = {0: 1}
            for _ in range(excess):
                term = poly_mul(term, {0: -1, 1: 1})
            res = poly_add(res, term)
    return res


def verify_part_e() -> None:
    print("=== (e) Corollary 4.1 Pairwise Ribbon Dominance & Tutte Macdonald Expansion ===")
    # Enumerate all column ribbons of height 1..4
    col_ribbons: list[tuple[int, frozenset[int], list[tuple[int, int]], int]] = []
    for h in range(1, 5):
        for r_sz in range(h):
            for D in itertools.combinations(range(2, h + 1), r_sz):
                D_set = frozenset(D)
                cells, shift = build_hhl_ribbon(h, set(D))
                col_ribbons.append((h, D_set, cells, shift))
    assert len(col_ribbons) == 15  # 1 + 2 + 4 + 8

    pair_count = 0
    strict_gt = 0
    for ha, Da, cells_a, shift_a in col_ribbons:
        for hb, Db, cells_b, shift_b in col_ribbons:
            pair_count += 1
            att = attacking_pairs([cells_a, cells_b], [shift_a, shift_b])
            ha_map = col_heights(cells_a)
            hb_map = col_heights(cells_b)
            h_all = {(0, b): v for b, v in ha_map.items()}
            h_all.update({(1, b): v for b, v in hb_map.items()})

            m_cospin = sum(1 for u, v in att if h_all[u] > h_all[v])
            m_mac = sum(1 for y in Da if y <= hb)
            assert m_cospin >= m_mac, f"Dominance failed: ({ha},{Da}) vs ({hb},{Db}): {m_cospin} < {m_mac}"
            if m_cospin > m_mac:
                strict_gt += 1

            # Verify our explicit disjoint edge-pair witness from the proof of Corollary 4.1!
            witness_edges = set()
            for y in Da:
                if y <= hb:
                    ba_y = (0, cells_a[y - 1])
                    ba_ym1 = (0, cells_a[y - 2])
                    bb_y = (1, cells_b[y - 1])
                    assert h_all[ba_y] == h_all[ba_ym1] + 1
                    e1 = (ba_y, bb_y)
                    e2 = (bb_y, ba_ym1)
                    assert e1 in att and e2 in att
                    if h_all[ba_y] > h_all[bb_y]:
                        chosen = e1
                    else:
                        assert h_all[bb_y] > h_all[ba_ym1]
                        chosen = e2
                    assert chosen not in witness_edges
                    witness_edges.add(chosen)
            assert len(witness_edges) == m_mac

    print(f"  All {pair_count}/{pair_count} column pairs (heights <= 4): m(R_a, R_b) >= m_Mac(R_a, R_b) EXACT ({strict_gt} strict).")

    # Explicitly verify the Tutte-polynomial identity and modified Macdonald cumulant positivity
    # on two concrete tuples: lam_tuple = ((2,1), (1,1)) [r=2] and ((1,1), (1,1), (1,)) [r=3]
    def conjugate(p: tuple[int, ...]) -> list[int]:
        if not p:
            return []
        return [sum(1 for r_len in p if r_len >= c) for c in range(1, p[0] + 1)]

    def verify_macdonald_tutte(label: str, lam_tuple: list[tuple[int, ...]]) -> None:
        r = len(lam_tuple)
        # List all columns (height, color) sorted in weakly decreasing height
        cols = []
        for c_idx, lam in enumerate(lam_tuple, start=1):
            for h in conjugate(lam):
                cols.append((h, c_idx))
        cols.sort(key=lambda t: (-t[0], t[1]))
        ell = len(cols)
        coloring = [c for _, c in cols]
        heights = [h for h, _ in cols]

        # Test across all descent choices D = (D_1, ..., D_ell)
        d_choices = [
            [frozenset(D) for k in range(h) for D in itertools.combinations(range(2, h + 1), k)]
            for h in heights
        ]
        checked_D = 0
        for D_tup in itertools.product(*d_choices):
            checked_D += 1
            shapes = []
            shifts = []
            for h, D in zip(heights, D_tup):
                cs, sh = build_hhl_ribbon(h, set(D))
                shapes.append(cs)
                shifts.append(sh)
            n = sum(heights)

            # Compute LHS: kappa_{LLT^Mac}(nu, f) directly
            # Blockwise m_Mac(B) = sum_{a<b in B} #{y in D_a : y <= h_b}
            block_h_mac: dict[tuple[int, ...], dict[tuple[int, ...], dict[int, int]]] = {}
            for sz in range(1, r + 1):
                for B in itertools.combinations(range(1, r + 1), sz):
                    idxs = [i for i in range(ell) if coloring[i] in B]
                    sub_shapes = [shapes[i] for i in idxs]
                    sub_shifts = [shifts[i] for i in idxs]
                    sub_n = sum(len(s) for s in sub_shapes)
                    raw_s, _ = llt_schur(sub_shapes, sub_shifts, cospin=False)
                    m_mac_B = sum(
                        sum(1 for y in D_tup[a] if y <= heights[b])
                        for pos_a, a in enumerate(idxs)
                        for b in idxs[pos_a + 1:]
                    )
                    mac_s = {p: poly_shift(poly, -m_mac_B) for p, poly in raw_s.items()}
                    block_h_mac[B] = schur_to_h(sub_n, mac_s)

            lhs_h: dict[tuple[int, ...], dict[int, int]] = {}
            for pi in set_partitions(list(range(1, r + 1))):
                mu_val = ((-1) ** (len(pi) - 1)) * math.factorial(len(pi) - 1)
                prod_h: dict[tuple[int, ...], dict[int, int]] = {(): {0: 1}}
                for B in pi:
                    prod_h = h_mul(prod_h, block_h_mac[tuple(sorted(B))])
                for mu, poly in prod_h.items():
                    lhs_h[mu] = poly_add(lhs_h.get(mu, {}), poly_scale(poly, mu_val))
            lhs_s = {p: poly_div_q_minus_1(poly, r - 1) for p, poly in h_to_schur(n, lhs_h).items()}
            lhs_s = {p: poly for p, poly in lhs_s.items() if poly}

            # Compute RHS via multigraph G and Tutte polynomials T_{G[C]}(1, q)
            loops = 0
            edges_G: list[tuple[int, int]] = []
            for a in range(ell):
                for b in range(a + 1, ell):
                    _, m_ab = llt_schur([shapes[a], shapes[b]], [shifts[a], shifts[b]], cospin=True)
                    m_mac_ab = sum(1 for y in D_tup[a] if y <= heights[b])
                    d_ab = m_ab - m_mac_ab
                    assert d_ab >= 0
                    u, v = coloring[a], coloring[b]
                    if u == v:
                        loops += d_ab
                    else:
                        for _ in range(d_ab):
                            edges_G.append((min(u, v), max(u, v)))

            rhs_s: dict[tuple[int, ...], dict[int, int]] = {}
            for rho in set_partitions(list(range(1, r + 1))):
                # Weight = q^loops * prod_{C in rho} T_{G[C]}(1, q)
                wt = {loops: 1}
                for C in rho:
                    C_set = set(C)
                    C_edges = [e for e in edges_G if e[0] in C_set and e[1] in C_set]
                    t_poly = tutte_at_1_q(list(C), C_edges)
                    assert all(val >= 0 for val in t_poly.values())
                    wt = poly_mul(wt, t_poly)
                if not wt:
                    continue
                # Coarsened coloring f_rho: color -> 1-based block index in rho
                col_map = {}
                for b_idx, C in enumerate(rho, start=1):
                    for c in C:
                        col_map[c] = b_idx
                f_rho = [col_map[c] for c in coloring]
                cum_rho = cospin_llt_cumulant_schur(shapes, f_rho, shifts, cospin=True)
                for p, poly in cum_rho.items():
                    rhs_s[p] = poly_add(rhs_s.get(p, {}), poly_mul(wt, poly))
            rhs_s = {p: poly for p, poly in rhs_s.items() if poly}
            assert lhs_s == rhs_s, f"Tutte expansion mismatch on {label}, D={D_tup}"
            for p, poly in lhs_s.items():
                assert all(val > 0 for val in poly.values())
        print(f"  Tutte Macdonald expansion {label}: {checked_D}/{checked_D} descent tuples EXACT & Schur-positive.")

    verify_macdonald_tutte("((2,1), (1,1))", [(2, 1), (1, 1)])
    verify_macdonald_tutte("((1,1), (1,1), (1,))", [(1, 1), (1, 1), (1,)])
    print("  Corollary 4.1 dominance + Tutte reduction verified. [PASS]\n")


def main() -> None:
    t0 = time.time()
    verify_part_a()
    verify_part_b()
    verify_part_c()
    verify_part_d()
    verify_part_e()
    dt = time.time() - t0
    print(f"ALL FIVE VERIFICATION SUITES PASSED 100% IN {dt:.2f}s.")


if __name__ == "__main__":
    main()
