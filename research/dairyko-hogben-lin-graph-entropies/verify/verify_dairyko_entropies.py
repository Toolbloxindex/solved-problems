#!/usr/bin/env python3
"""Independent clean-room verification suite for:
Extremal von Neumann and Renyi Entropies of Graphs (Dairyko et al. 2017).

Run with: python3 -I verify_dairyko_entropies.py
Uses only Python standard library + numpy. Zero external scripts or cached data.
"""

from __future__ import annotations

import math
from collections import deque
from decimal import Decimal, getcontext
from fractions import Fraction
import numpy as np

getcontext().prec = 50

CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")
    CHECKS += 1


# ---------------------------------------------------------------------------
# Core spectral and entropy helpers
# ---------------------------------------------------------------------------

def laplacian_from_edges(n: int, edges: list[tuple[int, int]]) -> np.ndarray:
    L = np.zeros((n, n), dtype=np.float64)
    for u, v in edges:
        L[u, u] += 1.0
        L[v, v] += 1.0
        L[u, v] -= 1.0
        L[v, u] -= 1.0
    return L


def pos_eigs_from_L(L: np.ndarray) -> np.ndarray:
    eigs = np.linalg.eigvalsh(L)
    eigs = np.sort(eigs)[::-1]
    return eigs[:-1]


def entropy_from_probs(p: np.ndarray, alpha: float) -> float:
    p = np.asarray(p, dtype=np.float64)
    p = p[p > 0.0]
    if math.isinf(alpha):
        return -math.log2(float(np.max(p)))
    if abs(alpha - 1.0) < 1e-14:
        return float(-np.sum(p * np.log2(p)))
    return float(math.log2(float(np.sum(p ** alpha))) / (1.0 - alpha))


def entropy_from_eigs(mu_pos: np.ndarray, alpha: float) -> float:
    s = float(np.sum(mu_pos))
    return entropy_from_probs(mu_pos / s, alpha)


def star_eigs(n: int) -> np.ndarray:
    arr = np.ones(n - 1, dtype=np.float64)
    arr[0] = float(n)
    return arr


def path_eigs(n: int) -> np.ndarray:
    k = np.arange(1, n, dtype=np.float64)
    return np.sort(2.0 - 2.0 * np.cos(math.pi * k / n))[::-1]


def star_entropy(n: int, alpha: float) -> float:
    return entropy_from_eigs(star_eigs(n), alpha)


def star_plus_e_eigs(n: int) -> np.ndarray:
    arr = np.ones(n - 1, dtype=np.float64)
    arr[0] = float(n)
    arr[1] = 3.0
    return arr


def pin_eigs(n: int, k: int) -> np.ndarray:
    # Pin(k, n - k): spectrum {n, k^(k-2), 1^(n-k), 0}
    arr = np.ones(n - 1, dtype=np.float64)
    arr[0] = float(n)
    if k > 2:
        arr[1:k - 1] = float(k)
    return arr


def pin_entropy(n: int, k: int, alpha: float) -> float:
    two_m = k * (k - 1) + 2 * (n - k)
    if math.isinf(alpha):
        return -math.log2(n / two_m)
    if abs(alpha - 1.0) < 1e-14:
        val = (n * math.log(n) + (k - 2) * k * math.log(k)) / two_m
        return (math.log(two_m) - val) / math.log(2.0)
    s = (n ** alpha) + (k - 2) * (k ** alpha) + (n - k)
    return (math.log(s) - alpha * math.log(two_m)) / ((1.0 - alpha) * math.log(2.0))


def double_star_edges(a: int, b: int) -> tuple[int, list[tuple[int, int]]]:
    # Two adjacent hubs 0, 1 with a and b pendant leaves respectively
    n = a + b + 2
    edges = [(0, 1)]
    for i in range(a):
        edges.append((0, 2 + i))
    for j in range(b):
        edges.append((1, 2 + a + j))
    return n, edges


def spanning_trees_exact(n: int, edges: list[tuple[int, int]]) -> int:
    # Exact integer determinant of (n-1)x(n-1) cofactor via Bareiss algorithm
    m = n - 1
    A = [[0] * m for _ in range(m)]
    for u, v in edges:
        if u < m:
            A[u][u] += 1
        if v < m:
            A[v][v] += 1
        if u < m and v < m:
            A[u][v] -= 1
            A[v][u] -= 1
    prev_pivot = 1
    sign = 1
    for k in range(m):
        if A[k][k] == 0:
            swap_row = next((r for r in range(k + 1, m) if A[r][k] != 0), -1)
            if swap_row == -1:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                A[i][j] = (A[i][j] * pivot - A[i][k] * A[k][j]) // prev_pivot
            A[i][k] = 0
        prev_pivot = pivot
    return sign * A[m - 1][m - 1]


def laplacian_coeffs_int(L: np.ndarray) -> list[int]:
    # Unsigned coefficients c_0, ..., c_{n-1} of Q_G(t) = det(tI + L)/t = prod(t + mu_i)
    n = L.shape[0]
    eigs = pos_eigs_from_L(L)
    poly = np.array([1.0], dtype=np.float64)
    for mu in eigs:
        poly = np.convolve(poly, np.array([1.0, mu]))
    coeffs = [int(round(x)) for x in poly]
    check(len(coeffs) == n, "coefficient count")
    return coeffs


def conjugate_degree_seq(degrees: list[int]) -> list[int]:
    n = len(degrees)
    return [sum(1 for d in degrees if d >= k) for k in range(1, n)]


def log1p_minus_x(u: np.ndarray) -> np.ndarray:
    """Accurate evaluation of log(1 + u) - u without cancellation for small |u|."""
    out = np.empty_like(u, dtype=np.float64)
    small = np.abs(u) < 1e-3
    us = u[small]
    # -u^2 * (1/2 - u/3 + u^2/4 - u^3/5 + u^4/6 - u^5/7)
    out[small] = -(us * us) * (0.5 - us * (1.0 / 3.0 - us * (0.25 - us * (0.2 - us * (1.0 / 6.0 - us / 7.0)))))
    ub = u[~small]
    out[~small] = np.log1p(ub) - ub
    return out


def stieltjes_F(t: np.ndarray, a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Stable computation of sum_i log((t + b_i)/(t + a_i)) when sum(a) == sum(b)."""
    t = np.asarray(t, dtype=np.float64)
    res = np.zeros_like(t)
    large = t > 100.0
    if np.any(~large):
        ts = t[~large]
        acc = np.zeros_like(ts)
        for ai, bi in zip(a, b):
            acc += np.log1p((bi - ai) / (ts + ai))
        res[~large] = acc
    if np.any(large):
        tl = t[large]
        acc = np.zeros_like(tl)
        for ai, bi in zip(a, b):
            acc += log1p_minus_x(bi / tl) - log1p_minus_x(ai / tl)
        res[large] = acc
    return res


def quad_stieltjes_pos(func_F, alpha: float, R: float = 1e4, tail_power: float = 2.0) -> float:
    """High-precision integral of t^(alpha-1) * func_F(t) on (0, inf) when func_F(t) = O(t^(-tail_power))."""
    nodes, weights = np.polynomial.legendre.leggauss(24)
    total = 0.0
    # Part 1: [0, 1] via t = s^p where p = max(6.0, 4.0/alpha) removes 0^+ and log(1/t) singularities
    p = max(6.0, 4.0 / alpha)
    panels = 40
    s_edges = np.linspace(0.0, 1.0, panels + 1)
    for i in range(panels):
        lo, hi = s_edges[i], s_edges[i + 1]
        mid, half = 0.5 * (lo + hi), 0.5 * (hi - lo)
        s = mid + half * nodes
        t = s ** p
        dt_ds = p * (s ** (p - 1.0))
        vals = (t ** (alpha - 1.0)) * func_F(t) * dt_ds
        total += half * float(np.dot(weights, vals))

    # Part 2: [1, R] via t = exp(u), u in [0, log(R)]
    u_edges = np.linspace(0.0, math.log(R), panels + 1)
    for i in range(panels):
        lo, hi = u_edges[i], u_edges[i + 1]
        mid, half = 0.5 * (lo + hi), 0.5 * (hi - lo)
        u = mid + half * nodes
        t = np.exp(u)
        vals = (t ** alpha) * func_F(t)
        total += half * float(np.dot(weights, vals))

    # Part 3: [R, inf) via v = (R/t)^q in (0, 1] where q = tail_power - alpha > 0
    q = tail_power - alpha
    v_edges = np.linspace(0.0, 1.0, panels + 1)
    for i in range(panels):
        lo, hi = v_edges[i], v_edges[i + 1]
        mid, half = 0.5 * (lo + hi), 0.5 * (hi - lo)
        v = mid + half * nodes
        t = R * (v ** (-1.0 / q))
        jac = (R ** alpha / q) * (v ** (-alpha / q - 1.0))
        vals = func_F(t) * jac
        total += half * float(np.dot(weights, vals))
    return total


# ---------------------------------------------------------------------------
# Module 1: Baseline, Double-Star Majorization Failure, L_2/n, n=14 Crossover
# ---------------------------------------------------------------------------

def module1_baseline_and_double_stars() -> None:
    print("[Module 1] Baseline, double-star majorization, L_2/n, and n=14 crossover...")
    # Double stars S_{k,k}
    expected_star_diff = {2: -0.561553, 4: -0.701562, 10: -0.844289}
    expected_path_min = {2: (-0.170498, 3), 4: (-0.994155, 6), 10: (-3.458613, 14)}
    for k in (2, 4, 10):
        n, edges = double_star_edges(k, k)
        mu_num = pos_eigs_from_L(laplacian_from_edges(n, edges))
        disc = math.sqrt((k + 3) ** 2 - 8.0)
        mu_plus = 0.5 * (k + 3 + disc)
        mu_minus = 0.5 * (k + 3 - disc)
        mu_exact = np.sort(np.array([mu_plus, k + 1.0, mu_minus] + [1.0] * (2 * k - 2)))[::-1]
        check(float(np.max(np.abs(mu_num - mu_exact))) < 1e-12, f"S_{k},{k} exact spectrum")

        s_ds = np.cumsum(mu_exact)
        s_star = np.cumsum(star_eigs(n))
        s_path = np.cumsum(path_eigs(n))

        formula_diff = -2.0 * k / (disc + k + 1.0)
        for j in range(1, 2 * k):  # 0-indexed j=1..2k-1 corresponds to 1-indexed 2..2k
            check(abs((s_star[j] - s_ds[j]) - formula_diff) < 1e-12, f"S_{k},{k} vs star at j={j+1}")
        check(abs(formula_diff - expected_star_diff[k]) < 1e-6, f"S_{k},{k} star diff value")

        diffs_path = s_ds - s_path
        idx_min = int(np.argmin(diffs_path))
        val_min = float(diffs_path[idx_min])
        exp_val, exp_j = expected_path_min[k]
        check(idx_min + 1 == exp_j and abs(val_min - exp_val) < 1e-6, f"S_{k},{k} vs path min")

    # Spider [66, 66, 67] vs P_200: L_2/n (NOT S_2/n)
    n = 200
    edges = []
    cur = 1
    for arm in (66, 66, 67):
        prev = 0
        for _ in range(arm):
            edges.append((prev, cur))
            prev = cur
            cur += 1
    check(cur == n, "Spider vertex count")
    mu_spider = pos_eigs_from_L(laplacian_from_edges(n, edges))
    mu_path = path_eigs(n)
    L2_spider_over_n = float(np.sum(np.log(mu_spider) ** 2)) / n
    L2_path_over_n = float(np.sum(np.log(mu_path) ** 2)) / n
    S2_path_over_n = entropy_from_eigs(mu_path, 2.0) / n
    check(abs(L2_spider_over_n - 2.898520) < 1e-5, f"Spider L_2/n = {L2_spider_over_n}")
    check(abs(L2_path_over_n - 2.919738) < 1e-5, f"Path L_2/n = {L2_path_over_n}")
    check(abs(S2_path_over_n - 0.035270) < 1e-4, f"Path S_2/n = {S2_path_over_n}")

    # Runner-up crossover at n = 14 between S_{n-3,1} and K_{1,n-1}+e
    c_star_e = (2.0 - 3.0 * math.log(3.0)) / math.log(2.0)
    phi = 0.5 * (1.0 + math.sqrt(5.0))
    c_broom = (1.0 - 2.0 * math.sqrt(5.0) * math.log(phi)) / math.log(2.0)
    check(abs(c_star_e - (-1.869497)) < 1e-6, "K_{1,n-1}+e asymptotic constant")
    check(abs(c_broom - (-1.662049)) < 1e-6, "S_{n-3,1} asymptotic constant")

    def broom_nonunit_eigs(n_val: int) -> np.ndarray:
        # Roots of x^3 - (n+2)x^2 + (3n-2)x - n = 0
        roots = np.roots([1.0, -(n_val + 2.0), 3.0 * n_val - 2.0, -float(n_val)])
        return np.sort(np.real(roots))[::-1]

    for n_val in (4, 6, 13, 14, 15, 20):
        _, e_b = double_star_edges(n_val - 3, 1)
        mu_b_num = pos_eigs_from_L(laplacian_from_edges(n_val, e_b))
        mu_b_poly = np.sort(np.concatenate([broom_nonunit_eigs(n_val), np.ones(n_val - 4)]))[::-1]
        check(float(np.max(np.abs(mu_b_num - mu_b_poly))) < 1e-11, f"S_{n_val-3,1} cubic roots")

    for n_val in range(4, 30):
        mu_b = np.concatenate([broom_nonunit_eigs(n_val), np.ones(n_val - 4)])
        gap_b = entropy_from_eigs(mu_b, 1.0) - star_entropy(n_val, 1.0)
        gap_u = entropy_from_eigs(star_plus_e_eigs(n_val), 1.0) - star_entropy(n_val, 1.0)
        if n_val <= 13:
            check(gap_b < gap_u, f"S_{n_val-3,1} closer at n={n_val}")
        else:
            check(gap_u < gap_b, f"K_{{1,n-1}}+e closer at n={n_val}")
        if n_val == 13:
            check(abs(gap_u - 0.086782) < 1e-6 and abs(gap_b - 0.086125) < 1e-6, "n=13 gaps")
        if n_val == 14:
            check(abs(gap_u - 0.083535) < 1e-6 and abs(gap_b - 0.083549) < 1e-6, "n=14 crossover gaps")

    # At alpha = 5, S_{n-3,1} beats K_{1,n-1}+e as runner-up for all n >= 4
    for n_val in list(range(4, 50)) + [100, 500, 2000]:
        r = broom_nonunit_eigs(n_val)
        two_m_b = 2.0 * (n_val - 1)
        s_b = (float(np.sum(r ** 5)) + (n_val - 4)) / (two_m_b ** 5)
        S5_b = -0.25 * math.log2(s_b)
        two_m_u = 2.0 * n_val
        s_u = (n_val ** 5 + 3.0 ** 5 + (n_val - 3)) / (two_m_u ** 5)
        S5_u = -0.25 * math.log2(s_u)
        check(S5_b < S5_u, f"alpha=5 runner-up at n={n_val}")
    print(f"  Module 1 passed (total checks: {CHECKS})")


# ---------------------------------------------------------------------------
# Module 2: Theorem 6 (Pineapple Disproof on (0,1) & Finite (n,k) Shutdown at alpha=1)
# ---------------------------------------------------------------------------

def module2_pineapples() -> None:
    print("[Module 2] Pineapple spectrum, (0,1) disproof, and finite-(n,k) alpha=1 shutdown...")
    # Explicit matrix check of Pin(k, n-k) spectrum and spanning trees for 4 <= n <= 15
    for n in range(4, 16):
        for k in range(3, n + 1):
            edges = [(i, j) for i in range(k) for j in range(i + 1, k)]
            edges += [(0, v) for v in range(k, n)]
            L = laplacian_from_edges(n, edges)
            mu_num = pos_eigs_from_L(L)
            mu_exp = pin_eigs(n, k)
            check(float(np.max(np.abs(mu_num - mu_exp))) < 1e-11, f"Pin({k},{n-k}) spectrum")
            tau = spanning_trees_exact(n, edges)
            check(tau == k ** (k - 2), f"Pin({k},{n-k}) spanning trees")

    def kirchhoff_ratio(n: int, k: int) -> float:
        m = k * (k - 1) // 2 + (n - k)
        return (k ** (k - 2)) / ((m / (n - 1)) ** (n - 1))

    check(abs(kirchhoff_ratio(12, 5) - 1.040618) < 1e-6, "Pin(5,7) ratio")
    check(abs(kirchhoff_ratio(13, 6) - 0.898893) < 1e-6, "Pin(6,7) ratio")
    check(abs(kirchhoff_ratio(13, 5) - 0.963418) < 1e-6, "Pin(5,8) ratio")
    check(abs(kirchhoff_ratio(13, 7) - 0.998389) < 1e-6, "Pin(7,6) ratio")
    check(abs(kirchhoff_ratio(19, 4) - 0.997879) < 1e-6, "Pin(4,15) ratio")
    check(abs(kirchhoff_ratio(20, 4) - 0.987205) < 1e-6, "Pin(4,16) ratio")

    # Bisection for exact alpha crossover on n = 13
    def find_alpha_zero(n: int, k: int) -> float:
        lo, hi = 1e-9, 0.5
        check(pin_entropy(n, k, lo) < star_entropy(n, lo), f"Pin({k},{n-k}) beats star near 0+")
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if pin_entropy(n, k, mid) < star_entropy(n, mid):
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    a67 = find_alpha_zero(13, 6)
    a58 = find_alpha_zero(13, 5)
    a76 = find_alpha_zero(13, 7)
    check(abs(a67 - 0.039523) < 1e-6, f"Pin(6,7) threshold {a67}")
    check(abs(a58 - 0.019962) < 1e-6, f"Pin(5,8) threshold {a58}")
    check(0.0004 < a76 < 0.0007, f"Pin(7,6) threshold {a76:.6f}")
    print(f"  Exact n=13 pineapple thresholds: Pin(6,7)={a67:.6f}, Pin(5,8)={a58:.6f}, Pin(7,6)={a76:.6f}")

    diff_001 = pin_entropy(13, 6, 0.01) - star_entropy(13, 0.01)
    check(abs(diff_001 - (-0.00009622)) < 1e-7, f"Pin(6,7) at alpha=0.01: {diff_001}")

    # Verify alpha -> 0+ Taylor expansion to O(alpha^3)
    for n, k in ((13, 6), (20, 4)):
        mu = pin_eigs(n, k)
        p = mu / np.sum(mu)
        N = n - 1
        L1 = float(np.sum(np.log(p)))
        var_lp = float(np.var(np.log(p)))
        a = 1e-4
        exact_S = entropy_from_probs(p, a)
        approx_S = math.log2(N) + (a / math.log(2.0)) * (math.log(N) + L1 / N) + (a * a / math.log(2.0)) * (math.log(N) + L1 / N + 0.5 * var_lp)
        check(abs(exact_S - approx_S) < 1e-9, f"alpha->0+ expansion Pin({k},{n-k})")

    # Large-n refutations across (0, 1)
    check(abs((pin_entropy(50, 14, 0.5) - star_entropy(50, 0.5)) - (-0.022509)) < 1e-6, "Pin(14,36) alpha=0.5")
    check(abs((pin_entropy(10000, 672, 0.5) - star_entropy(10000, 0.5)) - (-1.737469)) < 1e-5, "Pin(672,9328) alpha=0.5")
    check(abs((pin_entropy(10000, 214, 0.9) - star_entropy(10000, 0.9)) - (-0.062552)) < 1e-6, "Pin(214,9786) alpha=0.9")

    # Finite-(n, k) alpha=1 proof certificates and exhaustive check 4 <= n <= 300
    # g(5) = 2 + ln(576/3125) > 0
    g5 = 2.0 + math.log(576.0 / 3125.0)
    check(g5 > 0.30, f"g(5) = {g5}")
    # Lower bound at k = 6: 5*(1+ln 2)/2 - ln 6 - 7/4 > 0.69
    lb6 = 2.5 * (1.0 + math.log(2.0)) - math.log(6.0) - 1.75
    check(lb6 > 0.69, f"k=6 lower bound = {lb6}")
    # k = 4, n >= 19: 6 + 3 ln 19 - 8 ln 4 > 0
    check(6.0 + 3.0 * math.log(19.0) - 8.0 * math.log(4.0) > 3.7, "k=4, n>=19 lower bound")

    min_gap_a1 = float("inf")
    min_pair = None
    for n in range(4, 301):
        for alpha in (1.0, 1.01, 1.1, 1.5, 1.99):
            s_star = star_entropy(n, alpha)
            for k in range(3, n + 1):
                gap = pin_entropy(n, k, alpha) - s_star
                check(gap > 0.0, f"Pin({k},{n-k}) alpha={alpha} > star")
                if alpha == 1.0 and gap < min_gap_a1:
                    min_gap_a1 = gap
                    min_pair = (n, k)
    print(f"  All Pin(k,n-k) for 4<=n<=300, 3<=k<=n beat K_{{1,n-1}} on [1,2); min gap at alpha=1: +{min_gap_a1:.6f} at {min_pair}")
    print(f"  Module 2 passed (total checks: {CHECKS})")


# ---------------------------------------------------------------------------
# Module 3: Theorem 1 (Stieltjes Integral Identities & alpha=2 Sharpness)
# ---------------------------------------------------------------------------

def module3_stieltjes_and_sharpness() -> None:
    print("[Module 3] Theorem 1 Stieltjes integral identities and alpha=2 sharpness...")
    n = 10
    mu_P10 = path_eigs(n)
    _, e_ds = double_star_edges(4, 4)
    mu_S44 = pos_eigs_from_L(laplacian_from_edges(n, e_ds))
    mu_K19 = star_eigs(n)
    # Unicyclic C_10 vs K_{1,9}+e
    edges_C10 = [(i, (i + 1) % n) for i in range(n)]
    mu_C10 = pos_eigs_from_L(laplacian_from_edges(n, edges_C10))
    mu_Umin = star_plus_e_eigs(n)

    pairs = [
        ("K_{1,9} vs S_{4,4}", mu_K19, mu_S44),
        ("S_{4,4} vs P_{10}", mu_S44, mu_P10),
        ("K_{1,9} vs P_{10}", mu_K19, mu_P10),
        ("K_{1,9}+e vs C_{10}", mu_Umin, mu_C10),
    ]
    for label, a, b in pairs:
        two_m = float(np.sum(a))
        check(abs(two_m - float(np.sum(b))) < 1e-11, f"{label} equal 2m")

        def F(t: np.ndarray) -> np.ndarray:
            return stieltjes_F(t, a, b)

        # alpha = 1
        I1 = quad_stieltjes_pos(F, 1.0)
        diff_S1_exact = entropy_from_eigs(b, 1.0) - entropy_from_eigs(a, 1.0)
        diff_S1_int = I1 / (two_m * math.log(2.0))
        check(abs(diff_S1_exact - diff_S1_int) < 1e-11, f"{label} alpha=1 Stieltjes err={abs(diff_S1_exact - diff_S1_int)}")

        # alpha in (0, 1)
        for alpha in (0.25, 0.5, 0.75):
            Ia = quad_stieltjes_pos(F, alpha)
            lhs = float(np.sum(b ** alpha) - np.sum(a ** alpha))
            rhs = (alpha * math.sin(math.pi * alpha) / math.pi) * Ia
            check(abs(lhs - rhs) < 1e-11, f"{label} alpha={alpha} Stieltjes err={abs(lhs - rhs)}")

        # alpha in (1, 2)
        for alpha in (1.25, 1.5, 1.75):
            Ia = quad_stieltjes_pos(F, alpha)
            lhs = float(np.sum(a ** alpha) - np.sum(b ** alpha))
            rhs = (alpha * math.sin(math.pi * (alpha - 1.0)) / math.pi) * Ia
            check(abs(lhs - rhs) < 1e-11, f"{label} alpha={alpha} Stieltjes err={abs(lhs - rhs)}")

    # Sharpness at alpha = 2 on n = 6 trees: Spider(2,2,1) vs B(6,2)
    # Spider(2,2,1): center 0, arms (0-1-2), (0-3-4), (0-5)
    e_spider = [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5)]
    # Broom B(6,2): P_5 (0-1-2-3-4) plus leaf (1-5) at distance 1 from end
    e_broom = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5)]
    L_sp = laplacian_from_edges(6, e_spider)
    L_br = laplacian_from_edges(6, e_broom)
    c_sp = laplacian_coeffs_int(L_sp)
    c_br = laplacian_coeffs_int(L_br)
    check(c_sp == [1, 10, 35, 52, 31, 6], f"Spider(2,2,1) coeffs {c_sp}")
    check(c_br == [1, 10, 35, 52, 32, 6], f"B(6,2) coeffs {c_br}")
    check(all(x <= y for x, y in zip(c_sp, c_br)), "c_k dominance Spider <= B(6,2)")
    mu_sp = pos_eigs_from_L(L_sp)
    mu_br = pos_eigs_from_L(L_br)
    for alpha in (0.5, 1.0, 1.5):
        check(entropy_from_eigs(mu_sp, alpha) < entropy_from_eigs(mu_br, alpha), f"Thm 1 holds at alpha={alpha}")
    check(abs(entropy_from_eigs(mu_sp, 2.0) - entropy_from_eigs(mu_br, 2.0)) < 1e-12, "Equality at alpha=2 (c_2 equal)")
    s25_sp = entropy_from_eigs(mu_sp, 2.5)
    s25_br = entropy_from_eigs(mu_br, 2.5)
    check(abs(s25_sp - 1.671064) < 1e-6 and abs(s25_br - 1.670351) < 1e-6, "alpha=2.5 reversal values")
    check(s25_sp > s25_br, "Strict reversal at alpha=2.5 proves sharpness at alpha=2")
    print(f"  Module 3 passed (total checks: {CHECKS})")


# ---------------------------------------------------------------------------
# Module 4: Exhaustive Unlabeled Trees n=4..12 & Theorem 2 (1,900 GTS Moves)
# ---------------------------------------------------------------------------

def canonical_rooted(adj: list[list[int]], root: int, parent: int = -1) -> tuple:
    children = [canonical_rooted(adj, nb, root) for nb in adj[root] if nb != parent]
    children.sort()
    return tuple(children)


def canonical_tree(n: int, edges: list[tuple[int, int]]) -> tuple:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    # Find center(s) via leaf peeling
    deg = [len(adj[i]) for i in range(n)]
    rem = n
    q = deque(i for i in range(n) if deg[i] <= 1)
    while rem > 2:
        k = len(q)
        rem -= k
        for _ in range(k):
            u = q.popleft()
            for v in adj[u]:
                deg[v] -= 1
                if deg[v] == 1:
                    q.append(v)
    centers = list(q)
    return min(canonical_rooted(adj, c) for c in centers)


def generate_unlabeled_trees(max_n: int) -> dict[int, list[list[tuple[int, int]]]]:
    trees: dict[int, list[list[tuple[int, int]]]] = {1: [[]], 2: [[(0, 1)]]}
    for n in range(3, max_n + 1):
        seen: dict[tuple, list[tuple[int, int]]] = {}
        for prev_edges in trees[n - 1]:
            for v in range(n - 1):
                new_edges = prev_edges + [(v, n - 1)]
                key = canonical_tree(n, new_edges)
                if key not in seen:
                    seen[key] = new_edges
        trees[n] = list(seen.values())
    return trees


def proper_gts_moves(n: int, edges: list[tuple[int, int]]) -> list[list[tuple[int, int]]]:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(adj[i]) for i in range(n)]
    # Enumerate all ordered proper GTS moves (x, y) along bare paths x -- ... -- y
    # with internal degree-2 vertices and deg(x) >= 2, deg(y) >= 2.
    results = []
    for x in range(n):
        if deg[x] < 2:
            continue
        for nb in adj[x]:
            prev = x
            cur = nb
            while True:
                if deg[cur] >= 2:
                    new_edges = []
                    for u, v in edges:
                        if u == cur and v != prev:
                            new_edges.append((x, v))
                        elif v == cur and u != prev:
                            new_edges.append((u, x))
                        else:
                            new_edges.append((u, v))
                    results.append(new_edges)
                if deg[cur] != 2:
                    break
                nxt = adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
                prev, cur = cur, nxt
    return results


def subdivision_adj_int(n: int, edges: list[tuple[int, int]]) -> np.ndarray:
    m = len(edges)
    A = np.zeros((n + m, n + m), dtype=np.int64)
    for idx, (u, v) in enumerate(edges):
        w = n + idx
        A[u, w] = A[w, u] = 1
        A[v, w] = A[w, v] = 1
    return A


def module4_trees_and_gts() -> None:
    print("[Module 4] Exhaustive unlabeled trees n=4..12, GTS moves n=8..10, and Theorem 2...")
    trees = generate_unlabeled_trees(12)
    oeis_counts = {4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106, 11: 235, 12: 551}
    alphas = [0.001, 0.1, 0.5, 0.9, 1.0, 1.1, 1.5, 2.0, 2.5, 3.5, 5.0, float("inf")]

    for n, exp_cnt in oeis_counts.items():
        check(len(trees[n]) == exp_cnt, f"Tree count at n={n}: got {len(trees[n])}")
        s_star = {a: star_entropy(n, a) for a in alphas}
        s_path = {a: entropy_from_eigs(path_eigs(n), a) for a in alphas}
        for edges in trees[n]:
            mu = pos_eigs_from_L(laplacian_from_edges(n, edges))
            for a in alphas:
                val = entropy_from_eigs(mu, a)
                check(val >= s_star[a] - 1e-11, f"Star lower bound n={n} alpha={a}")
                check(val <= s_path[a] + 1e-11, f"Path upper bound n={n} alpha={a}")

    # Exact GTS counts on n = 8, 9, 10 and monotonicity across alpha
    exp_gts = {8: 186, 9: 470, 10: 1244}
    gts_alphas = [0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0]
    total_gts = 0
    for n, exp_m in exp_gts.items():
        cnt = 0
        for edges in trees[n]:
            mu_T = pos_eigs_from_L(laplacian_from_edges(n, edges))
            moves = proper_gts_moves(n, edges)
            cnt += len(moves)
            for mv in moves:
                mu_Tp = pos_eigs_from_L(laplacian_from_edges(n, mv))
                for a in gts_alphas:
                    check(entropy_from_eigs(mu_Tp, a) < entropy_from_eigs(mu_T, a) - 1e-12,
                          f"GTS strict drop n={n} alpha={a}")
        check(cnt == exp_m, f"GTS count at n={n}: got {cnt}, expected {exp_m}")
        total_gts += cnt
    check(total_gts == 1900, f"Total GTS moves on n=8..10: {total_gts}")

    # Exact integer Theorem 2 verification: Tr(L(T)^k) = (1/2) W_{2k}(S(T)) and strict GTS increase for k=2,3,4,5
    for n in (6, 7, 8):
        for edges in trees[n]:
            L = laplacian_from_edges(n, edges).astype(np.int64)
            A_sub = subdivision_adj_int(n, edges)
            A2 = A_sub @ A_sub
            Lk = L.copy()
            A2k = A2.copy()
            tr_T = {}
            for k in (2, 3, 4, 5):
                Lk = Lk @ L
                A2k = A2k @ A2
                trL = int(np.trace(Lk))
                W2k = int(np.trace(A2k))
                check(2 * trL == W2k, f"Thm 2 identity n={n} k={k}")
                tr_T[k] = trL
            if n <= 7:
                for mv in proper_gts_moves(n, edges):
                    Lp = laplacian_from_edges(n, mv).astype(np.int64)
                    Lpk = Lp.copy()
                    for k in (2, 3, 4, 5):
                        Lpk = Lpk @ Lp
                        check(int(np.trace(Lpk)) > tr_T[k], f"Thm 2 strict GTS increase n={n} k={k}")
    print(f"  Verified 1,900 proper GTS moves on n=8..10 and exact integer subdivision traces.")
    print(f"  Module 4 passed (total checks: {CHECKS})")


# ---------------------------------------------------------------------------
# Module 5: Theorem 3 (Simplex-Ball l_alpha Maximization Lemma on [2, inf])
# ---------------------------------------------------------------------------

def module5_simplex_ball() -> None:
    print("[Module 5] Theorem 3 Simplex-Ball l_alpha lemma and alpha<2 collapse...")
    # Verify exact implicit derivatives and Phi'(t) = (y^alpha / (2(r-1))) h_alpha(r)
    for C in (0.35, 0.5, 0.7):
        for t in (1.0 / C + 0.5, 1.0 / C + 3.0, 10.0):
            def xy(tv: float) -> tuple[float, float]:
                y = (1.0 - math.sqrt((tv * C - 1.0) / (tv - 1.0))) / tv
                x = 1.0 - (tv - 1.0) * y
                return x, y

            x, y = xy(t)
            check(abs(x + (t - 1.0) * y - 1.0) < 1e-13, "x + (t-1)y = 1")
            check(abs(x * x + (t - 1.0) * y * y - C) < 1e-13, "x^2 + (t-1)y^2 = C")
            h = 1e-6
            xp, yp = xy(t + h)
            xm, ym = xy(t - h)
            dx_num = (xp - xm) / (2 * h)
            dy_num = (yp - ym) / (2 * h)
            dx_ex = y * y / (2.0 * (x - y))
            dy_ex = -y * (2.0 * x - y) / (2.0 * (t - 1.0) * (x - y))
            check(abs(dx_num - dx_ex) < 1e-9, "x'(t) exact")
            check(abs(dy_num - dy_ex) < 1e-9, "y'(t) exact")

            for alpha in (2.05, 2.5, 3.0, 5.0):
                phi_p = xp ** alpha + (t + h - 1.0) * (yp ** alpha)
                phi_m = xm ** alpha + (t - h - 1.0) * (ym ** alpha)
                dphi_num = (phi_p - phi_m) / (2 * h)
                r = x / y
                h_al = alpha * (r ** (alpha - 1.0)) - 2.0 * (alpha - 1.0) * r + (alpha - 2.0)
                dphi_ex = (y ** alpha) * h_al / (2.0 * (r - 1.0))
                check(abs(dphi_num - dphi_ex) < 1e-9, f"Phi'(t) exact alpha={alpha}")
                check(dphi_ex > 0.0, f"Phi'(t) > 0 alpha={alpha}")

    # Adversarial tests on K = {q in Delta_N : sum q_i^2 <= C_*(n)}
    rng = np.random.default_rng(20261210)
    for n in (4, 6, 10, 20):
        N = n - 1
        C = (n + 2.0) / (4.0 * N)
        p_star = star_eigs(n) / (2.0 * N)
        check(abs(float(np.sum(p_star ** 2)) - C) < 1e-14, f"C_*(n) at n={n}")
        targets = {a: float(np.sum(p_star ** a)) for a in (2.01, 2.5, 3.0, 5.0)}

        # Test all sparse two-level vectors with support k <= N
        for k in range(int(math.floor(1.0 / C)) + 1, N + 1):
            y = (1.0 - math.sqrt((k * C - 1.0) / (k - 1.0))) / k
            x = 1.0 - (k - 1) * y
            q = np.array([x] + [y] * (k - 1))
            for a, tval in targets.items():
                val = float(np.sum(q ** a))
                if k < N:
                    check(val < tval - 1e-12, f"Sparse support k={k}<N strictly worse n={n} a={a}")
                else:
                    check(abs(val - tval) < 1e-13, f"Full support matches star n={n} a={a}")

        # Random Dirichlet + sphere-projected vectors inside K
        for _ in range(500):
            # Mix uniform and sparse random vectors
            z = rng.exponential(scale=1.0, size=N)
            if rng.random() < 0.4:
                k_mask = rng.integers(2, N + 1)
                z[k_mask:] = 0.0
            q = z / np.sum(z)
            # If sum q^2 > C, mix with uniform u to hit sum q^2 = C
            u = np.full(N, 1.0 / N)
            if float(np.sum(q ** 2)) > C:
                dq = q - u
                t_scale = math.sqrt((C - 1.0 / N) / float(np.sum(dq ** 2)))
                q = u + t_scale * dq
            check(float(np.sum(q ** 2)) <= C + 1e-12, "Feasibility in K")
            for a, tval in targets.items():
                check(float(np.sum(q ** a)) <= tval + 1e-12, f"Thm 3 adversarial n={n} a={a}")

    # Confirm collapse of K at alpha = 1.5, n = 20
    n = 20
    N = 19
    C = (n + 2.0) / (4.0 * N)
    k = 4  # 1/C = 3.4545, so k = 4 is minimal support
    y = (1.0 - math.sqrt((k * C - 1.0) / (k - 1.0))) / k
    x = 1.0 - (k - 1) * y
    q_sparse = np.array([x] + [y] * (k - 1))
    s15_sparse = entropy_from_probs(q_sparse, 1.5)
    s15_star = star_entropy(n, 1.5)
    check(s15_sparse < 1.85 and s15_star > 2.24, f"alpha=1.5 collapse: {s15_sparse:.4f} < {s15_star:.4f}")
    print(f"  Module 5 passed (total checks: {CHECKS})")


# ---------------------------------------------------------------------------
# Module 6: Theorem 4 (Kirchhoff Variational Theorem & Tricyclic tau_min = 16)
# ---------------------------------------------------------------------------

def module6_kirchhoff_and_tricyclic() -> None:
    print("[Module 6] Theorem 4 Kirchhoff variational theorem and tricyclic tau_min=16...")
    # Adversarial tests on M(N, M, P) with M = 2N, P >= n
    rng = np.random.default_rng(20261211)
    alphas = (0.1, 0.5, 1.0, 1.5, 2.0, 3.0)
    for n in (5, 10, 20):
        N = n - 1
        M = 2.0 * N
        star_s = {a: star_entropy(n, a) for a in alphas}
        for _ in range(400):
            # Generate positive vector with sum = 2N and prod >= n
            # Start from star spectrum (n, 1, ..., 1) and apply random bistochastic mixing / small moves
            mu = np.ones(N, dtype=np.float64)
            mu[0] = float(n)
            # Random convex combination with uniform (2, ..., 2) plus random log-perturbations
            lam = rng.random()
            mu = (1.0 - lam) * mu + lam * 2.0
            # Apply random zero-sum pairwise transfers preserving positivity
            for _ in range(10):
                i, j = rng.choice(N, size=2, replace=False)
                delta = (rng.random() - 0.5) * 0.4 * min(mu[i], mu[j])
                mu[i] += delta
                mu[j] -= delta
            prod = float(np.prod(mu))
            if prod >= n - 1e-12:
                for a in alphas:
                    check(entropy_from_eigs(mu, a) >= star_s[a] - 1e-11, f"Thm 4 adversarial n={n} a={a}")

    # Exact Fraction check of tricyclic threshold (1 + 3/(n-1))^(n-1) vs 16
    for n in range(4, 21):
        val = Fraction(n + 2, n - 1) ** (n - 1)
        if n <= 18:
            check(val < 16, f"Tricyclic threshold < 16 at n={n}: {float(val):.6f}")
        else:
            check(val > 16, f"Tricyclic threshold > 16 at n={n}: {float(val):.6f}")
    check(abs(float(Fraction(20, 17) ** 17) - 15.844490) < 1e-5, "n=18 threshold")
    check(abs(float(Fraction(7, 6) ** 18) - 16.034012) < 1e-5, "n=19 threshold")

    # Exact spanning-tree counts for the four minimal simple 2-connected tricyclic types
    # 1. Theta(1, 2, 2, 2): 2 hubs (0,1), edge (0,1), and three length-2 paths via 2,3,4
    e_theta = [(0, 1), (0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1)]
    check(spanning_trees_exact(5, e_theta) == 20, "Theta(1,2,2,2) tau=20")
    # 2. Subdivided (4,3,3): triangle 0-1-2 with double edges on (0,1) via 3 and (0,2) via 4
    e_433 = [(0, 1), (0, 3), (3, 1), (0, 2), (0, 4), (4, 2), (1, 2)]
    check(spanning_trees_exact(5, e_433) == 21, "Subdivided (4,3,3) tau=21")
    # 3. Doubled C_4: 0-1 doubled via 4, 2-3 doubled via 5, single edges (0,2), (1,3)
    e_dc4 = [(0, 1), (0, 4), (4, 1), (2, 3), (2, 5), (5, 3), (0, 2), (1, 3)]
    check(spanning_trees_exact(6, e_dc4) == 30, "Doubled C_4 tau=30")
    # 4. K_4:
    e_K4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    check(spanning_trees_exact(4, e_K4) == 16, "K_4 tau=16")
    print(f"  Module 6 passed (total checks: {CHECKS})")


# ---------------------------------------------------------------------------
# Module 7: Exhaustive Connected Graphs n=4,5,6 & Threshold Graphs n=4..14
# ---------------------------------------------------------------------------

def is_connected(n: int, edges: list[tuple[int, int]]) -> bool:
    if len(edges) < n - 1:
        return False
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    vis = [False] * n
    vis[0] = True
    q = deque([0])
    cnt = 1
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                cnt += 1
                q.append(v)
    return cnt == n


def module7_exhaustive_connected_and_threshold() -> None:
    print("[Module 7] Exhaustive connected graphs n=4..6 and connected threshold graphs n=4..14...")
    # All connected graphs on n = 4, 5, 6 via bitmasks (deduplicated by rounded Laplacian spectrum)
    exp_spec_counts = {4: 6, 5: 21, 6: 110}
    test_alphas = [0.001, 0.01, 0.1, 0.5, 0.9, 1.0, 1.1, 1.5, 2.0, 2.5, 3.5, 5.0, 10.0, float("inf")]

    for n, exp_specs in exp_spec_counts.items():
        all_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        num_e = len(all_pairs)
        specs: dict[tuple, tuple[np.ndarray, int, int]] = {}
        min_tau_bi = 10**9
        min_tau_tri = 10**9
        for mask in range(1 << num_e):
            if mask.bit_count() < n - 1:
                continue
            edges = [all_pairs[i] for i in range(num_e) if (mask >> i) & 1]
            if not is_connected(n, edges):
                continue
            L = laplacian_from_edges(n, edges)
            mu = pos_eigs_from_L(L)
            key = tuple(round(float(x), 8) for x in mu)
            if key not in specs:
                m = len(edges)
                tau = int(round(float(np.prod(mu)) / n))
                specs[key] = (mu, m, tau)
                if m == n + 1:
                    min_tau_bi = min(min_tau_bi, tau)
                if m == n + 2:
                    min_tau_tri = min(min_tau_tri, tau)

        check(len(specs) == exp_specs, f"Distinct connected spectra at n={n}: got {len(specs)}")
        check(min_tau_bi == 8, f"Bicyclic tau_min at n={n}: {min_tau_bi}")
        check(min_tau_tri == 16, f"Tricyclic tau_min at n={n}: {min_tau_tri}")

        s_star = {a: star_entropy(n, a) for a in test_alphas}
        min_gap_a1 = float("inf")
        for mu, m, tau in specs.values():
            for a in test_alphas:
                val = entropy_from_eigs(mu, a)
                check(val >= s_star[a] - 1e-11, f"Connected n={n} a={a} star bound")
            gap1 = entropy_from_eigs(mu, 1.0) - s_star[1.0]
            if gap1 > 1e-10 and gap1 < min_gap_a1:
                min_gap_a1 = gap1
        if n == 4:
            check(abs(min_gap_a1 - 0.067251) < 1e-6, f"n=4 min gap {min_gap_a1}")
        if n == 6:
            check(abs(min_gap_a1 - 0.097349) < 1e-6, f"n=6 min gap {min_gap_a1}")

    # Exhaustive connected threshold graphs on n = 4..14
    # A connected threshold graph on n vertices is uniquely specified by a binary creation sequence
    # b_2, ..., b_n in {0, 1} with b_n = 1 (last vertex is dominating), giving 2^(n-2) connected threshold graphs.
    # Its Laplacian spectrum equals its conjugate degree sequence d^* exactly!
    thresh_alphas = [0.5, 1.0, 1.1, 1.5, 2.0]
    total_thresh = 0
    for n in range(4, 15):
        s_star = {a: star_entropy(n, a) for a in thresh_alphas}
        s_star_001 = star_entropy(n, 0.01)
        count = 1 << (n - 2)
        min_gap_14 = float("inf")
        viol_001 = 0
        for code in range(count):
            # Vertices 0..n-1; vertex 0 starts alone; for t=1..n-2 bit (t-1) decides isolating(0) or dominating(1);
            # vertex n-1 is dominating (1).
            deg = [0] * n
            for t in range(1, n):
                is_dom = 1 if t == n - 1 else ((code >> (t - 1)) & 1)
                if is_dom:
                    for u in range(t):
                        deg[u] += 1
                    deg[t] = t
            mu_pos = np.array(conjugate_degree_seq(deg), dtype=np.float64)
            # Sanity check: sum mu_pos == sum deg
            check(int(np.sum(mu_pos)) == sum(deg), "Threshold conjugate sum")
            for a in thresh_alphas:
                val = entropy_from_eigs(mu_pos, a)
                check(val >= s_star[a] - 1e-11, f"Threshold n={n} a={a} >= star")
            gap1 = entropy_from_eigs(mu_pos, 1.0) - s_star[1.0]
            if gap1 > 1e-10 and gap1 < min_gap_14:
                min_gap_14 = gap1
            if entropy_from_eigs(mu_pos, 0.01) < s_star_001 - 1e-12:
                viol_001 += 1
        total_thresh += count
        if n == 14:
            check(count == 4096, "n=14 connected threshold count")
            check(abs(min_gap_14 - 0.083535) < 1e-6, f"n=14 threshold min gap {min_gap_14}")
            check(viol_001 == 5, f"n=14 threshold violations at alpha=0.01: got {viol_001}")
            print(f"  Connected threshold graphs n=4..14 ({total_thresh} total; 4,096 at n=14): 0 violations on [0.5, 2.0]; {viol_001} violations at alpha=0.01 for n=14.")
    print(f"  Module 7 passed (total checks: {CHECKS})")


# ---------------------------------------------------------------------------
# Module 8: Theorem 5 (Rank-One Stieltjes Update & K_{2,n-2}+e)
# ---------------------------------------------------------------------------

def module8_rank_one_update() -> None:
    print("[Module 8] Theorem 5 rank-one Stieltjes update and K_{2,n-2}+e...")

    def verify_edge_add(label: str, n: int, edges: list[tuple[int, int]], new_edge: tuple[int, int]) -> None:
        L = laplacian_from_edges(n, edges)
        L2 = laplacian_from_edges(n, edges + [new_edge])
        evals, evecs = np.linalg.eigh(L)
        evals = np.where(evals < 1e-12, 0.0, evals)
        b = np.zeros(n, dtype=np.float64)
        b[new_edge[0]] = 1.0
        b[new_edge[1]] = -1.0
        proj2 = (evecs.T @ b) ** 2

        def Re(t: np.ndarray) -> np.ndarray:
            return np.sum(proj2[:, None] / (t[None, :] + evals[:, None]), axis=0)

        def F_ratio(t: np.ndarray) -> np.ndarray:
            # Stable log((1 + 2/t)/(1 + R_e(t))) without large-t cancellation
            t = np.asarray(t, dtype=np.float64)
            out = np.empty_like(t)
            large = t > 100.0
            if np.any(~large):
                ts = t[~large]
                out[~large] = np.log((1.0 + 2.0 / ts) / (1.0 + Re(ts)))
            if np.any(large):
                tl = t[large]
                re = Re(tl)
                diff = np.sum((proj2 * evals)[:, None] / (tl[None, :] * (tl[None, :] + evals[:, None])), axis=0)
                out[large] = diff + log1p_minus_x(2.0 / tl) - log1p_minus_x(re)
            return out

        mu1 = np.sort(evals)[::-1]
        mu1_pos = mu1[mu1 > 1e-12]
        mu2 = np.sort(np.linalg.eigvalsh(L2))[::-1]
        mu2_pos = mu2[mu2 > 1e-12]
        m = len(edges)

        # alpha = 1 Holevo deficit
        Ie = quad_stieltjes_pos(F_ratio, 1.0, tail_power=2.0)
        q = 1.0 / (m + 1.0)
        hb = -q * math.log2(q) - (1.0 - q) * math.log2(1.0 - q)
        S_G = entropy_from_eigs(mu1_pos, 1.0)
        S_Ge = entropy_from_eigs(mu2_pos, 1.0)
        rhs = (m / (m + 1.0)) * S_G + hb - Ie / ((2 * m + 2) * math.log(2.0))
        check(abs(S_Ge - rhs) < 1e-12, f"{label} alpha=1 Holevo err={abs(S_Ge - rhs)}")

        # alpha = 0.5
        I05 = quad_stieltjes_pos(lambda t: np.log1p(Re(t)), 0.5, tail_power=1.0)
        lhs05 = float(np.sum(mu2_pos ** 0.5) - np.sum(mu1_pos ** 0.5))
        rhs05 = (0.5 * math.sin(0.5 * math.pi) / math.pi) * I05
        check(abs(lhs05 - rhs05) < 1e-11, f"{label} alpha=0.5 err={abs(lhs05 - rhs05)}")

        # alpha = 1.5
        I15 = quad_stieltjes_pos(F_ratio, 1.5, tail_power=2.0)
        lhs15 = float(np.sum(mu2_pos ** 1.5) - np.sum(mu1_pos ** 1.5))
        rhs15 = (2.0 ** 1.5) + (1.5 * math.sin(0.5 * math.pi) / math.pi) * I15
        check(abs(lhs15 - rhs15) < 1e-11, f"{label} alpha=1.5 err={abs(lhs15 - rhs15)}")

    # Internal edge: K_{2,6} + e (hubs 0,1; leaves 2..7)
    e_k26 = [(h, v) for h in (0, 1) for v in range(2, 8)]
    verify_edge_add("Internal K_{2,6}+e", 8, e_k26, (0, 1))
    # Bridge / pendant edge: P_5 union K_1 + edge (4, 5)
    e_p5 = [(0, 1), (1, 2), (2, 3), (3, 4)]
    verify_edge_add("Bridge P_5+K_1+e", 6, e_p5, (4, 5))

    # Closed-form analysis of K_{2,n-2}+e
    Ie8 = 8.0 * math.log(8.0) - 6.0 * math.log(6.0) - 2.0 * math.log(2.0)
    check(abs((2.0 * math.log(2.0) + Ie8) - 5.884976) < 1e-6, "n=8 2 ln 2 + I_e")

    peak_n, peak_drop = None, 0.0
    for n in range(4, 30):
        # K_{2,n-2}: eigs {n, n-2, 2^(n-3), 0}; K_{2,n-2}+e: {n, n, 2^(n-3), 0}
        mu_before = np.array([float(n), float(n - 2)] + [2.0] * (n - 3))
        mu_after = np.array([float(n), float(n)] + [2.0] * (n - 3))
        d1 = entropy_from_eigs(mu_after, 1.0) - entropy_from_eigs(mu_before, 1.0)
        if d1 < peak_drop:
            peak_drop = d1
            peak_n = n
        if n == 5:
            check(abs(d1 - (-0.024798)) < 1e-6, f"K_{{2,3}}+e drop {d1}")
        if n == 9:
            check(abs(d1 - (-0.053105)) < 1e-6, f"K_{{2,7}}+e peak drop {d1}")
        for a in (0.5, 1.0, 1.5, 2.0):
            da = entropy_from_eigs(mu_after, a) - entropy_from_eigs(mu_before, a)
            if n >= 5:
                check(da < 0.0, f"K_{{2,n-2}}+e negative at n={n}, a={a}")
        d5 = entropy_from_eigs(mu_after, 5.0) - entropy_from_eigs(mu_before, 5.0)
        if n >= 7:
            check(d5 < 0.0, f"K_{{2,n-2}}+e negative at n={n}, a=5")
        else:
            check(d5 > 0.0, f"K_{{2,n-2}}+e positive at n={n}, a=5")
        dinf = entropy_from_eigs(mu_after, float("inf")) - entropy_from_eigs(mu_before, float("inf"))
        check(dinf > 0.0, f"K_{{2,n-2}}+e S_inf increases at n={n}")
    check(peak_n == 9, f"Peak drop at n={peak_n}")
    print(f"  Module 8 passed (total checks: {CHECKS})")


# ---------------------------------------------------------------------------
# Module 9: Spectral-Moment No-Go Barrier (PinDS and 4-Invariant p_syn)
# ---------------------------------------------------------------------------

def pinds_graph(k: int, r1: int, r2: int) -> tuple[int, list[tuple[int, int]]]:
    # PinDS(k, r1, r2): k-clique on 0..k-1; hub1 = 0 has r1 leaves; hub2 = k adjacent to 0 with r2 leaves
    n = k + 1 + r1 + r2
    edges = [(i, j) for i in range(k) for j in range(i + 1, k)]
    hub1 = 0
    hub2 = k
    edges.append((hub1, hub2))
    cur = k + 1
    for _ in range(r1):
        edges.append((hub1, cur))
        cur += 1
    for _ in range(r2):
        edges.append((hub2, cur))
        cur += 1
    check(cur == n, "PinDS vertex count")
    return n, edges


def min_entropy_3inv_two_level(n: int, C2: float, C3: float, cap: float) -> float:
    # Constructive feasible two-level/three-level upper bound on min S(p) subject to:
    # sum p_i = 1, sum p_i^2 = C2, sum p_i^3 <= C3, 0 <= p_i <= cap
    best = float("inf")
    N = n - 1
    # Two-level (r copies of x, s copies of y, rest 0)
    for r in range(1, N):
        for s in range(1, N - r + 1):
            # r x + s y = 1, r x^2 + s y^2 = C2
            disc = r * s * ((r + s) * C2 - 1.0)
            if disc < 0.0:
                continue
            sq = math.sqrt(disc)
            for sign in (1.0, -1.0):
                x = (r + sign * sq) / (r * (r + s))
                y = (1.0 - r * x) / s
                if 0.0 <= x <= cap + 1e-12 and 0.0 <= y <= cap + 1e-12:
                    if r * (x ** 3) + s * (y ** 3) <= C3 + 1e-12:
                        ent = 0.0
                        if x > 0.0:
                            ent -= r * x * math.log2(x)
                        if y > 0.0:
                            ent -= s * y * math.log2(y)
                        if ent < best:
                            best = ent
    return best


def module9_nogo_barrier() -> None:
    print("[Module 9] Spectral-moment no-go barrier (PinDS and 4-invariant p_syn)...")
    # Part 1: PinDS(4, 7, 8) (n=20) and PinDS(6, 21, 22) (n=50)
    specs_pinds = [
        ((4, 7, 8), 0.9872, -0.22429, -0.27875, +0.41614, 2.7719, 2.9732),
        ((6, 21, 22), 0.1447, -0.56236, -0.21525, +0.55425, 3.1782, 3.7352),
    ]
    for (k, r1, r2), exp_ratio, exp_s2, exp_gmb, exp_true, exp_3inv, exp_star in specs_pinds:
        n, edges = pinds_graph(k, r1, r2)
        m = len(edges)
        L = laplacian_from_edges(n, edges)
        mu = pos_eigs_from_L(L)
        p = mu / (2.0 * m)
        tau = k ** (k - 2)
        check(spanning_trees_exact(n, edges) == tau, f"PinDS({k},{r1},{r2}) tau")
        ratio = tau / ((m / (n - 1)) ** (n - 1))
        s_star = star_entropy(n, 1.0)
        s2_gap = entropy_from_probs(p, 2.0) - s_star
        deg = [int(round(L[i, i])) for i in range(n)]
        d_conj = np.array(conjugate_degree_seq(deg), dtype=np.float64)
        gmb_gap = entropy_from_eigs(d_conj, 1.0) - s_star
        true_gap = entropy_from_probs(p, 1.0) - s_star

        check(abs(ratio - exp_ratio) < 1e-4, f"PinDS ratio {ratio:.4f}")
        check(abs(s2_gap - exp_s2) < 1e-5, f"PinDS S2 gap {s2_gap:.5f}")
        check(abs(gmb_gap - exp_gmb) < 1e-5, f"PinDS GMB gap {gmb_gap:.5f}")
        check(abs(true_gap - exp_true) < 1e-5, f"PinDS true gap {true_gap:.5f}")
        check(abs(s_star - exp_star) < 1e-4, f"S(K_{{1,n-1}}) {s_star:.4f}")

        C2 = float(np.sum(p ** 2))
        C3 = float(np.sum(p ** 3))
        cap = n / (2.0 * m)
        lb3 = min_entropy_3inv_two_level(n, C2, C3, cap)
        check(lb3 < s_star, f"3-inv min {lb3:.4f} < S(star) {s_star:.4f}")
        check(abs(lb3 - exp_3inv) < 2e-3, f"3-inv min value {lb3:.4f} vs {exp_3inv:.4f}")

    # Part 2: Exact 4-invariant 3-level synthetic spectrum p_syn matching Pin(63, 1937) (n=2000)
    n = 2000
    k = 63
    N = n - 1
    m = k * (k - 1) // 2 + (n - k)
    check(m == 3890, f"m(Pin(63,1937)) = {m}")
    two_m = 2.0 * m
    C2 = (n * n + (k - 2) * k * k + (n - k)) / (two_m ** 2)
    log_prod_target = math.log(n) + (k - 2) * math.log(k) - N * math.log(two_m)
    cap = n / two_m
    check(abs(cap - 0.257069) < 1e-6, f"Anderson-Morley cap {cap}")

    # Solve 3-level system: r=7 copies of x3, s=15 copies of x2, t=1977 copies of x1
    r, s, t = 7, 15, N - 22
    # Newton's method on (x1, x2, x3) for:
    # f1 = t*x1 + s*x2 + r*x3 - 1 = 0
    # f2 = t*x1^2 + s*x2^2 + r*x3^2 - C2 = 0
    # f3 = t*ln(x1) + s*ln(x2) + r*ln(x3) - log_prod_target = 0
    x1, x2, x3 = 1.5156e-4, 7.2999e-8, 0.10005084
    for _ in range(30):
        F = np.array([
            t * x1 + s * x2 + r * x3 - 1.0,
            t * x1 * x1 + s * x2 * x2 + r * x3 * x3 - C2,
            t * math.log(x1) + s * math.log(x2) + r * math.log(x3) - log_prod_target,
        ])
        J = np.array([
            [t, s, r],
            [2 * t * x1, 2 * s * x2, 2 * r * x3],
            [t / x1, s / x2, r / x3],
        ])
        dx = np.linalg.solve(J, -F)
        x1 += float(dx[0])
        x2 += float(dx[1])
        x3 += float(dx[2])

    check(x1 > 0 and x2 > 0 and x3 > 0 and x3 <= cap, "p_syn positivity and AM cap")
    check(abs(t * x1 + s * x2 + r * x3 - 1.0) < 1e-13, "p_syn trace=1")
    check(abs(t * x1 * x1 + s * x2 * x2 + r * x3 * x3 - C2) < 1e-14, "p_syn Tr(rho^2)=C2")
    log_prod_err = abs(t * math.log(x1) + s * math.log(x2) + r * math.log(x3) - log_prod_target)
    check(log_prod_err < 1e-10, f"p_syn log-product error {log_prod_err:.2e}")

    S_syn = -(t * x1 * math.log2(x1) + s * x2 * math.log2(x2) + r * x3 * math.log2(x3))
    S_star_2000 = star_entropy(n, 1.0)
    S_pin_2000 = pin_entropy(n, k, 1.0)
    deficit_2000 = S_syn - S_star_2000
    check(abs(S_star_2000 - 6.479428) < 1e-6, f"S(K_{{1,1999}})={S_star_2000}")
    check(abs(S_pin_2000 - 7.154056) < 1e-6, f"S(Pin(63,1937))={S_pin_2000}")
    check(abs(S_syn - 6.127849) < 1e-6, f"S(p_syn)={S_syn}")
    check(abs(deficit_2000 - (-0.351578)) < 1e-6, f"deficit={deficit_2000}")

    # Brouwer k=7 ceiling vs p_syn top-7 mass
    brouwer_7 = 0.5 + 7 * 8 / (4.0 * m)
    top7_mass = 7.0 * x3
    check(abs(brouwer_7 - 0.503599) < 1e-6, f"Brouwer k=7 ceiling {brouwer_7}")
    check(top7_mass > 0.7003 and top7_mass > brouwer_7, f"p_syn violates Brouwer: {top7_mass:.4f} > {brouwer_7:.6f}")

    # Part 3: Two-level synthetic deficits at n = 10,000 and n = 50,000 (k = round(sqrt(2n)), r = 8)
    for n_big, exp_def in ((10000, -0.9850), (50000, -1.3548)):
        k_big = int(round(math.sqrt(2.0 * n_big)))
        N_big = n_big - 1
        m_big = k_big * (k_big - 1) // 2 + (n_big - k_big)
        two_m_b = 2.0 * m_big
        C2_b = (n_big ** 2 + (k_big - 2) * (k_big ** 2) + (n_big - k_big)) / (two_m_b ** 2)
        log_prod_pin = math.log(n_big) + (k_big - 2) * math.log(k_big) - N_big * math.log(two_m_b)
        cap_b = n_big / two_m_b

        r_big = 8
        s_big = N_big - r_big
        sq = math.sqrt(r_big * s_big * (N_big * C2_b - 1.0))
        xh = (r_big + sq) / (r_big * N_big)
        xl = (1.0 - r_big * xh) / s_big
        check(0.0 < xl < xh <= cap_b, f"2-level feasibility n={n_big}")
        log_prod_syn = r_big * math.log(xh) + s_big * math.log(xl)
        check(log_prod_syn > log_prod_pin, f"2-level strictly larger det n={n_big}")
        S_2lvl = -(r_big * xh * math.log2(xh) + s_big * xl * math.log2(xl))
        def_b = S_2lvl - star_entropy(n_big, 1.0)
        check(abs(def_b - exp_def) < 5e-4, f"n={n_big} 2-level deficit {def_b:.4f} vs {exp_def:.4f}")
    print(f"  Module 9 passed (total checks: {CHECKS})")


def main() -> None:
    print("==========================================================================")
    print("Clean-Room Verification Suite: Dairyko et al. (2017) Graph Entropies")
    print("==========================================================================")
    module1_baseline_and_double_stars()
    module2_pineapples()
    module3_stieltjes_and_sharpness()
    module4_trees_and_gts()
    module5_simplex_ball()
    module6_kirchhoff_and_tricyclic()
    module7_exhaustive_connected_and_threshold()
    module8_rank_one_update()
    module9_nogo_barrier()
    print("==========================================================================")
    print(f"ALL MODULES PASSED: {CHECKS}/{CHECKS} checks verified, 0 failures.")
    print("==========================================================================")


if __name__ == "__main__":
    main()
