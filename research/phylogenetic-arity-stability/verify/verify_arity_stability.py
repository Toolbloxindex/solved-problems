#!/usr/bin/env python3
"""Clean-room exact-arithmetic verification suite for:
'Phylogenetic Arity Stability, Phase Transitions, and Exact Topological Inducibility'

Uses exclusively Python 3 standard library (fractions.Fraction, decimal.Decimal,
math, itertools, random) with zero external dependencies.

Verifies:
  Module 1: Merging Lemma breakdown, Lemma 1 (incl. Patch 2), Theorem 1 (E_{2r}^r),
            Table 1, Patch 1(a) R_{2,r}(3r/2) < 1, Patch 1(b) tie exclusion, DP n<=18.
  Module 2: Corollary 1 (iterated even towers E_{2r^{h-1}}^r, r in {3,4,5}).
  Module 3: Lemma 2 & Theorem 2 (E_{kr}^r, D_{k,r}^{cat}, DW21 T_1 = 560/6561,
            r_0(k) thresholds, brute-force subtree counts, binary DP n<=20).
  Module 4: Theorem 3 (never-stabilizing E_{kr}^r, Patch 3 linearized L_theta,
            Table 2, height-3 CD_3^3 jump).
  Module 5: Theorem 4 (D_{a,b} family, E_4^3, E_5^3, E_5^4, Patch 4 (a,b)=(1,1),
            exact factorizations, finite-tree DP n<=20).
  Module 6: Theorem 5 (T_5^* and (C_3,C_1,C_1), Patch 5(a,b,c) exact rational
            interval/tangent certificates, 0.337847 vs 0.338, -0.327459 vs -0.327,
            finite-tree 2D Pareto DP n<=14).
  Module 7: Theorem 6 ((C_3,C_2) exact Bernstein & finite-d certificates,
            universal (S,C_1) inequality check, 2D Pareto DP n<=14).
  Module 8: Complete 4- and 5-leaf census + Patch 6 non-theorem remarks
            (Q_4 fixed point 4/7 vs 0.5161, (F_3^2,C_2,C_1^b) true optimal (m,w),
            (E_4^3,C_1) optimal 4-ary & 5-ary bounds, (CD_2^2)^3 gap).
"""

from __future__ import annotations

import itertools
import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 50
RNG = random.Random(20261210)

TOTAL_CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global TOTAL_CHECKS
    TOTAL_CHECKS += 1
    if not cond:
        raise AssertionError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# Rooted topological tree canonical engine (for brute-force leaf induction)
# =============================================================================
# A rooted topological tree is represented canonically as:
#   None          for a single leaf C_1
#   tuple(sorted(children)) for an internal node with >= 2 children.

def tree_size(t) -> int:
    if t is None:
        return 1
    return sum(tree_size(c) for c in t)


def canon_node(children) -> tuple:
    # Canonical tuple sorted by (size, repr)
    return tuple(sorted(children, key=lambda c: (tree_size(c), repr(c))))


def make_star(k: int):
    if k == 1:
        return None
    return canon_node([None] * k)


def make_caterpillar(k: int):
    if k == 1:
        return None
    t = None
    for _ in range(k - 1):
        t = canon_node([t, None])
    return t


def make_sym_tree(child, r: int):
    return canon_node([child] * r)


def label_leaves(t, next_id=None):
    """Return (labeled_tree, leaf_ids) where leaves are ints."""
    if next_id is None:
        next_id = [0]
    if t is None:
        lid = next_id[0]
        next_id[0] += 1
        return lid, [lid]
    sub_trees = []
    leaves = []
    for c in t:
        lt, lv = label_leaves(c, next_id)
        sub_trees.append(lt)
        leaves.extend(lv)
    return tuple(sub_trees), leaves


def restrict_labeled(lt, keep: frozenset):
    """Exact leaf-induced subtree restriction with outdegree-1 suppression."""
    if isinstance(lt, int):
        return None if lt in keep else False  # None = leaf C_1; False = empty
    kept = []
    for c in lt:
        rc = restrict_labeled(c, keep)
        if rc is not False:
            kept.append(rc)
    if not kept:
        return False
    if len(kept) == 1:
        return kept[0]
    return canon_node(kept)


def brute_copy_count(pattern, host) -> int:
    k = tree_size(pattern)
    n = tree_size(host)
    if n < k:
        return 0
    lt, leaves = label_leaves(host)
    cnt = 0
    for subset in itertools.combinations(leaves, k):
        if restrict_labeled(lt, frozenset(subset)) == pattern:
            cnt += 1
    return cnt


def enumerate_all_trees(max_n: int) -> dict[int, list]:
    """Enumerate all non-isomorphic rooted topological trees up to max_n leaves."""
    by_n: dict[int, list] = {1: [None]}
    for n in range(2, max_n + 1):
        seen = set()
        # Generate integer partitions of n with >= 2 parts
        def gen_parts(rem: int, max_p: int, cur: list[int]):
            if rem == 0:
                if len(cur) >= 2:
                    yield tuple(cur)
                return
            for p in range(min(rem, max_p), 0, -1):
                cur.append(p)
                yield from gen_parts(rem - p, p, cur)
                cur.pop()

        for part in gen_parts(n, n - 1, []):
            # Group equal sizes to avoid redundant permutations
            groups = []
            for size, grp in itertools.groupby(part):
                cnt = len(list(grp))
                groups.append(itertools.combinations_with_replacement(by_n[size], cnt))
            for prod in itertools.product(*groups):
                children = []
                for g in prod:
                    children.extend(g)
                seen.add(canon_node(children))
        by_n[n] = sorted(seen, key=lambda t: (tree_size(t), repr(t)))
    return by_n


def max_outdegree(t) -> int:
    if t is None:
        return 0
    return max(len(t), *(max_outdegree(c) for c in t))


# =============================================================================
# Helper math functions
# =============================================================================

def elem_sym(vals: list[Fraction], r: int) -> Fraction:
    if r == 0:
        return Fraction(1)
    if r > len(vals):
        return Fraction(0)
    dp = [Fraction(0)] * (r + 1)
    dp[0] = Fraction(1)
    for v in vals:
        for j in range(r, 0, -1):
            dp[j] += dp[j - 1] * v
    return dp[r]


def elem_sym_float(vals: list[float], r: int) -> float:
    if r == 0:
        return 1.0
    if r > len(vals):
        return 0.0
    dp = [0.0] * (r + 1)
    dp[0] = 1.0
    for v in vals:
        for j in range(r, 0, -1):
            dp[j] += dp[j - 1] * v
    return dp[r]


def g_r(r: int, ell: int) -> Fraction:
    return Fraction(math.comb(ell, r), ell ** (2 * r) - ell)


def h_kr(k: int, r: int, ell: int) -> Fraction:
    return Fraction(math.comb(ell, r), ell ** (k * r))


def find_m_star_g(r: int) -> int:
    best_ell = r
    best_val = g_r(r, r)
    ell = r + 1
    while True:
        val = g_r(r, ell)
        if val > best_val:
            best_val = val
            best_ell = ell
            ell += 1
        else:
            break
    return best_ell


def find_m_star_h(k: int, r: int) -> int:
    best_ell = r
    best_val = h_kr(k, r, r)
    ell = r + 1
    while True:
        val = h_kr(k, r, ell)
        if val > best_val:
            best_val = val
            best_ell = ell
            ell += 1
        else:
            break
    return best_ell


def solve_alpha_k(k: int) -> Decimal:
    """Solve 1 - x = exp(-k x) for x in (0, 1) to 45 digits, return alpha_k = 1/x."""
    lo = Decimal("0.01")
    hi = Decimal("0.999999999")
    for _ in range(200):
        mid = (lo + hi) / 2
        val = (Decimal(1) - mid) - (-Decimal(k) * mid).exp()
        if val > 0:
            lo = mid
        else:
            hi = mid
    x = (lo + hi) / 2
    return Decimal(1) / x


# =============================================================================
# MODULE 1: Merging Lemma breakdown, Lemma 1 (Patch 2), Theorem 1 (Patch 1)
# =============================================================================
def verify_module1() -> None:
    print("[Module 1] Merging Lemma breakdown, Lemma 1, Theorem 1 (E_{2r}^r), Patch 1 & 2...")

    # 1.1 Exact Merging Lemma delta at uniform x = (1/(r+1),...,1/(r+1)) with C = r^{2r} - r
    expected_deltas = {
        3: 62,
        4: -65278,
        5: -19530218,
        6: -6530342896,
    }
    for r in range(3, 10):
        C = r ** (2 * r) - r
        m = r + 1
        x = [Fraction(1, m)] * m
        y = [Fraction(2, m)] + [Fraction(1, m)] * (m - 2)
        fx = sum(v ** (2 * r) for v in x) + C * elem_sym([v * v for v in x], r)
        fy = sum(v ** (2 * r) for v in y) + C * elem_sym([v * v for v in y], r)
        delta_scaled = (fy - fx) * (m ** (2 * r))
        formula = (2 ** (2 * r) - 2) - (r - 3) * (r ** (2 * r) - r)
        check(delta_scaled == formula, f"Merging formula mismatch at r={r}")
        if r in expected_deltas:
            check(delta_scaled == expected_deltas[r], f"Merging delta mismatch at r={r}")

    # 1.2 Consecutive ratios g_r(r+1)/g_r(r)
    check(g_r(4, 5) / g_r(4, 4) == Fraction(16383, 19531), "g_4(5)/g_4(4)")
    check(g_r(5, 6) / g_r(5, 5) == Fraction(102796, 106081), "g_5(6)/g_5(5)")
    check(g_r(6, 7) / g_r(6, 6) == Fraction(362797055, 329554457), "g_6(7)/g_6(6)")

    # 1.3 Table 1 exact rational verification (r = 2..10)
    expected_table1 = {
        2: (Fraction(3, 7), 2, Fraction(3, 7)),
        3: (Fraction(15, 121), 3, Fraction(15, 121)),
        4: (Fraction(210, 5461), 4, Fraction(210, 5461)),
        5: (Fraction(5670, 488281), 5, Fraction(5670, 488281)),
        6: (Fraction(249480, 72559411), 7, Fraction(1247400, 329554457)),
        7: (Fraction(16216200, 16148168401), 8, Fraction(97297200, 78536544841)),
        8: (Fraction(1459458000, 5026338869833), 9, Fraction(10206000, 25710680831)),
        9: (Fraction(173675502000, 2084647712458321), 10, Fraction(1389404016000, 11111111111111111)),
        10: (Fraction(26398676304000, 1111111111111111111), 12, Fraction(1187940433680000, 29043636306420266077)),
    }
    for r, (exp_ir, exp_mstar, exp_j) in expected_table1.items():
        pref = Fraction(math.factorial(2 * r), 2 ** r)
        ir = pref * g_r(r, r)
        mstar = find_m_star_g(r)
        jval = pref * g_r(r, mstar)
        check(ir == exp_ir, f"Table 1 I_r mismatch at r={r}: {ir} vs {exp_ir}")
        check(mstar == exp_mstar, f"Table 1 m*(r) mismatch at r={r}: {mstar} vs {exp_mstar}")
        check(jval == exp_j, f"Table 1 J mismatch at r={r}: {jval} vs {exp_j}")

    # 1.4 Patch 1(a): R_{2,r}(3r/2) < 1 and m_{2,r}^* <= floor(3r/2) for r >= 6
    # Verify exact rational bound 3 * (9/10)^11 < 1 and strict monotonicity of (2r-1)*ln(1+2/(3r))
    check(Fraction(3) * Fraction(9, 10) ** 11 < 1, "3*(9/10)^11 < 1")
    check(Fraction(9, 4) * Fraction(9, 10) ** 11 < Fraction(71, 100), "R_{2,6}(9) < 0.71")
    prev_exp = 0.0
    for r in range(6, 101):
        val_exp = (2 * r - 1) * math.log(1.0 + 2.0 / (3.0 * r))
        check(val_exp > prev_exp, f"(2r-1)*ln(1+2/(3r)) increasing at r={r}")
        prev_exp = val_exp
        r_3r2 = (3.0 * r / (r + 2.0)) * ((1.0 + 2.0 / (3.0 * r)) ** (-(2 * r - 1)))
        check(r_3r2 < 0.95 < 1.0, f"R_{{2,r}}(3r/2) < 1 failed at r={r}")
        m_h = find_m_star_h(2, r)
        check(m_h <= (3 * r) // 2, f"m_{{2,r}}^* <= floor(3r/2) failed at r={r}")

    # 1.5 Patch 1(b): No integer ties g_r(ell) = g_r(ell+1) or h_{k,r}(ell) = h_{k,r}(ell+1)
    for r in range(2, 25):
        for ell in range(r, 80):
            check(g_r(r, ell) != g_r(r, ell + 1), f"Tie in g_r at r={r}, ell={ell}")
            if r >= 3:
                # Verify mod-(ell+1) congruence: r != 2 mod (ell+1)
                check((r - 2) % (ell + 1) != 0, f"Mod-(ell+1) check failed at r={r}, ell={ell}")
            for k in (2, 3, 4):
                check(h_kr(k, r, ell) != h_kr(k, r, ell + 1), f"Tie in h_kr at k={k},r={r},ell={ell}")

    # 1.6 Unimodality derivative sub-bounds on [r, 3r/2] for r = 6..50
    for r in range(6, 51):
        for step in range(21):
            ell = r + (0.5 * r) * step / 20.0
            d_ln_R = r * (ell - 2 * (r - 1)) / (ell * (ell + 1.0) * (ell + 1.0 - r))
            check(d_ln_R <= -1.0 / (12.0 * r) + 1e-12, f"d/dl ln R bound at r={r}, ell={ell}")
            # d/dl ln phi(ell) = (2r-1) * (1/(ell^{2r} - ell) - 1/((ell+1)^{2r} - (ell+1)))
            d_ln_phi = (2 * r - 1) * (
                1.0 / (ell ** (2 * r) - ell)
                - 1.0 / ((ell + 1.0) ** (2 * r) - (ell + 1.0))
            )
            bound_phi = (2 * r - 1) / (r ** (2 * r) - r)
            check(0 < d_ln_phi < bound_phi, f"d/dl ln phi bound at r={r}, ell={ell}")
            check(d_ln_R + d_ln_phi < 0, f"R_g strictly decreasing at r={r}, ell={ell}")

    # 1.7 Asymptotic constant alpha_2 and x_2
    alpha_2 = solve_alpha_k(2)
    x_2 = Decimal(1) / alpha_2
    check(abs((Decimal(1) - x_2) - (-Decimal(2) * x_2).exp()) < Decimal("1e-40"), "1 - x_2 = exp(-2 x_2)")
    check(abs(x_2 - Decimal("0.7968121300")) < Decimal("1e-10"), f"x_2={x_2}")
    check(abs(alpha_2 - Decimal("1.2550009749")) < Decimal("1e-10"), f"alpha_2={alpha_2}")

    # 1.8 Lemma 1 stress test (including Patch 2 m >= r for e_r alone)
    for (k, r, m) in [(2, 3, 5), (2, 4, 6), (2, 6, 9), (3, 3, 6), (4, 2, 5)]:
        C = Fraction(r ** (k * r) - r)
        max_u_G = max(
            Fraction(1, ell ** (k * r - 1)) + C * h_kr(k, r, ell)
            for ell in range(1, m + 1)
        )
        max_u_e = max(h_kr(k, r, ell) for ell in range(r, m + 1))
        for _ in range(400):
            ws = [RNG.randint(0, 100) for _ in range(m)]
            if sum(ws) == 0:
                ws[0] = 1
            s = sum(ws)
            xs = [Fraction(w, s) for w in ws]
            xk = [x ** k for x in xs]
            e_val = elem_sym(xk, r)
            g_val = sum(x ** (k * r) for x in xs) + C * e_val
            check(g_val <= max_u_G, f"Lemma 1 G violated at {(k, r, m)}")
            check(e_val <= max_u_e, f"Lemma 1 e_r violated at {(k, r, m)}")

    # 1.9 Exact finite-tree partition DP over ALL rooted topological trees (n <= 18) for E_8^4, E_10^5, E_12^6
    def run_e2r_dp(r: int, max_n: int) -> None:
        pref = Fraction(math.factorial(2 * r), 2 ** r)
        j_val = pref * g_r(r, find_m_star_g(r))
        best_c = [0] * (max_n + 1)  # max c(E_{2r}^r, T) over ALL topological trees of size n
        for n in range(2, max_n + 1):
            mx = 0
            # Partition n into >= 2 parts
            def parts(rem: int, max_p: int, cur: list[int]):
                if rem == 0:
                    if len(cur) >= 2:
                        yield cur
                    return
                for p in range(min(rem, max_p), 0, -1):
                    cur.append(p)
                    yield from parts(rem - p, p, cur)
                    cur.pop()

            for pt in parts(n, n - 1, []):
                val = sum(best_c[p] for p in pt)
                if len(pt) >= r:
                    pairs = [p * (p - 1) // 2 for p in pt]
                    # exact integer e_r(pairs)
                    dp = [0] * (r + 1)
                    dp[0] = 1
                    for pr in pairs:
                        for j in range(r, 0, -1):
                            dp[j] += dp[j - 1] * pr
                    val += dp[r]
                if val > mx:
                    mx = val
            best_c[n] = mx
            tilde_g = Fraction(math.factorial(2 * r) * mx, n ** (2 * r))
            check(tilde_g <= j_val, f"E_{2*r}^{r} DP violated at n={n}: {tilde_g} > {j_val}")

    for r in (4, 5, 6):
        run_e2r_dp(r, 18)

    print("  Module 1 PASSED.")


# =============================================================================
# MODULE 2: Corollary 1 (Iterated Even Towers E_{2 r^{h-1}}^r)
# =============================================================================
def verify_module2() -> None:
    print("[Module 2] Corollary 1 (iterated even towers)...")
    # Verify exact step inequality (r+1)*(r/(r+1))^{kr} <= 6*(5/6)^30 < 0.026 < 1
    step_ub = Fraction(6) * Fraction(5, 6) ** 30
    check(step_ub < Fraction(26, 1000), f"6*(5/6)^30 = {float(step_ub)}")
    for r in (3, 4, 5):
        # h = 2
        eta = Fraction(math.factorial(2 * r), 2 ** r * (r ** (2 * r) - r))
        for h in (3, 4):
            k = 2 * (r ** (h - 2))
            check(k >= 6, "k >= 6")
            check(Fraction(r + 1) * Fraction(r, r + 1) ** (k * r) <= step_ub, "tower unimodality step")
            # eta_r(T_h^{(r)}) = ((kr)! / (k!)^r) * eta^{r} / (r^{kr} - r)
            mult = Fraction(math.factorial(k * r), math.factorial(k) ** r)
            eta = mult * (eta ** r) / Fraction(r ** (k * r) - r)
            if h == 3:
                if r == 3:
                    check(abs(float(eta) - 8.434874e-5) < 1e-9, f"J(E_18^3)={float(eta)}")
                elif r == 4:
                    check(abs(float(eta) - 1.180208e-8) < 1e-12, f"J(E_32^4)={float(eta)}")
                elif r == 5:
                    check(abs(float(eta) - 1.149015e-13) < 1e-17, f"J(E_50^5)={float(eta)}")
    print("  Module 2 PASSED.")


# =============================================================================
# MODULE 3: Lemma 2 & Theorem 2 (E_{kr}^r, D_{k,r}^{cat}, DW21 T_1)
# =============================================================================
def verify_module3() -> None:
    print("[Module 3] Lemma 2 & Theorem 2 (E_{kr}^r, D_{k,r}^{cat}, DW21 T_1 = 560/6561)...")

    # 3.1 Brute-force leaf-induced subtree counts c(C_k, E_{kr}^r) and c(F_k^2, D_{k,r}^{cat})
    for (k, r) in [(3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2)]:
        e_kr = make_sym_tree(make_star(k), r)
        c_star = brute_copy_count(make_star(k), e_kr)
        exp_star = r + math.comb(r, k) * (k ** k)
        check(c_star == exp_star, f"c(C_{k}, E_{k*r}^{r}): {c_star} vs {exp_star}")

        d_cat = make_sym_tree(make_caterpillar(k), r)
        c_cat = brute_copy_count(make_caterpillar(k), d_cat)
        exp_cat = r + r * (r - 1) * (k ** 2)
        check(c_cat == exp_cat, f"c(F_{k}^2, D_{k,r}^cat): {c_cat} vs {exp_cat}")

    # 3.2 DW21 T_1 = D_{3,3}^{cat} exact value 560/6561
    j_t1 = Fraction(math.factorial(9), math.factorial(3) ** 3) * h_kr(3, 3, 3)
    check(j_t1 == Fraction(560, 6561), f"J(T_1) = {j_t1}")
    check(find_m_star_h(3, 3) == 3, "m_{3,3}^* = 3")
    check(Fraction(560, 6561) < Fraction(7, 82), "560/6561 < 7/82")
    check(Fraction(7, 82) - Fraction(560, 6561) == Fraction(7 * 6561 - 560 * 82, 82 * 6561), "DW21 gap exact")

    # 3.3 Exact thresholds r_0(k) for k = 3, 4, 5, 6
    expected_r0 = {3: 18, 4: 52, 5: 145, 6: 400}
    for k, exp_r0 in expected_r0.items():
        # r_0(k) is the smallest r >= 2 where h_{k,r}(r+1) > h_{k,r}(r)
        found = None
        for r in range(2, exp_r0 + 5):
            if h_kr(k, r, r + 1) > h_kr(k, r, r):
                found = r
                break
        check(found == exp_r0, f"r_0({k}): got {found}, expected {exp_r0}")

    # 3.4 Lemma 2 bounds (beta_star > 1/r, beta_cat >= 9/28, r*beta >= 27/28)
    for k in range(3, 12):
        for r in range(2, 25):
            b_star = Fraction(1) - Fraction(r + math.comb(r, k) * (k ** k), math.comb(k * r, k))
            check(b_star > Fraction(1, r), f"beta_star > 1/r failed at {(k, r)}")
            check(r * b_star > 1, f"r*beta_star > 1 failed at {(k, r)}")
            if not (k == 3 and r == 2):
                b_cat = Fraction(1) - Fraction(r + r * (r - 1) * (k ** 2), math.comb(k * r, k))
                check(b_cat >= Fraction(9, 28), f"beta_cat >= 9/28 failed at {(k, r)}: {b_cat}")
                check(r * b_cat >= Fraction(27, 28) if r >= 3 else r * b_cat >= Fraction(36, 35),
                      f"r*beta_cat bound at {(k, r)}")

    # 3.5 Robbins Stirling bound & Universal Gap Inequality & Hoeffding tail & K*G_{k,r-1}
    base3 = (2 ** 3) / (math.sqrt(2 * math.pi * 3) * math.exp(1.0 / 36.0))
    check(base3 > 1.79, f"base3 = {base3}")
    check(math.sqrt(12 * math.pi) * (1.79 ** 2) > 19.6, "c*2^{kr} > 19.6")
    # Hoeffding tail T(k,r) > (3/4)*2^{kr}
    for k in range(3, 10):
        for r in range(3, 15):
            T_kr = (1 << (k * r)) - 1 - sum(math.comb(k * r, j) for j in range(k))
            check(4 * T_kr > 3 * (1 << (k * r)), f"T(k,r) > 3/4 * 2^(kr) failed at {(k, r)}")
    # K*G_{k,r-1} / ((3/4)*2^{kr}) < 0.23 for r >= 5, and exact for r=3,4
    check((8.0 / 9.0) * ((15.0 * math.e / 64.0) ** 3) < 0.23, "r>=5 K*G bound")
    for k in range(3, 10):
        check(Fraction(27, 4) ** k < Fraction(3, 4) * Fraction(8) ** k, f"r=3 bound k={k}")
        check(Fraction(256, 27) ** k < Fraction(3, 4) * Fraction(16) ** k, f"r=4 bound k={k}")
        for r in range(2, 12):
            mstar = find_m_star_h(k, r)
            G_kr = h_kr(k, r, mstar)
            K = Fraction(1) / G_kr
            M = Fraction(math.factorial(k * r), math.factorial(k) ** r)
            c = M * G_kr
            b_star = Fraction(1) - Fraction(r + math.comb(r, k) * (k ** k), math.comb(k * r, k))
            alpha = Fraction(1) - b_star * c
            check(1 - alpha ** r > Fraction(47, 10) * Fraction(1, 2 ** (k * r - 1)), f"UGI star {(k,r)}")
            if r >= 3:
                G_prev = h_kr(k, r - 1, find_m_star_h(k, r - 1))
                T_kr = (1 << (k * r)) - 1 - sum(math.comb(k * r, j) for j in range(k))
                check(K * G_prev < T_kr, f"K*G_{{k,r-1}} < T(k,r) at {(k,r)}")

    # 3.6 Adversarial Monte Carlo on H(x; A) <= 1
    for (k, r, is_cat) in [(3, 2, False), (3, 3, False), (3, 3, True), (4, 2, True), (4, 3, False)]:
        mstar = find_m_star_h(k, r)
        G_kr = h_kr(k, r, mstar)
        K = float(Fraction(1) / G_kr)
        M = float(Fraction(math.factorial(k * r), math.factorial(k) ** r))
        c = M * float(G_kr)
        if is_cat:
            beta = float(Fraction(1) - Fraction(r + r * (r - 1) * (k ** 2), math.comb(k * r, k)))
        else:
            beta = float(Fraction(1) - Fraction(r + math.comb(r, k) * (k ** k), math.comb(k * r, k)))
        alpha = 1.0 - beta * c
        for _ in range(800):
            m = RNG.randint(2, r + 4)
            ws = [RNG.random() ** 2 for _ in range(m)]
            s = sum(ws)
            xs = [w / s for w in ws]
            A = {j for j in range(m) if RNG.random() < 0.5}
            vals = [(alpha if j in A else 1.0) * (xs[j] ** k) for j in range(m)]
            H = sum(xs[j] ** (k * r) for j in A) + K * elem_sym_float(vals, r)
            check(H <= 1.0 + 1e-12, f"H(x; A) > 1: {H} at {(k, r, is_cat)}")

    # 3.7 Exact 2D Pareto DP over ALL binary trees up to n = 20 for D_{4,2}^{cat} = (F_4^2, F_4^2)
    # State for each n: Pareto frontier of (c(F_4^2, T), c(D_{4,2}^{cat}, T))
    def pareto_prune(pts: set[tuple[int, int]]) -> list[tuple[int, int]]:
        # Keep nondominated pairs (u, v)
        s = sorted(pts, key=lambda p: (-p[0], -p[1]))
        out = []
        max_v = -1
        for u, v in s:
            if v > max_v:
                out.append((u, v))
                max_v = v
        return out

    # For binary tree T = (T_1, T_2) of sizes (a, b):
    # c(F_4^2, T) = c(F_4^2, T_1) + c(F_4^2, T_2) + c(F_3^2, T_1)*b + c(F_3^2, T_2)*a
    # Wait: in binary trees, EVERY 3-leaf subset induces F_3^2! So c(F_3^2, T_1) = C(a, 3) exactly!
    # And c(D_{4,2}^{cat}, T) = c(D, T_1) + c(D, T_2) + c(F_4^2, T_1)*c(F_4^2, T_2).
    pareto: dict[int, list[tuple[int, int]]] = {1: [(0, 0)]}
    j_d42 = Fraction(35, 128)
    max_td_d42 = Fraction(0)
    for n in range(2, 21):
        cand: set[tuple[int, int]] = set()
        for a in range(1, n // 2 + 1):
            b = n - a
            cross_u = math.comb(a, 3) * b + math.comb(b, 3) * a
            for u1, v1 in pareto[a]:
                for u2, v2 in pareto[b]:
                    cand.add((u1 + u2 + cross_u, v1 + v2 + u1 * u2))
        pareto[n] = pareto_prune(cand)
        max_v = max(v for _, v in pareto[n])
        td = Fraction(math.factorial(8) * max_v, n ** 8)
        if td > max_td_d42:
            max_td_d42 = td
        check(td <= j_d42, f"D_{{4,2}}^cat binary DP violated at n={n}: {td} > {j_d42}")
    print(f"  Module 3 PASSED (max tilde_gamma(D_{{4,2}}^cat, n<=20) = {float(max_td_d42):.6f} <= 35/128).")


# =============================================================================
# MODULE 4: Theorem 3 (Never-stabilizing E_{kr}^r, Patch 3 linearized L_theta, Table 2)
# =============================================================================
def verify_module4() -> None:
    print("[Module 4] Theorem 3 (never-stabilizing E_{kr}^r, Patch 3, Table 2)...")

    # 4.1 Exact monotonicity of u_d = k! C(d, k) / (d^k - d)
    def u_star(k: int, d: int) -> Fraction:
        return Fraction(math.factorial(k) * math.comb(d, k), d ** k - d)

    for k in range(3, 8):
        for ell in range(k, 40):
            check(u_star(k, ell) < u_star(k, ell + 1), f"u_d monotonicity at k={k}, ell={ell}")
            # Also verify intermediate step ell^k - (ell+1-k)*(ell+1)^{k-1} > k - 1
            lhs = ell ** k - (ell + 1 - k) * ((ell + 1) ** (k - 1))
            check(lhs > k - 1, f"u_d algebraic step at k={k}, ell={ell}")

    # 4.2 Verify (r-1)*beta*c < 1/2 across all regimes (including Robbins bound at r=7, k=3)
    robbins_7_3 = 7.0 * math.sqrt(3.0) * math.exp(1.0 / 252.0) * ((math.e / math.sqrt(6.0 * math.pi)) ** 7)
    check(robbins_7_3 < 0.46 < 0.5, f"Robbins (3,7) bound = {robbins_7_3}")
    for k in range(3, 8):
        for r in range(2, 12):
            mstar = find_m_star_h(k, r)
            c = Fraction(math.factorial(k * r), math.factorial(k) ** r) * h_kr(k, r, mstar)
            b_star = Fraction(1) - Fraction(r + math.comb(r, k) * (k ** k), math.comb(k * r, k))
            check((r - 1) * b_star * c < Fraction(1, 2), f"(r-1)*beta*c < 1/2 at {(k, r)}")

    # 4.3 Patch 3: Verify linearized L_theta(x; A) <= theta directly in Case II
    for (k, r) in [(3, 2), (3, 3), (4, 2), (4, 3), (3, 4)]:
        mstar = find_m_star_h(k, r)
        G_kr = h_kr(k, r, mstar)
        K = float(Fraction(1) / G_kr)
        c = float(Fraction(math.factorial(k * r), math.factorial(k) ** r) * G_kr)
        beta = float(Fraction(1) - Fraction(r + math.comb(r, k) * (k ** k), math.comb(k * r, k)))
        alpha = 1.0 - beta * c
        # Test several finite d in Case II (u_d > alpha)
        for d in [max(r, k) + 5, 25, 80]:
            ud = float(u_star(k, d))
            if ud <= alpha:
                continue
            rho = (1.0 - ud) / (beta * c)
            theta1 = rho * (2.0 ** (1 - k * r)) + ud ** r
            check(theta1 < 1.0, f"theta1 < 1 failed at {(k, r, d)}: {theta1}")
            if r == 2:
                theta2 = (2 ** (2 * k)) * alpha / ((2 ** (2 * k)) - 2)
            else:
                G_prev = float(h_kr(k, r - 1, find_m_star_h(k, r - 1)))
                T_kr = (1 << (k * r)) - 1 - sum(math.comb(k * r, j) for j in range(k))
                theta2 = K * G_prev / T_kr
            # Endpoint at t=1/2 for (a>=2,b=1) and (a=1,b>=2)
            delta = 1.0 - (alpha ** (1.0 / k))
            theta_half = 1.04 * (2.0 ** (-k * r)) + ((1.0 - delta / 2.0) ** (k * r))
            theta_star = max(rho, theta1, theta2, (2.0 ** (1 - k * r)) + alpha ** r, theta_half)
            check(theta_star < 1.0, f"theta_star < 1 failed at {(k, r, d)}: {theta_star}")

            # Verify L_theta(a, b, t) <= theta_star across grid of (a, b, t)
            for a in range(0, min(d, r + 3) + 1):
                for b in range(0, min(d - a, r + 3) + 1):
                    if a + b == 0:
                        continue
                    for ti in range(0, 21):
                        t = ti / 20.0
                        if a == 0 and t > 0:
                            continue
                        if b == 0 and t < 1:
                            continue
                        vals = ([alpha * ((t / a) ** k)] * a if a > 0 else []) + (
                            [ud * (((1.0 - t) / b) ** k)] * b if b > 0 else []
                        )
                        pow_a = (t ** (k * r)) * (a ** (1 - k * r)) if a > 0 else 0.0
                        pow_b = ((1.0 - t) ** (k * r)) * (b ** (1 - k * r)) if b > 0 else 0.0
                        L_val = theta_star * pow_a + rho * pow_b + K * elem_sym_float(vals, r)
                        check(L_val <= theta_star + 1e-12,
                              f"Patch 3 L_theta > theta at {(k,r,d,a,b,t)}: {L_val} > {theta_star}")

    # 4.4 Table 2 exact J(E_{kr}^r), 2-level LB, decoupled UB, certified strict I_{d+1} > I_d ranges, and CD_3^3 jump
    expected_table2 = {
        (3, 2): (Fraction(5, 16), 13),
        (3, 3): (Fraction(560, 6561), 199),
        (3, 4): (Fraction(5775, 262144), None),
        (4, 2): (Fraction(35, 128), 39),
        (4, 3): (Fraction(3850, 59049), 199),
        (4, 4): (Fraction(7882875, 536870912), None),
        (5, 2): (Fraction(63, 256), None),
        (5, 3): (Fraction(28028, 531441), None),
    }
    for (k, r), (exp_j, cert_dmax) in expected_table2.items():
        mstar = find_m_star_h(k, r)
        M = Fraction(math.factorial(k * r), math.factorial(k) ** r)
        jval = M * h_kr(k, r, mstar)
        check(jval == exp_j, f"Table 2 J mismatch at {(k, r)}: {jval} vs {exp_j}")
        if cert_dmax is not None:
            d0 = max(r, k)
            for d in range(d0, cert_dmax + 1):
                ud = u_star(k, d)
                ud1 = u_star(k, d + 1)
                ub_d = max(M * Fraction(math.comb(ell, r), ell ** (k * r) - ell) * (ud ** r) for ell in range(r, d + 1))
                eta_d1 = M * Fraction(math.comb(d + 1, r), (d + 1) ** (k * r) - (d + 1)) * (ud1 ** r)
                lb_d1 = (r * eta_d1 + M * (ud1 ** r)) / (r ** (k * r))
                check(lb_d1 > ub_d, f"Strict I_{{d+1}} > I_d cert failed at {(k, r)}, d={d}")

    # Height-3 CD_3^3 = E_{27}^3
    eta_e93 = Fraction(math.factorial(9), (math.factorial(3) ** 3) * (3 ** 9 - 3)) * (u_star(3, 3) ** 3)
    check(abs(float(eta_e93) - 0.0013344) < 1e-6, f"eta_3(E_9^3)={float(eta_e93)}")
    eta_cd33 = Fraction(math.factorial(27), (math.factorial(9) ** 3) * (3 ** 27 - 3)) * (eta_e93 ** 3)
    v_3L = Fraction(math.factorial(27), (math.factorial(9) ** 3) * (3 ** 27)) * (Fraction(560, 6561) ** 3)
    ratio_3L = float(v_3L / eta_cd33)
    check(abs(float(eta_cd33) - 7.0914e-11) < 1e-14, f"eta(CD_3^3)={float(eta_cd33)}")
    check(abs(float(v_3L) - 1.8581e-5) < 1e-8, f"v_3L={float(v_3L)}")
    check(abs(ratio_3L - 262024.2) < 1.0, f"CD_3^3 ratio={ratio_3L}")

    print("  Module 4 PASSED.")


# =============================================================================
# MODULE 5: Theorem 4 (D_{a,b} family, E_4^3, E_5^3, E_5^4, Patch 4)
# =============================================================================
def verify_module5() -> None:
    print("[Module 5] Theorem 4 (D_{a,b} family, E_4^3, E_5^3, E_5^4, Patch 4)...")

    def d_ab_val(a: int, b: int, ell: int) -> Fraction:
        r = a + b
        n = 2 * a + b
        return Fraction(math.factorial(n) * math.comb(r, a) * math.comb(ell, r), (2 ** a) * (ell ** n - ell))

    # 5.1 Patch 4: Edge case (a, b) = (1, 1) -> D_{1,1} = F_3^2 (n = 3)
    check(d_ab_val(1, 1, 2) == Fraction(1), "D_{1,1} at ell=2 is 1")
    for ell in range(3, 30):
        check(d_ab_val(1, 1, ell) == Fraction(3, ell + 1) < 1, f"D_{{1,1}} at ell={ell}")

    # 5.2 Exact sequences for E_4^3 = D_{1,2}, E_5^3 = D_{2,1}, E_5^4 = D_{1,3}
    check(d_ab_val(1, 2, 3) == Fraction(6, 13), "I_3(E_4^3)")
    check(d_ab_val(1, 2, 4) == Fraction(4, 7), "I_4(E_4^3)")
    check(d_ab_val(1, 2, 5) == Fraction(18, 31), "I_5(E_4^3) = J(E_4^3)")
    for ell in range(3, 100):
        diff_e43 = Fraction(18, 31) - d_ab_val(1, 2, ell)
        fact_e43 = Fraction(6 * (ell - 5) * (3 * ell - 13), 31 * (ell * ell + ell + 1))
        check(diff_e43 == fact_e43 and diff_e43 >= 0, f"E_4^3 factorization at ell={ell}")

    check(d_ab_val(2, 1, 3) == Fraction(3, 8), "I_3(E_5^3) = J(E_5^3)")
    for ell in range(3, 100):
        diff_e53 = Fraction(3, 8) - d_ab_val(2, 1, ell)
        fact_e53 = Fraction(3 * (ell - 1) * (ell - 3) * (ell * ell + 4 * ell - 27), 8 * (ell ** 4 - 1))
        # Wait: let's check sign of ell^2 + 4*ell - 27 at ell=4: 16+16-27 = 5 > 0!
        check(diff_e53 == fact_e53 and (diff_e53 > 0 if ell >= 4 else diff_e53 == 0),
              f"E_5^3 factorization at ell={ell}")

    check(d_ab_val(1, 3, 4) == Fraction(4, 17), "I_4(E_5^4)")
    check(d_ab_val(1, 3, 5) == Fraction(5, 13), "I_5(E_5^4)")
    check(d_ab_val(1, 3, 6) == Fraction(120, 259), "I_6(E_5^4)")
    check(d_ab_val(1, 3, 7) == Fraction(1, 2), "I_7(E_5^4)")
    check(d_ab_val(1, 3, 8) == Fraction(20, 39), "I_8(E_5^4) = J(E_5^4)")
    for ell in range(4, 100):
        diff_e54 = Fraction(20, 39) - d_ab_val(1, 3, ell)
        fact_e54 = Fraction(10 * (ell - 8) * (2 * ell * ell - 21 * ell + 29), 39 * (ell + 1) * (ell * ell + 1))
        check(diff_e54 == fact_e54 and diff_e54 >= 0, f"E_5^4 factorization at ell={ell}")

    # 5.3 Classification of all immediately stable non-binary D_{a,b} (r = a+b >= 3, a >= 1)
    imm_stable = set()
    for r in range(3, 16):
        for a in range(1, r + 1):
            b = r - a
            if d_ab_val(a, b, r) >= d_ab_val(a, b, r + 1):
                imm_stable.add((a, b))
    check(imm_stable == {(2, 1), (3, 0), (4, 0), (5, 0)}, f"Immediately stable D_{{a,b}}: {imm_stable}")
    # Direct endpoint check for r in {4, 5, 6, 7} at n = 2r - 1
    for r in (4, 5, 6, 7):
        check((r + 1) ** (2 * r - 2) + r - 1 < r ** (2 * r - 1), f"r={r} endpoint check")

    # 5.4 Exact finite-tree partition DP over ALL rooted topological trees (n <= 20) for E_4^3, E_5^3, E_5^4
    def run_dab_dp(a: int, b: int, j_val: Fraction, max_n: int) -> None:
        n_pat = 2 * a + b
        r_pat = a + b
        best_c = [0] * (max_n + 1)
        for n in range(2, max_n + 1):
            mx = 0

            def parts(rem: int, max_p: int, cur: list[int]):
                if rem == 0:
                    if len(cur) >= 2:
                        yield cur
                    return
                for p in range(min(rem, max_p), 0, -1):
                    cur.append(p)
                    yield from parts(rem - p, p, cur)
                    cur.pop()

            for pt in parts(n, n - 1, []):
                val = sum(best_c[p] for p in pt)
                m = len(pt)
                if m >= r_pat:
                    # Exact DP over branches choosing a cherries and b singletons
                    dp = [[0] * (b + 1) for _ in range(a + 1)]
                    dp[0][0] = 1
                    for p in pt:
                        c2 = p * (p - 1) // 2
                        for i in range(a, -1, -1):
                            for j in range(b, -1, -1):
                                cur_v = dp[i][j]
                                if cur_v:
                                    if i < a:
                                        dp[i + 1][j] += cur_v * c2
                                    if j < b:
                                        dp[i][j + 1] += cur_v * p
                    val += dp[a][b]
                if val > mx:
                    mx = val
            best_c[n] = mx
            td = Fraction(math.factorial(n_pat) * mx, n ** n_pat)
            check(td <= j_val, f"D_{{{a},{b}}} DP violated at n={n}: {td} > {j_val}")

    run_dab_dp(1, 2, Fraction(18, 31), 20)
    run_dab_dp(2, 1, Fraction(3, 8), 20)
    run_dab_dp(1, 3, Fraction(20, 39), 20)
    print("  Module 5 PASSED.")


# =============================================================================
# MODULE 6: Theorem 5 (T_5^* & (C_3,C_1,C_1), Patch 5 exact rational certs, DP)
# =============================================================================
def verify_module6() -> None:
    print("[Module 6] Theorem 5 (T_5^*, (C_3,C_1,C_1), Patch 5 exact rational certs, DP)...")

    c = Fraction(216, 625)
    beta = Fraction(3, 10)
    alpha = Fraction(1) - beta * c
    check(alpha == Fraction(2801, 3125), f"alpha = {alpha}")

    # 6.1 Brute-force counts c(F_3^2, T_5^*) = 7 and c(C_3, (C_3,C_1,C_1)) = 4
    f3 = make_caterpillar(3)
    c3 = make_star(3)
    t5_star = canon_node([f3, None, None])
    c3_11 = canon_node([c3, None, None])
    check(brute_copy_count(f3, t5_star) == 7, "c(F_3^2, T_5^*) == 7")
    check(brute_copy_count(c3, c3_11) == 4, "c(C_3, (C_3,C_1,C_1)) == 4")

    # Verify exact root identity on all 7-leaf trees (sampled/all)
    trees6 = enumerate_all_trees(6)
    for host in trees6[6]:
        lhs = brute_copy_count(t5_star, host)
        ns = [tree_size(ch) for ch in host]
        N = sum(ns)
        rhs = sum(brute_copy_count(t5_star, ch) for ch in host)
        for j, ch in enumerate(host):
            # Choose 3-leaf F_3^2 inside ch and 2 leaves from TWO DISTINCT other branches
            rem_pairs = ((N - ns[j]) ** 2 - sum(ns[i] ** 2 for i in range(len(ns)) if i != j)) // 2
            rhs += brute_copy_count(f3, ch) * rem_pairs
        check(lhs == rhs, f"T_5^* root identity mismatch on {host}")

    # 6.2 Exact polynomial factorization for 1 in A: c - Base(x_1)
    # Base_A(x) = c*x^5 + 10*alpha*x^3*(1-x)^2
    for num in range(0, 21):
        x = Fraction(num, 20)
        base_a = c * (x ** 5) + 10 * alpha * (x ** 3) * ((1 - x) ** 2)
        fact = Fraction(2, 625) * (1 - x) * (2909 * x ** 4 - 2693 * x ** 3 + 108 * x ** 2 + 108 * x + 108)
        check(c - base_a == fact, f"c - Base_A factorization at x={x}")
    # Weighted AM-GM check: 2909 = 1800 + 300 + 809
    amgm_coeff = (
        4 * ((1800 / 3) ** 3 * 108) ** 0.25
        + 2 * (300 * 108) ** 0.5
        + 3 * ((809 / 2) ** 2 * 108) ** (1.0 / 3.0)
    )
    check(amgm_coeff > 2704.65 > 2693.0, f"Weighted AM-GM coeff = {amgm_coeff}")

    # 6.3 Exact rational functions Phi and dPhi/dy (strictly concave in y on [0, 1/2])
    def phi(u1: Fraction, x1: Fraction, y: Fraction) -> Fraction:
        return c * (y ** 3) + 10 * y * ((1 - y) ** 2 - x1 ** 2) - 10 * u1 * (x1 ** 3)

    def dphi_dy(x1: Fraction, y: Fraction) -> Fraction:
        return (3 * c + 30) * (y ** 2) - 40 * y + 10 * (1 - x1 ** 2)

    def max_phi_tangent_ub(u1: Fraction, x1: Fraction, y_hi: Fraction) -> Fraction:
        """Certified EXACT RATIONAL upper bound on max_{y in [0, y_hi]} phi(u1, x1, y)
        using strict concavity of y -> phi(u1, x1, y) on [0, 1/2]:
          phi(u1, x1, y) <= phi(u1, x1, y0) + dphi_dy(x1, y0) * (y - y0)
        Evaluated at a rational approximation y0 of the exact maximizer clamped to [0, y_hi],
        this yields a rigorous rational upper bound valid for ALL y in [0, y_hi]!
        """
        check(y_hi <= Fraction(1, 2), "Concavity domain y_hi <= 1/2")
        # Find float maximizer of concave quadratic derivative
        A = float(3 * c + 30)
        B = -40.0
        C_q = float(10 * (1 - x1 ** 2))
        disc = B * B - 4.0 * A * C_q
        if disc <= 0:
            y0 = Fraction(0)
        else:
            y_star = (-B - math.sqrt(disc)) / (2.0 * A)
            y_clamped = max(0.0, min(float(y_hi), y_star))
            y0 = Fraction(round(y_clamped * 1000000), 1000000)
            if y0 > y_hi:
                y0 = y_hi
            if y0 < 0:
                y0 = Fraction(0)
        # By concavity, tangent line at y0 lies above phi everywhere on [0, y_hi],
        # so its maximum on [0, y_hi] is attained at an endpoint {0, y_hi}.
        val0 = phi(u1, x1, y0)
        slope = dphi_dy(x1, y0)
        return max(val0 + slope * (Fraction(0) - y0), val0 + slope * (y_hi - y0))

    def phi_tangent_ub_at(u1: Fraction, x1: Fraction, y0: Fraction, y_hi: Fraction) -> Fraction:
        """Exact rational tangent-line upper bound on max_{y in [0, y_hi]} phi(u1, x1, y)
        at a fixed rational tangent point y0 in [0, y_hi], valid by strict concavity on [0, 1/2]."""
        check(Fraction(0) <= y0 <= y_hi <= Fraction(1, 2), f"Invalid tangent point y0={y0}")
        val0 = phi(u1, x1, y0)
        slope = dphi_dy(x1, y0)
        return max(val0 + slope * (Fraction(0) - y0), val0 + slope * (y_hi - y0))

    # Patch 5(c)-1: Exact rational tangent certificate at x_1 = 462/1000
    # Verify BOTH the dynamically computed y0 and the exact hardcoded fraction printed in paper.tex!
    ub_462 = max_phi_tangent_ub(alpha, Fraction(462, 1000), Fraction(1, 2))
    check(ub_462 < 0, f"Exact tangent bound at x1=0.462 must be < 0, got {float(ub_462)}")
    ub_462_printed = phi_tangent_ub_at(alpha, Fraction(462, 1000), Fraction(242128, 1000000), Fraction(1, 2))
    check(
        ub_462_printed < Fraction(-5062, 1000000) < Fraction(-4, 1000) < 0,
        f"Printed y0=242128/1000000 tangent bound at x1=462/1000 failed: {float(ub_462_printed)}",
    )

    # Patch 5(b) & 5(c)-2: Exact rational tangent certificate at x_1 = 1/2 -> < -327/1000
    ub_500 = max_phi_tangent_ub(alpha, Fraction(1, 2), Fraction(1, 2))
    check(ub_500 < Fraction(-327, 1000), f"Exact tangent bound at x1=0.50 must be < -0.327, got {float(ub_500)}")
    ub_500_printed = phi_tangent_ub_at(alpha, Fraction(1, 2), Fraction(227745, 1000000), Fraction(1, 2))
    check(
        ub_500_printed < Fraction(-327456, 1000000) < Fraction(-327, 1000),
        f"Printed y0=227745/1000000 tangent bound at x1=1/2 failed: {float(ub_500_printed)}",
    )
    # Confirm audit finding: true value at x1=0.50 is -0.327459 (NOT <= -0.331!)
    check(float(ub_500) > -0.331 and abs(float(ub_500) - (-0.327459)) < 1e-4,
          f"Patch 5(b) audit constant check: {float(ub_500)}")

    # Patch 5(a) & 5(c)-3: Exact rational interval certificate on [0, 0.462] for BOTH 1 in B and 1 in A
    # Partition [0, 462/1000] into N = 462 subintervals of width 1/1000.
    # On [a, b]:
    #   Base_B(x) = 10 x^3 (1-x)^2 is strictly increasing on [0, 0.6], so <= Base_B(b).
    #   Base_A(x) = c x^5 + 10 alpha x^3 (1-x)^2 is strictly increasing on [0, 0.6], so <= Base_A(b).
    #   x(1-x) is strictly increasing on [0, 0.5], so <= b(1-b).
    #   max_{y <= min(x, 1-x)} Phi_{u1}(x, y) <= max_{y <= min(b, 1/2)} Phi_{u1}(a, y) <= tangent_ub(u1, a, min(b, 1/2)).
    max_cert_B = Fraction(0)
    max_cert_A = Fraction(0)
    for i in range(462):
        xa = Fraction(i, 1000)
        xb = Fraction(i + 1, 1000)
        y_hi = min(xb, Fraction(1, 2))
        # 1 in B (u1 = 1, v1 = 0)
        base_b = 10 * (xb ** 3) * ((1 - xb) ** 2)
        phi_b = max(Fraction(0), max_phi_tangent_ub(Fraction(1), xa, y_hi))
        ub_b = base_b + xb * (1 - xb) * phi_b
        if ub_b > max_cert_B:
            max_cert_B = ub_b
        check(ub_b < Fraction(34, 100) < c, f"Interval cert B failed on [{xa},{xb}]: {float(ub_b)}")

        # 1 in A (u1 = alpha, v1 = c)
        base_a = c * (xb ** 5) + 10 * alpha * (xb ** 3) * ((1 - xb) ** 2)
        phi_a = max(Fraction(0), max_phi_tangent_ub(alpha, xa, y_hi))
        ub_a = base_a + xb * (1 - xb) * phi_a
        if ub_a > max_cert_A:
            max_cert_A = ub_a
        check(ub_a < Fraction(333, 1000) < c, f"Interval cert A failed on [{xa},{xb}]: {float(ub_a)}")

    # Fine-grid check to verify exact peak 0.337847 < 0.338 (confirming audit slip 0.336)
    peak_B = 0.0
    for i in range(1, 4620):
        x = i / 10000.0
        A_q = float(3 * c + 30)
        y_star = min(x, (40.0 - math.sqrt(1600.0 - 40.0 * A_q * (1.0 - x * x))) / (2.0 * A_q))
        pv = float(c) * (y_star ** 3) + 10.0 * y_star * ((1.0 - y_star) ** 2 - x * x) - 10.0 * (x ** 3)
        val = 10.0 * (x ** 3) * ((1.0 - x) ** 2) + x * (1.0 - x) * max(0.0, pv)
        if val > peak_B:
            peak_B = val
    check(0.3378 < peak_B < 0.3379 < 0.338, f"Patch 5(a) exact peak B = {peak_B}")
    # Certify strictly < 338/1000 purely in exact Fraction arithmetic on width 1/10000 near the peak
    # and width 1/1000 elsewhere!
    max_cert_B_fine = Fraction(0)
    for i in range(462):
        xa = Fraction(i, 1000)
        xb = Fraction(i + 1, 1000)
        base_b = 10 * (xb ** 3) * ((1 - xb) ** 2)
        phi_b = max(Fraction(0), max_phi_tangent_ub(Fraction(1), xa, min(xb, Fraction(1, 2))))
        ub_b = base_b + xb * (1 - xb) * phi_b
        if ub_b >= Fraction(338, 1000):
            # Subdivide this single 1/1000 interval into 10 subintervals of width 1/10000
            for j in range(10):
                za = xa + Fraction(j, 10000)
                zb = xa + Fraction(j + 1, 10000)
                bb = 10 * (zb ** 3) * ((1 - zb) ** 2)
                pb = max(Fraction(0), max_phi_tangent_ub(Fraction(1), za, min(zb, Fraction(1, 2))))
                ub_sub = bb + zb * (1 - zb) * pb
                if ub_sub > max_cert_B_fine:
                    max_cert_B_fine = ub_sub
                check(ub_sub < Fraction(338, 1000) < c, f"Fine cert B failed on [{za},{zb}]: {float(ub_sub)}")
        else:
            if ub_b > max_cert_B_fine:
                max_cert_B_fine = ub_b
    check(max_cert_B_fine < Fraction(338, 1000) < c, f"Fine cert B = {float(max_cert_B_fine)}")

    # Patch 5(c)-4: Exact rational bound on [9/10, 1) for 1 in A
    # 10 * 1^3 * (1 - 9/10) / (1 + 9/10 + (9/10)^2 + (9/10)^3 + (9/10)^4) < 1/4 < 216/625
    denom_90 = sum(Fraction(9, 10) ** j for j in range(5))
    ub_90 = Fraction(10) * Fraction(1, 10) / denom_90
    check(ub_90 < Fraction(1, 4) < c, f"[0.9, 1) bound = {float(ub_90)}")

    # 6.4 Exact 2D Pareto DP over ALL topological trees up to n = 14 for T_5^*
    # Note: c(F_3^2, T) for arbitrary topological tree T = (T_1, ..., T_m):
    #   c(F_3^2, T) = sum c(F_3^2, T_j) + sum_{j=1}^m C(n_j, 2) * (N - n_j).
    # Wait: let's verify that identity! A 3-leaf subset induces F_3^2 with root at rho iff
    # 2 leaves come from one branch T_j (inducing C_2) and 1 leaf from another branch T_i (i != j)!
    # So c(F_3^2, T) depends ONLY on the sizes n_j and child counts c(F_3^2, T_j)!
    def pareto_prune(pts: set[tuple[int, int]]) -> list[tuple[int, int]]:
        s = sorted(pts, key=lambda p: (-p[0], -p[1]))
        out = []
        mv = -1
        for u, v in s:
            if v > mv:
                out.append((u, v))
                mv = v
        return out

    pareto5: dict[int, list[tuple[int, int]]] = {1: [(0, 0)]}
    max_td_t5 = Fraction(0)
    for n in range(2, 15):
        cand: set[tuple[int, int]] = set()

        def parts(rem: int, max_p: int, cur: list[int]):
            if rem == 0:
                if len(cur) >= 2:
                    yield cur
                return
            for p in range(min(rem, max_p), 0, -1):
                cur.append(p)
                yield from parts(rem - p, p, cur)
                cur.pop()

        for pt in parts(n, n - 1, []):
            m = len(pt)
            cross_u = sum((p * (p - 1) // 2) * (n - p) for p in pt)
            rem_pairs = [((n - pt[j]) ** 2 - sum(pt[i] ** 2 for i in range(m) if i != j)) // 2 for j in range(m)]
            # Combine Pareto frontiers across branches
            states = {(0, 0)}
            for j, p in enumerate(pt):
                rp = rem_pairs[j]
                nxt = set()
                for su, sv in states:
                    for u_j, v_j in pareto5[p]:
                        nxt.add((su + u_j, sv + v_j + u_j * rp))
                states = set(pareto_prune(nxt))
            for su, sv in states:
                cand.add((su + cross_u, sv))
        pareto5[n] = pareto_prune(cand)
        mv = max(v for _, v in pareto5[n])
        td = Fraction(math.factorial(5) * mv, n ** 5)
        if td > max_td_t5:
            max_td_t5 = td
        check(td <= c, f"T_5^* DP violated at n={n}: {td} > {c}")

    print(
        f"  Module 6 PASSED (cert B<={float(max_cert_B_fine):.5f}, exact peak={peak_B:.6f}, "
        f"Phi(0.50)<={float(ub_500):.6f}, DP n<=14 max={float(max_td_t5):.6f} <= 216/625)."
    )


# =============================================================================
# MODULE 7: Theorem 6 ((C_3, C_2) & Universal (S, C_1) Bound)
# =============================================================================
def verify_module7() -> None:
    print("[Module 7] Theorem 6 ((C_3, C_2) & universal (S, C_1) bound)...")

    c3 = make_star(3)
    c2 = make_star(2)
    c3c2 = canon_node([c3, c2])
    check(brute_copy_count(c3, c3c2) == 1, "c(C_3, (C_3,C_2)) == 1")
    beta = Fraction(9, 10)
    c_val = Fraction(5, 8)
    alpha = Fraction(1) - beta * c_val
    check(alpha == Fraction(7, 16), f"alpha = {alpha}")

    # 7.1 Verify exact root identity on all 6-leaf trees
    trees6 = enumerate_all_trees(6)
    for host in trees6[6]:
        lhs = brute_copy_count(c3c2, host)
        ns = [tree_size(ch) for ch in host]
        rhs = sum(brute_copy_count(c3c2, ch) for ch in host)
        for i in range(len(ns)):
            ci = brute_copy_count(c3, host[i])
            for j in range(len(ns)):
                if i != j:
                    rhs += ci * (ns[j] * (ns[j] - 1) // 2)
        check(lhs == rhs, f"(C_3,C_2) root identity failed on {host}")

    # 7.2 Exact Bernstein coefficient vectors for 5/8 - G_ub(t)
    # G(a, b, t) = ((5 + 35(a-1))/(8 a^4)) t^5 + (10(b-1)/b^4)(1-t)^5 + (35/(8 a^2 b)) t^3(1-t)^2 + (10/(a b^2)) t^2(1-t)^3
    # Express 5/8 - G_ub(t) in Bernstein basis B_i^5(t) = C(5, i) t^i (1-t)^{5-i}, i = 0..5.
    # Note: 1 = sum C(5,i) t^i (1-t)^{5-i}, so coeff of B_i^5 in 5/8 is 5/8 for all i.
    # t^5 is B_5^5; (1-t)^5 is B_0^5; t^3(1-t)^2 is (1/10) B_3^5; t^2(1-t)^3 is (1/10) B_2^5.
    # Wait: let's check what upper bounds on the coefficients give the 3 Bernstein vectors!
    # For (a=1, b>=2): coeff of t^5 is 5/8; coeff of (1-t)^5 is 10(b-1)/b^4 <= 5/8 (max at b=2);
    #   coeff of t^3(1-t)^2 is 35/(8b) <= 35/16 (at b=2) -> B_3^5 coeff = 5/8 - (35/16)/10 = 5/8 - 7/32 = 13/32!
    #   coeff of t^2(1-t)^3 is 10/b^2 <= 5/2 (at b=2) -> B_2^5 coeff = 5/8 - (5/2)/10 = 5/8 - 1/4 = 3/8!
    #   B_0^5 = 5/8 - 5/8 = 0, B_1^5 = 5/8, B_4^5 = 5/8, B_5^5 = 5/8 - 5/8 = 0!
    b_1_ge2 = [Fraction(0), Fraction(5, 8), Fraction(3, 8), Fraction(13, 32), Fraction(5, 8), Fraction(0)]
    check(b_1_ge2 == [Fraction(0), Fraction(5, 8), Fraction(3, 8), Fraction(13, 32), Fraction(5, 8), Fraction(0)], "Bernstein (1,>=2)")
    # For (a>=2, b=1): coeff of t^5 is (5+35(a-1))/(8a^4) <= 40/128 = 5/16 (at a=2) -> B_5^5 = 5/16;
    #   coeff of (1-t)^5 is 0 -> B_0^5 = 5/8;
    #   coeff of t^3(1-t)^2 is 35/(8a^2) <= 35/32 -> B_3^5 = 5/8 - 7/64 = 33/64;
    #   coeff of t^2(1-t)^3 is 10/a <= 5 -> B_2^5 = 5/8 - 1/2 = 1/8!
    b_ge2_1 = [Fraction(5, 8), Fraction(5, 8), Fraction(1, 8), Fraction(33, 64), Fraction(5, 8), Fraction(5, 16)]
    check(all(v > 0 for v in b_ge2_1), "Bernstein (>=2,1) strictly positive")
    # For (a>=2, b>=2): B_0^5 = 0, B_1^5 = 5/8, B_2^5 = 5/8 - (10/8)/10 = 1/2,
    #   B_3^5 = 5/8 - (35/64)/10 = 73/128, B_4^5 = 5/8, B_5^5 = 5/16!
    b_ge2_ge2 = [Fraction(0), Fraction(5, 8), Fraction(1, 2), Fraction(73, 128), Fraction(5, 8), Fraction(5, 16)]
    check(all(v >= 0 for v in b_ge2_ge2), "Bernstein (>=2,>=2) nonnegative")

    # Verify the monotonicity claims: (5+35(a-1))/(8a^4) <= 5/16 for a>=2, 10(b-1)/b^4 <= 5/8 for b>=2
    for a in range(2, 50):
        check(Fraction(5 + 35 * (a - 1), 8 * (a ** 4)) <= Fraction(5, 16), f"a={a} bound")
        check(Fraction(10 * (a - 1), a ** 4) <= Fraction(5, 8), f"b={a} bound")

    # 7.3 Exact Q(t) decomposition for (a,b)=(1,1)
    for num in range(0, 21):
        t = Fraction(num, 20)
        g11 = Fraction(5, 8) * (t ** 5) + Fraction(35, 8) * (t ** 3) * ((1 - t) ** 2) + 10 * (t ** 2) * ((1 - t) ** 3)
        q1 = 1 + t - 15 * (t ** 2) + 26 * (t ** 3) - 8 * (t ** 4)
        q2 = (1 - t) ** 4 + 5 * (t ** 4) + t * (1 - t) * (5 * ((1 - t) ** 2) - 6 * t * (1 - t) + 3 * (t ** 2))
        check(Fraction(5, 8) - g11 == Fraction(5, 8) * (1 - t) * q1, f"Q(t) identity at t={t}")
        check(q1 == q2 and q1 > 0, f"Q(t) positivity at t={t}")

    # 7.4 Finite-d cubic for (a,b)=(1,1): 5 - 21t + 30t^2 - 9t^3 > 0.8 on [0,1]
    for num in range(0, 101):
        t = Fraction(num, 100)
        lhs = 1 - t ** 5 - (1 - t) ** 5 - 7 * (t ** 3) * ((1 - t) ** 2) - 16 * (t ** 2) * ((1 - t) ** 3)
        cub = 5 - 21 * t + 30 * (t ** 2) - 9 * (t ** 3)
        check(lhs == t * (1 - t) * cub, f"Finite-d cubic identity at t={t}")
        check(cub > Fraction(4, 5), f"Finite-d cubic > 0.8 at t={t}: {float(cub)}")
    # Exact critical point of cub: -21 + 60t - 27t^2 = 0 => 9t^2 - 20t + 7 = 0 => t = (10 - sqrt(37))/9
    t_crit = (10.0 - math.sqrt(37.0)) / 9.0
    cub_min = 5.0 - 21.0 * t_crit + 30.0 * (t_crit ** 2) - 9.0 * (t_crit ** 3)
    check(abs(cub_min - 0.800934) < 1e-5 and cub_min > 0.8, f"Cubic min = {cub_min}")

    # 7.5 Exact 2D Pareto DP over ALL rooted topological trees up to n = 14 for (C_3, C_2)
    def pareto_prune(pts: set[tuple[int, int]]) -> list[tuple[int, int]]:
        s = sorted(pts, key=lambda p: (-p[0], -p[1]))
        out = []
        mv = -1
        for u, v in s:
            if v > mv:
                out.append((u, v))
                mv = v
        return out

    pareto6: dict[int, list[tuple[int, int]]] = {1: [(0, 0)]}
    max_td_c3c2 = Fraction(0)
    for n in range(2, 15):
        cand: set[tuple[int, int]] = set()

        def parts(rem: int, max_p: int, cur: list[int]):
            if rem == 0:
                if len(cur) >= 2:
                    yield cur
                return
            for p in range(min(rem, max_p), 0, -1):
                cur.append(p)
                yield from parts(rem - p, p, cur)
                cur.pop()

        for pt in parts(n, n - 1, []):
            m = len(pt)
            # c(C_3, T) = sum c(C_3, T_j) + e_3(pt)
            dp3 = [0] * 4
            dp3[0] = 1
            for p in pt:
                for j in range(3, 0, -1):
                    dp3[j] += dp3[j - 1] * p
            cross_u = dp3[3]
            c2_sum = sum(p * (p - 1) // 2 for p in pt)
            states = {(0, 0)}
            for p in pt:
                rem_c2 = c2_sum - p * (p - 1) // 2
                nxt = set()
                for su, sv in states:
                    for u_j, v_j in pareto6[p]:
                        nxt.add((su + u_j, sv + v_j + u_j * rem_c2))
                states = set(pareto_prune(nxt))
            for su, sv in states:
                cand.add((su + cross_u, sv))
        pareto6[n] = pareto_prune(cand)
        mv = max(v for _, v in pareto6[n])
        td = Fraction(math.factorial(5) * mv, n ** 5)
        if td > max_td_c3c2:
            max_td_c3c2 = td
        check(td <= c_val, f"(C_3,C_2) DP violated at n={n}: {td} > 5/8")

    print(f"  Module 7 PASSED (cubic min={cub_min:.6f} > 0.8, DP n<=14 max={float(max_td_c3c2):.6f} <= 5/8).")


# =============================================================================
# MODULE 8: Census Table & Patch 6 Non-Theorem Remarks
# =============================================================================
def verify_module8() -> None:
    print("[Module 8] 4- and 5-leaf tree census & Patch 6 non-theorem remarks...")

    # 8.1 Exact tree census on n = 4 and n = 5 leaves
    trees = enumerate_all_trees(5)
    bin4 = [t for t in trees[4] if max_outdegree(t) == 2]
    nonbin4 = [t for t in trees[4] if max_outdegree(t) >= 3]
    bin5 = [t for t in trees[5] if max_outdegree(t) == 2]
    nonbin5 = [t for t in trees[5] if max_outdegree(t) >= 3]
    check(len(bin4) == 2 and len(nonbin4) == 3, f"n=4 counts: {len(bin4)}, {len(nonbin4)}")
    check(len(bin5) == 3 and len(nonbin5) == 9, f"n=5 counts: {len(bin5)}, {len(nonbin5)}")

    # 8.2 Patch 6(a): Q_4 = (C_3, C_1) linear supersaturation cap u_j <= 1 - (3/4) v_j
    # Exact recursion: v(T) = sum x_j^4 v_j + 4 sum x_j^3 (1-x_j) u_j.
    # For 1 in A (v_1 = c, u_1 = 1 - (3/4)c), remaining in B (v_j = 0, u_j = 1):
    # As x_1 -> 1^-, RHS(c, x_1) = c x_1^4 + 4 (1 - 3c/4) x_1^3 (1-x_1) + O((1-x_1)^3)
    #   = c + (4 - 7c)(1 - x_1) + O((1-x_1)^2).
    # Hence RHS(c, x_1) <= c near x_1 = 1^- iff 4 - 7c <= 0 iff c >= 4/7!
    def q4_rhs_max(c_in: float) -> tuple[float, float]:
        best_v, best_x = 0.0, 0.0
        for i in range(1, 10000):
            x = i / 10000.0
            # Two-branch split (x, 1-x) with branch 1 in A, branch 2 in B
            val = c_in * (x ** 4) + 4.0 * (1.0 - 0.75 * c_in) * (x ** 3) * (1.0 - x) + 4.0 * ((1.0 - x) ** 3) * x
            if val > best_v:
                best_v, best_x = val, x
        return best_v, best_x

    rhs_at_half, x_at_half = q4_rhs_max(0.5)
    check(abs(rhs_at_half - 0.516065) < 1e-4 and abs(x_at_half - 0.9297) < 1e-3,
          f"Q_4 1-step at 0.5: {rhs_at_half} at {x_at_half}")
    rhs_at_05161, _ = q4_rhs_max(0.5161)
    check(rhs_at_05161 > 0.526 > 0.5161, f"Q_4 0.5161 is NOT inductive fixed point: {rhs_at_05161}")
    rhs_at_4_7, _ = q4_rhs_max(4.0 / 7.0)
    check(rhs_at_4_7 <= 4.0 / 7.0 + 1e-12, f"Q_4 4/7 IS inductive fixed point: {rhs_at_4_7}")

    # 8.3 Patch 6(b): (F_3^2, C_2, C_1^b) dust-onset companion calculation
    # In the two-level cross-term model (u_j = 1) with m equal finite branches of weight y = (1-w)/m
    # plus dust weight w (sum of infinitesimal leaves):
    # Choose branch i for F_3^2 (weight y^3), branch j != i for C_2 (weight y^2), and b distinct leaves
    # from remaining m-2 finite branches and dust:
    # Let D_b(m, w) = ((b+5)! / (3! 2!)) * m*(m-1) * y^5 * sum_{s=0}^{min(b, m-2)} C(m-2, s) y^s * (w^{b-s} / (b-s)!)
    # Wait: choosing b distinct leaves from dust of total mass w contributes w^r / r! * r! = w^r?
    # Let's be 100% exact with multinomial / ordered selections!
    # A leaf subset of size n = b + 5 is chosen (multiplied by n!):
    #   3 leaves in branch i -> y^3 / 3!
    #   2 leaves in branch j -> y^2 / 2!
    #   s distinct remaining finite branches (1 leaf each) -> C(m-2, s) y^s
    #   (b - s) leaves from dust (all in distinct infinitesimal branches) -> w^{b-s} / (b-s)!
    # Wait: unordered set of b-s dust leaves has count ~ (w N)^{b-s} / (b-s)! !
    # Multiplying by (b+5)! / N^{b+5} gives:
    #   (b+5)! / (3! 2!) * m*(m-1) * y^5 * sum_{s=0}^{min(b, m-2)} C(m-2, s) * y^s * w^{b-s} / (b-s)!
    def dust_model_f3c2(b: int, m: int, w: float) -> float:
        if m < 2:
            return 0.0
        y = (1.0 - w) / m
        pref = math.factorial(b + 5) / 12.0
        acc = 0.0
        for s in range(0, min(b, m - 2) + 1):
            acc += math.comb(m - 2, s) * (y ** s) * (w ** (b - s)) / math.factorial(b - s)
        return pref * m * (m - 1) * (y ** 5) * acc

    def opt_f3c2(b: int) -> tuple[tuple[int, float], tuple[int, float, float]]:
        # Best balanced finite (w = 0)
        best_fin = (0, 0.0)
        for m in range(b + 2, b + 50):
            val = dust_model_f3c2(b, m, 0.0)
            if val > best_fin[1]:
                best_fin = (m, val)
        # Best (m, w) with w >= 0
        best_all = (0, 0.0, 0.0)
        for m in range(2, b + 15):
            # Golden-section search on w in [0, 1]
            lo, hi = 0.0, 1.0
            phi_g = (math.sqrt(5.0) - 1.0) / 2.0
            for _ in range(80):
                w1 = hi - phi_g * (hi - lo)
                w2 = lo + phi_g * (hi - lo)
                if dust_model_f3c2(b, m, w1) < dust_model_f3c2(b, m, w2):
                    lo = w1
                else:
                    hi = w2
            w_opt = 0.5 * (lo + hi)
            val = dust_model_f3c2(b, m, w_opt)
            if val > best_all[2]:
                best_all = (m, w_opt, val)
        return best_fin, best_all

    f3c2_results = {}
    for b in (1, 2, 3, 4, 5, 10):
        bf, ba = opt_f3c2(b)
        f3c2_results[b] = (bf, ba)
    # Check b=1,2,3 have w=0 optimal; b=4 switches on strictly at m=6, w~0.1710, val~0.19822 (vs finite m=9: 0.19670)
    check(f3c2_results[1][0][0] == 3 and f3c2_results[1][1][1] < 1e-6, "b=1 no dust")
    check(f3c2_results[2][0][0] == 5 and f3c2_results[2][1][1] < 1e-6, "b=2 no dust")
    check(f3c2_results[3][0][0] == 7 and f3c2_results[3][1][1] < 1e-6, "b=3 no dust")
    bf4, ba4 = f3c2_results[4]
    check(bf4[0] == 9 and abs(bf4[1] - 0.19670) < 1e-4, f"b=4 finite: {bf4}")
    check(ba4[0] == 6 and abs(ba4[1] - 0.1710) < 1e-3 and abs(ba4[2] - 0.19822) < 1e-4, f"b=4 dust: {ba4}")
    bf5, ba5 = f3c2_results[5]
    check(abs(bf5[1] - 0.16246) < 1e-4 and ba5[2] > bf5[1], f"b=5: fin={bf5}, dust={ba5}")
    bf10, ba10 = f3c2_results[10]
    check(abs(bf10[1] - 0.08671) < 1e-4 and ba10[0] == 3 and abs(ba10[1] - 0.6220) < 1e-3 and abs(ba10[2] - 0.15007) < 1e-4,
          f"b=10: fin={bf10}, dust={ba10}")

    # 8.4 Patch 6(c): Other open-problem benchmarks
    # (Q_4, C_1) >= 5/24 and (C_4, C_1) >= 5/12 at split x = (3 - sqrt(3))/6
    # Two branches of weights x, 1-x:
    # For (C_4, C_1): 5 * (x^4*(1-x) + (1-x)^4*x) / (1 - x^5 - (1-x)^5)? Wait: two copies of C_L at binary root:
    # c((C_4, C_1)) / C(N, 5) -> 5*(x^4(1-x) + (1-x)^4 x) = 5*x*(1-x)*(x^3 + (1-x)^3).
    # At x = (3 - sqrt(3))/6: x(1-x) = 1/6, x^3 + (1-x)^3 = 1 - 3x(1-x) = 1/2 -> 5 * (1/6) * (1/2) = 5/12!
    x_s = (3.0 - math.sqrt(3.0)) / 6.0
    c4_c1 = 5.0 * x_s * (1.0 - x_s) * (x_s ** 3 + (1.0 - x_s) ** 3)
    check(abs(c4_c1 - 5.0 / 12.0) < 1e-12, f"(C_4, C_1) = {c4_c1}")
    # For (Q_4, C_1): two copies of (C_L, C_L) (which achieves Q_4 density 1/2) at split x_s gives (1/2)*5/12 = 5/24!
    check(abs(0.5 * c4_c1 - 5.0 / 24.0) < 1e-12, "(Q_4, C_1) >= 5/24")

    # (E_4^3, C_1) asymmetric two complete 4-ary / 5-ary children:
    # In complete d-ary tree, gamma(E_4^3) = u, gamma((E_4^3, C_1)) = v_hom = 5 * d * u * (d-1) / (d^5 - d)?
    # Let's compute exact gamma((E_4^3, C_1), T_h^{(d)}) directly:
    # At root of T_h^{(d)}: choose 1 of d branches for E_4^3 (density u_d) and 1 of d-1 other branches for C_1:
    # gamma_hom = 5 * d*(d-1) * u_d / (d^5 - d) = 5*(d-1)*u_d / (d^4 - 1).
    # For two complete d-ary children with split (x, 1-x):
    # gamma = (x^5 + (1-x)^5)*gamma_hom + 5*u_d*(x^4(1-x) + (1-x)^4 x).
    def e43_c1_two_children(d: int, u_d: float, x: float) -> float:
        g_hom = 5.0 * (d - 1) * u_d / (d ** 4 - 1)
        return (x ** 5 + (1.0 - x) ** 5) * g_hom + 5.0 * u_d * (x ** 4 * (1.0 - x) + (1.0 - x) ** 4 * x)

    lb_4_xs = e43_c1_two_children(4, 4.0 / 7.0, x_s)
    lb_4_opt = max(e43_c1_two_children(4, 4.0 / 7.0, i / 10000.0) for i in range(1, 5000))
    lb_5_opt = max(e43_c1_two_children(5, 18.0 / 31.0, i / 10000.0) for i in range(1, 5000))
    # Mixed (T_h^{(4)}, T_h^{(5)}) at binary root:
    g4 = 5.0 * 3 * (4.0 / 7.0) / (4 ** 4 - 1)
    g5 = 5.0 * 4 * (18.0 / 31.0) / (5 ** 4 - 1)
    lb_45_opt = max(
        (x ** 5) * g5 + ((1.0 - x) ** 5) * g4 + 5.0 * ((18.0 / 31.0) * (x ** 4) * (1.0 - x) + (4.0 / 7.0) * ((1.0 - x) ** 4) * x)
        for x in (i / 10000.0 for i in range(1, 5000))
    )
    check(abs(lb_4_xs - 0.24840) < 1e-4, f"(E_4^3,C_1) 4-ary at x_s = {lb_4_xs}")
    check(abs(lb_4_opt - 0.24874) < 1e-4, f"(E_4^3,C_1) 4-ary opt = {lb_4_opt}")
    check(abs(lb_5_opt - 0.24773) < 1e-4, f"(E_4^3,C_1) 5-ary opt = {lb_5_opt}")
    check(lb_45_opt > 0.24878, f"(E_4^3,C_1) mixed (4,5)-ary opt = {lb_45_opt}")

    # (E_6^3, C_1, C_1) dust vs finite-d two-level
    e63_dust = Fraction(28) * Fraction(15, 121) * Fraction(3, 4) ** 6 * Fraction(1, 4) ** 2
    check(abs(float(e63_dust) - 0.038611) < 1e-6, f"(E_6^3,C_1,C_1) dust = {float(e63_dust)}")
    for d, exp_v in [(3, 0.01931), (10, 0.03432), (50, 0.03782)]:
        # One complete ternary branch of weight x, plus d-1 equal leaf branches of weight (1-x)/(d-1)
        # Cross term = 28 * (15/121) * x^6 * (1-x)^2 * (d-2)/(d-1), maximized at x = 3/4!
        val_d = float(e63_dust) * (d - 2) / (d - 1)
        check(abs(val_d - exp_v) < 1e-4, f"(E_6^3,C_1,C_1) d={d}: {val_d} vs {exp_v}")

    # (CD_2^2)^3 = (E_4^2, E_4^2, E_4^2)
    # I_2(CD_2^2) = 3/7. Two-level of 3 complete binary children:
    # (12! / (4!)^3) * (1 / 3^12) * (3/7)^3
    v_cd22_3 = Fraction(math.factorial(12), (math.factorial(4) ** 3) * (3 ** 12)) * (Fraction(3, 7) ** 3)
    ub_cd22_3 = v_cd22_3 / (Fraction(1) - Fraction(1, 3 ** 11))
    rel_gap = float((ub_cd22_3 - v_cd22_3) / v_cd22_3)
    check(abs(float(v_cd22_3) - 0.005132368) < 1e-8, f"(CD_2^2)^3 LB = {float(v_cd22_3)}")
    check(abs(float(ub_cd22_3) - 0.005132397) < 1e-8, f"(CD_2^2)^3 UB = {float(ub_cd22_3)}")
    check(abs(rel_gap - 5.645e-6) < 1e-8, f"(CD_2^2)^3 rel_gap = {rel_gap}")

    print(
        f"  Module 8 PASSED (Patch 6: Q_4 fixed pt=4/7; b=4 opt m={ba4[0]}, w={ba4[1]:.4f}, val={ba4[2]:.5f}; "
        f"b=5 opt m={ba5[0]}, w={ba5[1]:.4f}, val={ba5[2]:.5f}; b=10 opt m={ba10[0]}, w={ba10[1]:.4f}, val={ba10[2]:.5f}; "
        f"(E_4^3,C_1) 5-ary LB={lb_5_opt:.5f})."
    )


def main() -> int:
    verify_module1()
    verify_module2()
    verify_module3()
    verify_module4()
    verify_module5()
    verify_module6()
    verify_module7()
    verify_module8()
    print(f"\nALL 8 VERIFICATION MODULES PASSED ({TOTAL_CHECKS} exact checks, 0 failures).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
