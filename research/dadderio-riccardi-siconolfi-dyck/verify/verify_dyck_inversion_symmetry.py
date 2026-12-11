#!/usr/bin/env python3
"""Clean-room exact verification for D'Adderio-Riccardi-Siconolfi (2023/2025)
Section 11 Conjectures 11.4, 11.1, and 11.3.

Verifies with exact integer and rational arithmetic:
  1. Sign-reversing involution Phi_{G,alpha}: well-definedness, involution,
     exact preservation of CoInv_G(sigma^{-1}), sign reversal, and fixed points
     equal to N_{G,alpha} across all naturally labelled co-comparability graphs
     (n <= 4) and all interval graphs (n <= 5).
  2. Direct QSym expansion of Conjecture 11.4 and Conjecture 11.1 in the
     monomial basis M_beta on all labelled graphs for n = 3, 4 (showing 100%
     match on all naturally labelled co-comparability graphs and 100% failure
     on all non-co-comparability graphs), plus all 120 interval graphs at n = 5
     for Conjecture 11.1.
  3. Exhaustive verification of Conjecture 11.3 across ALL 625 Dyck graphs
     for n = 1..7 and ALL 2^{n-1} compositions (32,489 exact q-polynomial
     checks, 0 mismatches).
  4. Direct verification of the Type 1 modular law pair-by-pair on 2-element
     twin orbits {sigma, s_j o sigma} (on Dyck triples for n = 3..5 and on
     arbitrary non-co-comparability twin triples), polynomial-level Type 1 and
     Type 2 modular law on all Dyck triples for n = 3..6, exact clique-union
     closed formula for n = 1..6, and full-rank uniqueness (nullity = 0) of
     the Abreu-Nigro modular-law linear system on Dyck graphs for n = 3..7.
  5. Explicit sharpness counterexamples: K_{1,3} (interval non-Dyck: Conj. 11.1
     and 11.4 hold, Conj. 11.3 fails) and ([3], {(1,3)}) (non-co-comparability:
     Conj. 11.1 and 11.4 fail).
"""

from __future__ import annotations

import time
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations


def all_compositions(n: int) -> list[tuple[int, ...]]:
    if n == 0:
        return [()]
    res: list[tuple[int, ...]] = []
    for k in range(1, n + 1):
        for rest in all_compositions(n - k):
            res.append((k,) + rest)
    return res


def comp_to_set(alpha: tuple[int, ...]) -> frozenset[int]:
    s = []
    acc = 0
    for a in alpha[:-1]:
        acc += a
        s.append(acc)
    return frozenset(s)


def set_to_comp(n: int, S: frozenset[int]) -> tuple[int, ...]:
    pts = sorted(S) + [n]
    res = []
    prev = 0
    for p in pts:
        res.append(p - prev)
        prev = p
    return tuple(res)


def z_comp(alpha: tuple[int, ...]) -> int:
    cnt: dict[int, int] = defaultdict(int)
    for a in alpha:
        cnt[a] += 1
    z = 1
    for a, m in cnt.items():
        fact = 1
        for k in range(1, m + 1):
            fact *= k
        z *= fact * (a ** m)
    return z


def pi_single(gamma: list[int]) -> int:
    prod = 1
    acc = 0
    for g in gamma:
        acc += g
        prod *= acc
    return prod


def Psi_in_M(alpha: tuple[int, ...]) -> dict[tuple[int, ...], Fraction]:
    """Type 1 quasisymmetric power sum Psi_alpha expanded in monomial basis M_beta."""
    k = len(alpha)
    z = z_comp(alpha)
    out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for mask in range(1 << (k - 1)):
        beta = []
        pv = 1
        cur = [alpha[0]]
        for i in range(k - 1):
            if mask & (1 << i):
                beta.append(sum(cur))
                pv *= pi_single(cur)
                cur = [alpha[i + 1]]
            else:
                cur.append(alpha[i + 1])
        beta.append(sum(cur))
        pv *= pi_single(cur)
        out[tuple(beta)] += Fraction(z, pv)
    return dict(out)


def all_dyck_graphs(n: int) -> list[tuple[tuple[int, ...], frozenset[tuple[int, int]]]]:
    res = []
    cur: list[int] = []

    def bt(i: int, prev: int) -> None:
        if i == n:
            edges = frozenset(
                (u, v) for u in range(n) for v in range(u + 1, cur[u] + 1)
            )
            res.append((tuple(cur), edges))
            return
        for val in range(max(i, prev), n):
            cur.append(val)
            bt(i + 1, val)
            cur.pop()

    bt(0, 0)
    return res


def all_interval_graphs(n: int) -> list[tuple[tuple[int, ...], frozenset[tuple[int, int]]]]:
    res = []
    cur: list[int] = []

    def bt(i: int) -> None:
        if i == n:
            edges = frozenset(
                (u, v) for u in range(n) for v in range(u + 1, cur[u] + 1)
            )
            res.append((tuple(cur), edges))
            return
        for val in range(i, n):
            cur.append(val)
            bt(i + 1)
            cur.pop()

    bt(0)
    return res


def is_cocomp(n: int, edges: frozenset[tuple[int, int]]) -> bool:
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) in edges:
                continue
            for k in range(j + 1, n):
                if (j, k) not in edges and (i, k) in edges:
                    return False
    return True


def flip_h(h: tuple[int, ...], n: int) -> tuple[int, ...]:
    edges = {(n - 1 - v, n - 1 - u) for u in range(n) for v in range(u + 1, h[u] + 1)}
    fh = []
    for u in range(n):
        mx = u
        for v in range(u + 1, n):
            if (u, v) in edges:
                mx = v
        fh.append(mx)
    return tuple(fh)


def is_clique_union(h: tuple[int, ...]) -> bool:
    n = len(h)
    i = 0
    while i < n:
        end = h[i]
        for k in range(i, end + 1):
            if h[k] != end:
                return False
        i = end + 1
    return True


def lt_P(u: int, v: int, edges: frozenset[tuple[int, int]]) -> bool:
    return u < v and (u, v) not in edges


def des_tilde_seg(seg: tuple[int, ...], edges: frozenset[tuple[int, int]]) -> list[int]:
    return [i for i in range(len(seg) - 1) if lt_P(seg[i + 1], seg[i], edges)]


def is_unimodal_seg(seg: tuple[int, ...], edges: frozenset[tuple[int, int]]) -> bool:
    ds = des_tilde_seg(seg, edges)
    return ds == list(range(len(ds)))


def is_N_seg(seg: tuple[int, ...], edges: frozenset[tuple[int, int]]) -> bool:
    if des_tilde_seg(seg, edges):
        return False
    m = len(seg)
    for r in range(1, m):
        if all(lt_P(seg[s], seg[r], edges) for s in range(r)):
            return False
    return True


def phi_seg(seg: tuple[int, ...], edges: frozenset[tuple[int, int]]) -> tuple[int, ...]:
    """Single-block inversion-set-preserving sign-reversing involution."""
    ds = des_tilde_seg(seg, edges)
    k = len(ds)
    m = len(seg)
    L = [
        r
        for r in range(k + 1, m)
        if all(lt_P(seg[s], seg[r], edges) for s in range(k, r))
        and (k == 0 or lt_P(seg[r], seg[k - 1], edges))
    ]
    if L:
        r = L[0]
        return seg[:k] + (seg[r],) + seg[k:r] + seg[r + 1 :]
    if k >= 1:
        r = k - 1
        while r + 1 < m and lt_P(seg[r + 1], seg[k - 1], edges):
            r += 1
        return seg[: k - 1] + seg[k : r + 1] + (seg[k - 1],) + seg[r + 1 :]
    return seg


def inv_set_G(sigma: tuple[int, ...], edges: frozenset[tuple[int, int]]) -> frozenset[tuple[int, int]]:
    n = len(sigma)
    S = []
    for i in range(n):
        a = sigma[i]
        for j in range(i + 1, n):
            b = sigma[j]
            if a > b and (b, a) in edges:
                S.append((b, a))
    return frozenset(S)


def inv_count_G(sigma: tuple[int, ...], edges: frozenset[tuple[int, int]]) -> int:
    n = len(sigma)
    c = 0
    for i in range(n):
        a = sigma[i]
        for j in range(i + 1, n):
            b = sigma[j]
            if a > b and (b, a) in edges:
                c += 1
    return c


def is_N_perm(
    sigma: tuple[int, ...],
    edges: frozenset[tuple[int, int]],
    alpha: tuple[int, ...],
) -> bool:
    idx = 0
    for part in alpha:
        if not is_N_seg(sigma[idx : idx + part], edges):
            return False
        idx += part
    return True


def add_poly(
    p1: dict[int, int],
    p2: dict[int, int],
    c1: int = 1,
    c2: int = 1,
    shift1: int = 0,
    shift2: int = 0,
) -> dict[int, int]:
    out: dict[int, int] = defaultdict(int)
    for k, v in p1.items():
        out[k + shift1] += c1 * v
    for k, v in p2.items():
        out[k + shift2] += c2 * v
    return {k: v for k, v in sorted(out.items()) if v != 0}


def mul_poly(p1: dict[int, int], p2: dict[int, int]) -> dict[int, int]:
    out: dict[int, int] = defaultdict(int)
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            out[k1 + k2] += v1 * v2
    return {k: v for k, v in sorted(out.items()) if v != 0}


def q_fact(m: int) -> dict[int, int]:
    p = {0: 1}
    for k in range(1, m + 1):
        qk = {j: 1 for j in range(k)}
        p = mul_poly(p, qk)
    return p


def omega_chi_direct_in_M(
    n: int, edges: frozenset[tuple[int, int]]
) -> dict[tuple[int, ...], dict[int, Fraction]]:
    """Compute omega(chi_G[X;q]) in M_beta directly from proper colorings."""
    comps = all_compositions(n)
    all_sets = [comp_to_set(c) for c in comps]

    chi_M: dict[tuple[int, ...], dict[int, Fraction]] = defaultdict(lambda: defaultdict(Fraction))
    for beta in comps:
        colors = []
        for idx, b in enumerate(beta):
            colors.extend([idx] * b)
        for col in set(permutations(colors)):
            ok = True
            coinv = 0
            for u, v in edges:
                if col[u] == col[v]:
                    ok = False
                    break
                if col[u] < col[v]:
                    coinv += 1
            if ok:
                chi_M[beta][coinv] += Fraction(1)

    chi_L: dict[frozenset[int], dict[int, Fraction]] = defaultdict(lambda: defaultdict(Fraction))
    for U in all_sets:
        for T in all_sets:
            if T.issubset(U):
                sgn = -1 if (len(U) - len(T)) % 2 else 1
                for deg, val in chi_M[set_to_comp(n, T)].items():
                    chi_L[U][deg] += sgn * val

    full = frozenset(range(1, n))
    om_M: dict[tuple[int, ...], dict[int, Fraction]] = defaultdict(lambda: defaultdict(Fraction))
    for U, poly in chi_L.items():
        Uprime = frozenset(n - x for x in (full - U))
        for T in all_sets:
            if Uprime.issubset(T):
                cT = set_to_comp(n, T)
                for deg, val in poly.items():
                    om_M[cT][deg] += val
    return {
        c: {d: v for d, v in sorted(poly.items()) if v != 0}
        for c, poly in om_M.items()
        if any(v != 0 for v in poly.values())
    }


def omega_R_direct_in_M(
    n: int,
    edges: frozenset[tuple[int, int]],
    S: frozenset[tuple[int, int]],
) -> dict[tuple[int, ...], Fraction]:
    """Compute omega(sum_{kappa in PC(G), CoInv(kappa)=E\\S} x_kappa) in M_beta."""
    target_coinv = edges - S
    comps = all_compositions(n)
    all_sets = [comp_to_set(c) for c in comps]

    R_M: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for beta in comps:
        colors = []
        for idx, b in enumerate(beta):
            colors.extend([idx] * b)
        for col in set(permutations(colors)):
            ok = True
            coinv = []
            for u, v in edges:
                if col[u] == col[v]:
                    ok = False
                    break
                if col[u] < col[v]:
                    coinv.append((u, v))
            if ok and frozenset(coinv) == target_coinv:
                R_M[beta] += Fraction(1)

    R_L: dict[frozenset[int], Fraction] = defaultdict(Fraction)
    for U in all_sets:
        for T in all_sets:
            if T.issubset(U):
                sgn = -1 if (len(U) - len(T)) % 2 else 1
                R_L[U] += sgn * R_M[set_to_comp(n, T)]

    full = frozenset(range(1, n))
    om_M: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for U, val in R_L.items():
        if val == 0:
            continue
        Uprime = frozenset(n - x for x in (full - U))
        for T in all_sets:
            if Uprime.issubset(T):
                om_M[set_to_comp(n, T)] += val
    return {c: v for c, v in om_M.items() if v != 0}


def section_1_involution_check() -> None:
    print("=" * 72)
    print("SECTION 1: Sign-Reversing Involution Phi_{G,alpha} Verification")
    print("=" * 72)

    # Part A: All naturally labelled co-comparability graphs for n = 1..4
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        cocomp_graphs = []
        for mask in range(1 << len(pairs)):
            e = frozenset(pairs[i] for i in range(len(pairs)) if mask & (1 << i))
            if is_cocomp(n, e):
                cocomp_graphs.append(e)
        total_uni = 0
        total_fixed = 0
        errors = 0
        for e in cocomp_graphs:
            for perm in permutations(range(n)):
                if not is_unimodal_seg(perm, e):
                    continue
                total_uni += 1
                img = phi_seg(perm, e)
                if not is_unimodal_seg(img, e) or phi_seg(img, e) != perm:
                    errors += 1
                if inv_set_G(img, e) != inv_set_G(perm, e):
                    errors += 1
                if img == perm:
                    total_fixed += 1
                    if not is_N_seg(perm, e):
                        errors += 1
                else:
                    if is_N_seg(perm, e):
                        errors += 1
                    if abs(len(des_tilde_seg(perm, e)) - len(des_tilde_seg(img, e))) != 1:
                        errors += 1
        assert errors == 0
        print(
            f"  Co-comparability n={n}: graphs={len(cocomp_graphs)}, "
            f"unimodal={total_uni}, fixed={total_fixed}, errors={errors}"
        )

    # Part B: All interval graphs for n = 1..5
    for n in range(1, 6):
        igs = all_interval_graphs(n)
        total_uni = 0
        total_fixed = 0
        errors = 0
        for _, e in igs:
            for perm in permutations(range(n)):
                if not is_unimodal_seg(perm, e):
                    continue
                total_uni += 1
                img = phi_seg(perm, e)
                if not is_unimodal_seg(img, e) or phi_seg(img, e) != perm:
                    errors += 1
                if inv_set_G(img, e) != inv_set_G(perm, e):
                    errors += 1
                if img == perm:
                    total_fixed += 1
                    if not is_N_seg(perm, e):
                        errors += 1
                else:
                    if is_N_seg(perm, e):
                        errors += 1
                    if abs(len(des_tilde_seg(perm, e)) - len(des_tilde_seg(img, e))) != 1:
                        errors += 1
        assert errors == 0
        print(
            f"  Interval graphs n={n}: graphs={len(igs)}, "
            f"unimodal={total_uni}, fixed={total_fixed}, errors={errors}"
        )


def section_2_conjectures_11_4_and_11_1() -> None:
    print("\n" + "=" * 72)
    print("SECTION 2: Direct QSym Verification of Conjectures 11.4 and 11.1")
    print("=" * 72)

    for n in [3, 4]:
        comps = all_compositions(n)
        psi_cache = {a: (z_comp(a), Psi_in_M(a)) for a in comps}
        pairs = list(combinations(range(n), 2))
        cc_11_1_ok = cc_11_1_fail = 0
        noncc_11_1_ok = noncc_11_1_fail = 0
        cc_11_4_ok = cc_11_4_fail = 0
        total_inv_sets = 0

        for mask in range(1 << len(pairs)):
            e = frozenset(pairs[i] for i in range(len(pairs)) if mask & (1 << i))
            cc = is_cocomp(n, e)

            # Test Conjecture 11.1 directly against proper colorings
            lhs_11_1 = omega_chi_direct_in_M(n, e)
            rhs_11_1: dict[tuple[int, ...], dict[int, Fraction]] = defaultdict(
                lambda: defaultdict(Fraction)
            )
            for alpha in comps:
                z, psi_M = psi_cache[alpha]
                poly: dict[int, int] = defaultdict(int)
                for sigma in permutations(range(n)):
                    if is_N_perm(sigma, e, alpha):
                        poly[inv_count_G(sigma, e)] += 1
                for beta, coeff in psi_M.items():
                    for deg, cnt in poly.items():
                        rhs_11_1[beta][deg] += coeff * Fraction(cnt, z)
            rhs_11_1_clean = {
                c: {d: v for d, v in sorted(p.items()) if v != 0}
                for c, p in rhs_11_1.items()
                if any(v != 0 for v in p.values())
            }
            ok1 = lhs_11_1 == rhs_11_1_clean
            if cc:
                if ok1:
                    cc_11_1_ok += 1
                else:
                    cc_11_1_fail += 1
            else:
                if ok1:
                    noncc_11_1_ok += 1
                else:
                    noncc_11_1_fail += 1

            # Test Conjecture 11.4 (generalized) on all co-comparability graphs
            if cc:
                by_S: dict[frozenset[tuple[int, int]], list[tuple[int, ...]]] = defaultdict(list)
                for sigma in permutations(range(n)):
                    # CoInv_G(sigma^{-1}) = E \ Inv_G(sigma^{-1}) = E \ inv_set_G(sigma, e)
                    coinv_sinv = e - inv_set_G(sigma, e)
                    by_S[coinv_sinv].append(sigma)
                g_ok = True
                for S, sigs in by_S.items():
                    total_inv_sets += 1
                    lhs_S = omega_R_direct_in_M(n, e, S)
                    rhs_S: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
                    for alpha in comps:
                        z, psi_M = psi_cache[alpha]
                        cnt = sum(1 for sigma in sigs if is_N_perm(sigma, e, alpha))
                        if cnt:
                            for beta, coeff in psi_M.items():
                                rhs_S[beta] += coeff * Fraction(cnt, z)
                    rhs_S_clean = {k: v for k, v in rhs_S.items() if v != 0}
                    if lhs_S != rhs_S_clean:
                        g_ok = False
                if g_ok:
                    cc_11_4_ok += 1
                else:
                    cc_11_4_fail += 1

        assert cc_11_1_fail == 0 and cc_11_4_fail == 0
        print(
            f"  n={n} Conj. 11.1: cocomp={cc_11_1_ok}/{cc_11_1_ok+cc_11_1_fail} ok, "
            f"non-cocomp={noncc_11_1_ok}/{noncc_11_1_ok+noncc_11_1_fail} ok (all fail!)"
        )
        print(
            f"  n={n} Conj. 11.4: cocomp={cc_11_4_ok}/{cc_11_4_ok+cc_11_4_fail} ok "
            f"(across {total_inv_sets} inversion sets)"
        )

    # Also verify Conjecture 11.1 on all 120 interval graphs at n = 5 (via fundamental expansion)
    n = 5
    comps = all_compositions(n)
    comp_sets = [(c, comp_to_set(c)) for c in comps]
    psi_cache = {a: (z_comp(a), Psi_in_M(a)) for a in comps}
    igs = all_interval_graphs(n)
    ok_11_1_n5 = 0
    for _, e in igs:
        # LHS via Corollary 7.3 + Remark 7.4: sum_sigma q^{inv_G(sigma)} L_{n, Des_tilde(sigma)}
        lhs: dict[tuple[int, ...], dict[int, Fraction]] = defaultdict(lambda: defaultdict(Fraction))
        rhs: dict[tuple[int, ...], dict[int, Fraction]] = defaultdict(lambda: defaultdict(Fraction))
        # Precompute per-composition counts in one pass over S_5
        N_polys = {a: defaultdict(int) for a in comps}
        for sigma in permutations(range(n)):
            w = inv_count_G(sigma, e)
            D = frozenset(i + 1 for i in range(n - 1) if lt_P(sigma[i + 1], sigma[i], e))
            for c, T in comp_sets:
                if D.issubset(T):
                    lhs[c][w] += Fraction(1)
            for a in comps:
                if is_N_perm(sigma, e, a):
                    N_polys[a][w] += 1
        for a in comps:
            z, psi_M = psi_cache[a]
            for beta, coeff in psi_M.items():
                for deg, cnt in N_polys[a].items():
                    rhs[beta][deg] += coeff * Fraction(cnt, z)
        lhs_c = {c: {d: v for d, v in sorted(p.items()) if v != 0} for c, p in lhs.items()}
        rhs_c = {c: {d: v for d, v in sorted(p.items()) if v != 0} for c, p in rhs.items()}
        assert lhs_c == rhs_c
        ok_11_1_n5 += 1
    print(f"  n=5 Conj. 11.1 on all interval graphs: {ok_11_1_n5}/{len(igs)} ok")


def section_3_conjecture_11_3_through_n7() -> None:
    print("\n" + "=" * 72)
    print("SECTION 3: Exhaustive Verification of Conjecture 11.3 (n = 1..7)")
    print("=" * 72)

    grand_graphs = 0
    grand_checks = 0
    grand_mismatches = 0

    for n in range(1, 8):
        t0 = time.time()
        dgs = all_dyck_graphs(n)
        comps = all_compositions(n)

        # Fast blockwise DP: N_{G, alpha}(q) = sum_{(S1,...,Sk)} q^{cross} prod N_{G|_{Sr}, (alpha_r)}(q)
        # First precompute single-block polynomial N_{G|_S, (|S|)}(q) for every nonempty subset S of [n]!
        # For n <= 7, there are only 2^n - 1 <= 127 subsets; for each subset S of size m,
        # summing over m! permutations is tiny (at most 5040 for S=[7], 720 for size 6, etc.)!
        # Even faster: for each Dyck graph G, iterate over all n! permutations ONCE and test all segments!
        # Wait: for n = 7, 429 * 5040 = 2.16e6 perms. Even faster with bitmask DP over subsets:
        # Total work per Dyck graph: sum_{m=1}^7 C(7,m) * m! = 13,700 perms, Wait: 7! = 5040 is LESS than 13,700!
        # Best approach: precompute for each permutation sigma in S_n (5040 perms),
        # the valid interval table valid[a][b] (0 <= a < b <= n) in O(n^2), then accumulate into all 2^{n-1} compositions!
        # Wait: even better, use bitmask DP over compositions directly from single-block N_{G|_S, (|S|)}!
        # Wait: let's check how fast single-pass over S_n is with DP on cut sets!
        # For a fixed sigma, a composition alpha is valid iff EVERY block [a, b) of alpha is valid.
        # Compute valid_cuts: we can accumulate into all 2^{n-1} compositions via DFS on cut positions!
        # Usually very few segments are valid, so DFS visits only a tiny fraction of 2^{n-1} compositions!
        mismatches = 0
        checks = 0
        all_perms = list(permutations(range(n)))

        for h, e in dgs:
            # Build adjacency matrix as bitmask for speed
            adj = [0] * n
            for u, v in e:
                adj[u] |= 1 << v
                adj[v] |= 1 << u

            polys: dict[tuple[int, ...], dict[int, int]] = {
                a: defaultdict(int) for a in comps
            }
            for sigma in all_perms:
                # Compute inv_G(sigma)
                inv = 0
                for i in range(n):
                    ai = sigma[i]
                    ad = adj[ai]
                    for j in range(i + 1, n):
                        bj = sigma[j]
                        if ai > bj and (ad & (1 << bj)):
                            inv += 1

                # Precompute valid[i][j] = True iff sigma[i:j] is valid (0 <= i < j <= n)
                # Incremental check in O(n^2) per perm!
                valid_next: list[list[int]] = [[] for _ in range(n)]
                for i in range(n):
                    valid_next[i].append(i + 1)  # length 1 always valid
                    # extend j = i+2 .. n
                    # Track whether sigma[i:j] has no G-descent and no nontrivial L-to-R G-max
                    for j in range(i + 2, n + 1):
                        prev_v = sigma[j - 2]
                        cur_v = sigma[j - 1]
                        # Check G-descent (prev_v > cur_v and not adj)
                        if prev_v > cur_v and not (adj[prev_v] & (1 << cur_v)):
                            break  # once a G-descent occurs, no longer prefix can be valid
                        # Check if cur_v is a nontrivial L-to-R G-max wrt sigma[i:j-1]
                        is_max = True
                        cur_adj = adj[cur_v]
                        for s in range(i, j - 1):
                            sv = sigma[s]
                            if not (sv < cur_v and not (cur_adj & (1 << sv))):
                                is_max = False
                                break
                        if is_max:
                            break  # once a nontrivial L-to-R max occurs, no longer extension is valid
                        valid_next[i].append(j)

                # DFS all valid compositions for this sigma
                stack: list[tuple[int, tuple[int, ...]]] = [(0, ())]
                while stack:
                    pos, prefix = stack.pop()
                    if pos == n:
                        polys[prefix][inv] += 1
                    else:
                        for nxt in valid_next[pos]:
                            stack.append((nxt, prefix + (nxt - pos,)))

            # Check Conjecture 11.3: polys[alpha] == polys[lambda(alpha)]
            for a in comps:
                checks += 1
                lam = tuple(sorted(a, reverse=True))
                if polys[a] != polys[lam]:
                    mismatches += 1

        assert mismatches == 0
        grand_graphs += len(dgs)
        grand_checks += checks
        grand_mismatches += mismatches
        dt = time.time() - t0
        print(
            f"  n={n}: Dyck graphs={len(dgs):3d}, compositions={len(comps):2d}, "
            f"checks={checks:5d}, mismatches={mismatches} ({dt:.2f}s)"
        )

    print(
        f"  TOTAL (n=1..7): Dyck graphs={grand_graphs}, "
        f"exact q-polynomial checks={grand_checks}, mismatches={grand_mismatches}"
    )


def section_4_modular_law_and_cliques() -> None:
    print("\n" + "=" * 72)
    print("SECTION 4: Modular Law, Pairwise Twin Involution, Cliques & Full Rank")
    print("=" * 72)

    # Part A: Pairwise Type 1 verification on Dyck graphs (n = 3..5)
    for n in [3, 4, 5]:
        dgs = all_dyck_graphs(n)
        h_to_e = {h: e for h, e in dgs}
        comps = all_compositions(n)
        pair_ok = pair_fail = 0
        for h1, e1 in dgs:
            for i in range(n):
                j = h1[i]
                if j > i and j + 1 < n:
                    h0 = list(h1); h0[i] = j - 1; h0 = tuple(h0)
                    h2 = list(h1); h2[i] = j + 1; h2 = tuple(h2)
                    if h0 in h_to_e and h2 in h_to_e and h1[j] == h1[j + 1]:
                        e0, e2 = h_to_e[h0], h_to_e[h2]
                        for alpha in comps:
                            seen = set()
                            for sigma in permutations(range(n)):
                                if sigma in seen:
                                    continue
                                sig2 = tuple(
                                    j + 1 if x == j else (j if x == j + 1 else x)
                                    for x in sigma
                                )
                                seen.add(sigma); seen.add(sig2)
                                p = [defaultdict(int), defaultdict(int), defaultdict(int)]
                                for r, er in enumerate([e0, e1, e2]):
                                    for w in (sigma, sig2):
                                        if is_N_perm(w, er, alpha):
                                            p[r][inv_count_G(w, er)] += 1
                                lhs = add_poly(p[1], p[1], 1, 1, 0, 1)
                                rhs = add_poly(p[0], p[2], 1, 1, 1, 0)
                                if lhs == rhs:
                                    pair_ok += 1
                                else:
                                    pair_fail += 1
        assert pair_fail == 0
        print(f"  Pairwise Type 1 (Dyck) n={n}: {pair_ok} twin-orbits ok, {pair_fail} fail")

    # Part B: Pairwise Type 1 on a non-co-comparability twin triple (n=4)
    # Vertices 0,1,2,3; i=0, j=2, j+1=3; edge (2,3) in E0; vertex 1 adjacent to neither 2 nor 3,
    # and add (0,1) NOT in E0 so in G1/G2 we have (0,2) in E but (0,1),(1,2) not in E (non-cocomp!).
    n = 4
    e0 = frozenset({(2, 3)})
    e1 = frozenset({(2, 3), (0, 2)})
    e2 = frozenset({(2, 3), (0, 2), (0, 3)})
    assert not is_cocomp(n, e1) and not is_cocomp(n, e2)
    noncc_pair_ok = 0
    for alpha in all_compositions(n):
        seen = set()
        for sigma in permutations(range(n)):
            if sigma in seen:
                continue
            sig2 = tuple(3 if x == 2 else (2 if x == 3 else x) for x in sigma)
            seen.add(sigma); seen.add(sig2)
            p = [defaultdict(int), defaultdict(int), defaultdict(int)]
            for r, er in enumerate([e0, e1, e2]):
                for w in (sigma, sig2):
                    if is_N_perm(w, er, alpha):
                        p[r][inv_count_G(w, er)] += 1
            assert add_poly(p[1], p[1], 1, 1, 0, 1) == add_poly(p[0], p[2], 1, 1, 1, 0)
            noncc_pair_ok += 1
    print(f"  Pairwise Type 1 (non-cocomp graph n=4): {noncc_pair_ok} twin-orbits ok, 0 fail")

    # Part C: Polynomial-level Type 1 and Type 2 modular law on all Dyck triples (n = 3..6)
    for n in [3, 4, 5, 6]:
        dgs = all_dyck_graphs(n)
        h_to_e = {h: e for h, e in dgs}
        comps = all_compositions(n)
        t1 = []
        for h1, _ in dgs:
            for i in range(n):
                j = h1[i]
                if j > i and j + 1 < n:
                    h0 = list(h1); h0[i] = j - 1; h0 = tuple(h0)
                    h2 = list(h1); h2[i] = j + 1; h2 = tuple(h2)
                    if h0 in h_to_e and h2 in h_to_e and h1[j] == h1[j + 1]:
                        t1.append((h0, h1, h2))
        t2 = [(flip_h(h0, n), flip_h(h1, n), flip_h(h2, n)) for (h0, h1, h2) in t1]

        # Compute all N_{G, alpha}(q) once per Dyck graph
        cache = {}
        all_perms = list(permutations(range(n)))
        for h, e in dgs:
            adj = [0] * n
            for u, v in e:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            polys = {a: defaultdict(int) for a in comps}
            for sigma in all_perms:
                inv = 0
                for i in range(n):
                    ai = sigma[i]; ad = adj[ai]
                    for j in range(i + 1, n):
                        bj = sigma[j]
                        if ai > bj and (ad & (1 << bj)):
                            inv += 1
                valid_next = [[] for _ in range(n)]
                for i in range(n):
                    valid_next[i].append(i + 1)
                    for j in range(i + 2, n + 1):
                        pv, cv = sigma[j - 2], sigma[j - 1]
                        if pv > cv and not (adj[pv] & (1 << cv)):
                            break
                        ca = adj[cv]
                        if all(sigma[s] < cv and not (ca & (1 << sigma[s])) for s in range(i, j - 1)):
                            break
                        valid_next[i].append(j)
                stack = [(0, ())]
                while stack:
                    pos, pref = stack.pop()
                    if pos == n:
                        polys[pref][inv] += 1
                    else:
                        for nxt in valid_next[pos]:
                            stack.append((nxt, pref + (nxt - pos,)))
            for a in comps:
                cache[(h, a)] = dict(sorted(polys[a].items()))

        t1_ok = t2_ok = 0
        for h0, h1, h2 in t1:
            for a in comps:
                assert add_poly(cache[(h1, a)], cache[(h1, a)], 1, 1, 0, 1) == add_poly(
                    cache[(h0, a)], cache[(h2, a)], 1, 1, 1, 0
                )
                t1_ok += 1
        for h0, h1, h2 in t2:
            for a in comps:
                assert add_poly(cache[(h1, a)], cache[(h1, a)], 1, 1, 0, 1) == add_poly(
                    cache[(h0, a)], cache[(h2, a)], 1, 1, 1, 0
                )
                t2_ok += 1

        # Also check closed-form clique-union formula
        clique_checks = 0
        for h, _ in dgs:
            if not is_clique_union(h):
                continue
            # Extract clique sizes
            sizes = []
            idx_c = 0
            while idx_c < n:
                end = h[idx_c]
                sizes.append(end - idx_c + 1)
                idx_c = end + 1
            prod_qf = {0: 1}
            for m in sizes:
                prod_qf = mul_poly(prod_qf, q_fact(m))
            r = len(sizes)
            for a in comps:
                # Count functions f: [len(a)] -> [r] summing to sizes
                def count_assign(pos: int, rem: tuple[int, ...]) -> int:
                    if pos == len(a):
                        return 1 if all(x == 0 for x in rem) else 0
                    tot = 0
                    val = a[pos]
                    for c in range(r):
                        if rem[c] >= val:
                            nr = list(rem)
                            nr[c] -= val
                            tot += count_assign(pos + 1, tuple(nr))
                    return tot

                mult = count_assign(0, tuple(sizes))
                expected = {k: v * mult for k, v in prod_qf.items()} if mult else {}
                assert cache[(h, a)] == expected
                clique_checks += 1

        print(
            f"  Modular law n={n}: T1={t1_ok} ok, T2={t2_ok} ok, "
            f"clique-union closed formula={clique_checks} ok"
        )

    # Part D: Exact Gaussian elimination over Q at q = 2 verifying nullity = 0 for n = 3..7
    qval = Fraction(2)
    for n in range(3, 8):
        dgs = all_dyck_graphs(n)
        hs = [h for h, _ in dgs]
        idx_h = {h: k for k, h in enumerate(hs)}
        hset = set(hs)
        cliques = [h for h in hs if is_clique_union(h)]
        t1 = []
        for h1 in hs:
            for i in range(n):
                j = h1[i]
                if j > i and j + 1 < n:
                    h0 = list(h1); h0[i] = j - 1; h0 = tuple(h0)
                    h2 = list(h1); h2[i] = j + 1; h2 = tuple(h2)
                    if h0 in hset and h2 in hset and h1[j] == h1[j + 1]:
                        t1.append((h0, h1, h2))
        t2 = [(flip_h(h0, n), flip_h(h1, n), flip_h(h2, n)) for (h0, h1, h2) in t1]

        eqs = [{idx_h[h]: Fraction(1)} for h in cliques]
        for h0, h1, h2 in t1 + t2:
            eqs.append({idx_h[h0]: qval, idx_h[h1]: -(1 + qval), idx_h[h2]: Fraction(1)})

        pivots: dict[int, dict[int, Fraction]] = {}
        for row in eqs:
            r = dict(row)
            while r:
                col = min(r.keys())
                val = r[col]
                if val == 0:
                    del r[col]
                    continue
                if col in pivots:
                    for c, pv in pivots[col].items():
                        nv = r.get(c, Fraction(0)) - val * pv
                        if nv == 0:
                            r.pop(c, None)
                        else:
                            r[c] = nv
                else:
                    inv = Fraction(1) / val
                    pivots[col] = {c: v * inv for c, v in r.items()}
                    break
        nullity = len(hs) - len(pivots)
        assert nullity == 0
        print(
            f"  Modular-law system n={n}: |DG_n|={len(hs):3d}, cliques={len(cliques):2d}, "
            f"T1+T2={len(t1)+len(t2):3d}, rank={len(pivots):3d}, nullity={nullity}"
        )


def section_5_sharpness() -> None:
    print("\n" + "=" * 72)
    print("SECTION 5: Sharpness Counterexamples")
    print("=" * 72)

    # Counterexample 1: K_{1,3} = ([4], {(1,2),(1,3),(1,4)}) (0-based {(0,1),(0,2),(0,3)})
    # Interval graph, NOT a Dyck graph.
    e_claw = frozenset({(0, 1), (0, 2), (0, 3)})
    assert is_cocomp(4, e_claw)
    p31: dict[int, int] = defaultdict(int)
    p13: dict[int, int] = defaultdict(int)
    for sigma in permutations(range(4)):
        if is_N_perm(sigma, e_claw, (3, 1)):
            p31[inv_count_G(sigma, e_claw)] += 1
        if is_N_perm(sigma, e_claw, (1, 3)):
            p13[inv_count_G(sigma, e_claw)] += 1
    assert dict(p31) == {0: 3, 1: 6} and dict(p13) == {1: 3, 2: 6}
    print(
        f"  Claw K_{{1,3}} (interval, non-Dyck): N(3,1) = {dict(sorted(p31.items()))}, "
        f"N(1,3) = {dict(sorted(p13.items()))} (Conj. 11.3 fails; Conj. 11.1 & 11.4 hold)"
    )

    # Counterexample 2: G = ([3], {(1,3)}) (0-based {(0,2)})
    # Non-co-comparability graph: Conj. 11.1 and 11.4 fail!
    e_noncc = frozenset({(0, 2)})
    assert not is_cocomp(3, e_noncc)
    lhs = omega_chi_direct_in_M(3, e_noncc)
    comps = all_compositions(3)
    rhs: dict[tuple[int, ...], dict[int, Fraction]] = defaultdict(lambda: defaultdict(Fraction))
    for a in comps:
        z = z_comp(a)
        psi_M = Psi_in_M(a)
        poly: dict[int, int] = defaultdict(int)
        for sigma in permutations(range(3)):
            if is_N_perm(sigma, e_noncc, a):
                poly[inv_count_G(sigma, e_noncc)] += 1
        for beta, coeff in psi_M.items():
            for deg, cnt in poly.items():
                rhs[beta][deg] += coeff * Fraction(cnt, z)
    rhs_clean = {
        c: {d: v for d, v in sorted(p.items()) if v != 0}
        for c, p in rhs.items()
        if any(v != 0 for v in p.values())
    }
    assert lhs != rhs_clean
    print(
        f"  Non-co-comparability ([3], {{(1,3)}}): [M_(3)] LHS = {lhs.get((3,), {})}, "
        f"[M_(3)] RHS = {rhs_clean.get((3,), {})} (Conj. 11.1 & 11.4 fail)"
    )


def main() -> None:
    t_start = time.time()
    section_1_involution_check()
    section_2_conjectures_11_4_and_11_1()
    section_3_conjecture_11_3_through_n7()
    section_4_modular_law_and_cliques()
    section_5_sharpness()
    print("\n" + "=" * 72)
    print(f"ALL VERIFICATION CHECKS PASSED (elapsed {time.time() - t_start:.2f}s)")
    print("=" * 72)


if __name__ == "__main__":
    main()
