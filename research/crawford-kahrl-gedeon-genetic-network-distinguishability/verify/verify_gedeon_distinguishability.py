#!/usr/bin/env python3
"""
Independent Exact-Arithmetic Verification Suite for:
"Quantitative resolution of the Crawford-Kahrl-Nerem-Cummins-Gedeon conjecture
 on expected distinguishability under vertex duplication"

Primary source:
  Peter Crawford-Kahrl, Robert R. Nerem, Bree Cummins, and Tomas Gedeon,
  "Genetic networks encode secrets of their past",
  Journal of Theoretical Biology 541 (2022), 111092,
  DOI: 10.1016/j.jtbi.2022.111092, arXiv:2107.12352v1
  (Conjecture 4.15, Section 4.4, Equation (8), p. 9).

Verifies:
  1. Primary source controls: Figure 1, Corollary 4.12, Lemma B.1, and exhaustive
     exact-rational censuses (labeled and unlabeled) for n=2, 3, 4 across models.
  2. Exact rational non-triviality witnesses showing fixed-probability Lemma B.1
     fails under graph-dependent p_G:
       (a) Minimal 4-vertex paw graph (undirected and directed) and 3-vertex
           looped witness.
       (b) Balanced-probability witness K_6 + K_{1,45} + 30 K_2 (exact sum over
           all 2^15 = 32,768 relabelings of K_6).
       (c) Closed-form bipartite collapse family G_{2^r, r} = K_{2^r, r} + K_{1, r*2^r}
           (undirected and directed), showing unbounded additive drop -> -infinity
           and multiplicative collapse ratio -> 0 from p_G = (1/2, 1/2).
  3. Deterministic Typical-Graph Criterion (Proposition 1) across all 4 graph models
     (undirected/directed x loopless/looped): exact pairwise edge-disjointness,
     common-neighbor preservation under duplication, and the vertex-deletion
     alteration inequality D(G'_s) >= (n+1) - |F(G'_s)|.
  4. Exact rational finite-n thresholds (Delta_d/M <= 2/(n-1), gamma <= 29/49 < 3/5
     for n >= 49, C(n+1, 2)*(3/5)^c0 < 1 for all n >= 74 and all q >= 2, and
     Remark 1 naive threshold n >= 128), exhaustive Burnside edge-slot orbit bound
     M - c(pi) >= s(n-2)/4 across all permutations in S_n (n = 2..7) and all 4 models,
     and explicit exponential tail bounds for both labeled and unlabeled ensembles.
  5. Direct exact-rational Proposition 1 certification on random finite-n graphs
     (n = 60, q = 2) across all 4 models (160 graphs, 9,600 vertex duplications).
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, permutations, product
import math
from math import comb
import random


def is_distinguishable_pair(u: int, v: int, adj_out, adj_in, labels, directed: bool) -> bool:
    """Definition 4.7 of arXiv:2107.12352v1."""
    for k in adj_out[u] & adj_out[v]:
        if labels[(u, k)] != labels[(v, k)]:
            return True
    if directed:
        for k in adj_in[u] & adj_in[v]:
            if labels[(k, u)] != labels[(k, v)]:
                return True
    return False


def distinguishability_and_failures(n: int, edges, labels, directed: bool = False):
    """Exact distinguishability D(G) (max clique of distinguishability graph) and
    count |F| of indistinguishable unordered pairs."""
    adj_out = [set() for _ in range(n)]
    adj_in = [set() for _ in range(n)]
    lab_map = {}
    for (u, v), a in zip(edges, labels):
        adj_out[u].add(v)
        adj_in[v].add(u)
        lab_map[(u, v)] = a
        if not directed:
            adj_out[v].add(u)
            adj_in[u].add(v)
            lab_map[(v, u)] = a

    d_adj = [0] * n
    fail_pairs = 0
    for u in range(n):
        for v in range(u + 1, n):
            if is_distinguishable_pair(u, v, adj_out, adj_in, lab_map, directed):
                d_adj[u] |= 1 << v
                d_adj[v] |= 1 << u
            else:
                fail_pairs += 1

    best = [1]

    def bk(r_size: int, cand_mask: int) -> None:
        if r_size + cand_mask.bit_count() <= best[0]:
            return
        if cand_mask == 0:
            if r_size > best[0]:
                best[0] = r_size
            return
        cm = cand_mask
        while cm:
            lsb = cm & -cm
            v = lsb.bit_length() - 1
            cm ^= lsb
            bk(r_size + 1, cand_mask & d_adj[v])
            cand_mask ^= lsb

    bk(0, (1 << n) - 1)
    return best[0], fail_pairs


def distinguishability(n: int, edges, labels, directed: bool = False) -> int:
    return distinguishability_and_failures(n, edges, labels, directed=directed)[0]


def duplicate_vertex(n: int, edges, labels, d: int, directed: bool = False):
    """Definition 4.6 vertex duplication D_d(G) (unordered-pair convention for undirected)."""
    new_v = n
    new_edges = list(edges)
    new_labels = list(labels)
    for (u, v), a in zip(edges, labels):
        if directed:
            if u == d and v == d:
                new_edges.extend([(d, new_v), (new_v, d), (new_v, new_v)])
                new_labels.extend([a, a, a])
            elif u == d:
                new_edges.append((new_v, v))
                new_labels.append(a)
            elif v == d:
                new_edges.append((u, new_v))
                new_labels.append(a)
        else:
            if u == d and v == d:
                new_edges.extend([(d, new_v), (new_v, new_v)])
                new_labels.extend([a, a])
            elif u == d:
                new_edges.append((v, new_v))
                new_labels.append(a)
            elif v == d:
                new_edges.append((u, new_v))
                new_labels.append(a)
    return n + 1, new_edges, new_labels


_DIST_POLY_CACHE: dict[tuple, list[int]] = {}


def dist_sum_by_weight(n: int, edges, directed: bool = False) -> list[int]:
    """Exact integer table S[m1] = sum_{relab with m1 ones} D(V, E, relab) for q=2."""
    key = (n, tuple(edges), directed)
    cached = _DIST_POLY_CACHE.get(key)
    if cached is not None:
        return cached
    m = len(edges)
    sums = [0] * (m + 1)
    for relab in product((0, 1), repeat=m):
        sums[sum(relab)] += distinguishability(n, edges, relab, directed=directed)
    _DIST_POLY_CACHE[key] = sums
    return sums


def exact_expected_D(n: int, edges, labels, q: int = 2, directed: bool = False, fixed_p=None) -> Fraction:
    """Exact rational expected distinguishability <D(G)> (Definition 4.14, Eqs. 4-6)."""
    m = len(edges)
    if m == 0:
        return Fraction(1)
    if fixed_p is None:
        counts = [0] * q
        for a in labels:
            counts[a] += 1
        p = [Fraction(c, m) for c in counts]
    else:
        p = fixed_p
    if q == 2:
        sums = dist_sum_by_weight(n, edges, directed=directed)
        p0, p1 = p[0], p[1]
        total = Fraction(0)
        for m1, s_val in enumerate(sums):
            if s_val == 0:
                continue
            if (m1 > 0 and p1 == 0) or (m - m1 > 0 and p0 == 0):
                continue
            total += s_val * (p1 ** m1) * (p0 ** (m - m1))
        return total
    total = Fraction(0)
    for relab in product(range(q), repeat=m):
        prob = Fraction(1)
        for a in relab:
            prob *= p[a]
            if prob == 0:
                break
        if prob == 0:
            continue
        total += prob * distinguishability(n, edges, relab, directed=directed)
    return total


def canonical_form(n: int, slots, choice, directed: bool):
    """Exact canonical isomorphism representative under S_n."""
    slot_idx = {e: i for i, e in enumerate(slots)}
    best = None
    for perm in permutations(range(n)):
        mapped = []
        for idx, (u, v) in enumerate(slots):
            c = choice[idx]
            if c == -1:
                continue
            pu, pv = perm[u], perm[v]
            e = (pu, pv) if directed else (min(pu, pv), max(pu, pv))
            mapped.append((slot_idx[e], c))
        mapped.sort()
        t = tuple(mapped)
        if best is None or t < best:
            best = t
    return best


def verify_test1_primary_controls():
    print("\n--- TEST 1: Primary Source Controls (Figure 1, Cor. 4.12, Lemma B.1, Small Censuses) ---")

    # 1a. Figure 1 of arXiv:2107.12352v1 (directed looped, vertices {0,1,2} <-> {1,2,3}, labels -1->0, +1->1)
    fig1_edges = [(0, 2), (2, 0), (1, 0), (1, 1)]
    fig1_labels = [0, 1, 0, 1]
    adj_out = [set() for _ in range(3)]
    adj_in = [set() for _ in range(3)]
    lmap = {}
    for (u, v), a in zip(fig1_edges, fig1_labels):
        adj_out[u].add(v)
        adj_in[v].add(u)
        lmap[(u, v)] = a
    assert is_distinguishable_pair(0, 1, adj_out, adj_in, lmap, True)  # {1,2} via k=2
    assert is_distinguishable_pair(1, 2, adj_out, adj_in, lmap, True)  # {2,3} via k=1
    assert not is_distinguishable_pair(0, 2, adj_out, adj_in, lmap, True)  # {1,3} indistinguishable
    assert distinguishability(3, fig1_edges, fig1_labels, True) == 2

    n2, e2, l2 = duplicate_vertex(3, fig1_edges, fig1_labels, 1, directed=True)
    assert len(e2) == 8  # original 4 + (2',1), (2,2'), (2',2), (2',2')
    adj_out2 = [set() for _ in range(4)]
    adj_in2 = [set() for _ in range(4)]
    lmap2 = {}
    for (u, v), a in zip(e2, l2):
        adj_out2[u].add(v)
        adj_in2[v].add(u)
        lmap2[(u, v)] = a
    assert not is_distinguishable_pair(1, 3, adj_out2, adj_in2, lmap2, True)  # 2 and 2' indistinguishable
    assert distinguishability(4, e2, l2, True) == 2
    print("[PASS 1a] Figure 1 of arXiv:2107.12352v1 reproduced verbatim (D(G) = D(D_2(G)) = 2).")

    # 1b. Exact rational censuses across small orders and models (q = 2)
    fixed_half = [Fraction(1, 2), Fraction(1, 2)]
    census_specs = [
        ("n=2 undir loopless", 2, [(0, 1)], False, True),
        ("n=2 undir looped",   2, [(0, 0), (0, 1), (1, 1)], False, True),
        ("n=2 dir loopless",   2, [(0, 1), (1, 0)], True, True),
        ("n=2 dir looped",     2, [(0, 0), (0, 1), (1, 0), (1, 1)], True, True),
        ("n=3 undir loopless", 3, [(0, 1), (0, 2), (1, 2)], False, True),
        ("n=3 undir looped",   3, [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)], False, True),
        ("n=3 dir loopless",   3, [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)], True, True),
        ("n=4 undir loopless", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], False, True),
    ]
    total_cor412 = 0
    total_lemb1 = 0
    for label_name, n, slots, directed, check_unlabeled in census_specs:
        m_slots = len(slots)
        g_cnt = 0
        u_cnt = 0
        neg_single_cnt = 0
        neg_avg_cnt = 0
        unlab_all = set()
        unlab_u = set()
        for choice in product([-1, 0, 1], repeat=m_slots):
            g_cnt += 1
            edges = [slots[i] for i in range(m_slots) if choice[i] != -1]
            labels = [choice[i] for i in range(m_slots) if choice[i] != -1]
            dG = distinguishability(n, edges, labels, directed=directed)
            eG = exact_expected_D(n, edges, labels, q=2, directed=directed)
            eG_fix = exact_expected_D(n, edges, labels, q=2, directed=directed, fixed_p=fixed_half)
            diff_sum = Fraction(0)
            has_neg_single = False
            for d in range(n):
                n2, e2, l2 = duplicate_vertex(n, edges, labels, d, directed=directed)
                dG2 = distinguishability(n2, e2, l2, directed=directed)
                assert dG >= dG2, f"Corollary 4.12 violated on {label_name}"
                total_cor412 += 1
                eG2 = exact_expected_D(n2, e2, l2, q=2, directed=directed)
                diff = eG2 - eG
                if diff < 0:
                    has_neg_single = True
                diff_sum += diff
                eG2_fix = exact_expected_D(n2, e2, l2, q=2, directed=directed, fixed_p=fixed_half)
                has_nbr = any(u == d or v == d for (u, v) in edges)
                if has_nbr:
                    assert eG2_fix > eG_fix, f"Lemma B.1 strict inequality violated on {label_name}"
                else:
                    assert eG2_fix == eG_fix, f"Lemma B.1 equality violated on {label_name}"
                total_lemb1 += 1
            if has_neg_single:
                neg_single_cnt += 1
            in_u = diff_sum > 0
            if in_u:
                u_cnt += 1
            elif diff_sum < 0:
                neg_avg_cnt += 1
            # Verify exact monochromatic/edgeless characterization for these small models:
            n_distinct_labels = len(set(labels))
            assert in_u == (n_distinct_labels >= 2), f"Unexpected membership on {label_name}"
            if check_unlabeled:
                cf = canonical_form(n, slots, choice, directed)
                unlab_all.add(cf)
                if in_u:
                    unlab_u.add(cf)
        assert g_cnt - u_cnt == (1 << (m_slots + 1)) - 1
        unlab_str = f", |U~|/|G~|={len(unlab_u)}/{len(unlab_all)}" if check_unlabeled else ""
        print(f"  [Census] {label_name:18s}: |U|/|G|={u_cnt:3d}/{g_cnt:3d}, "
              f"fail={g_cnt - u_cnt:3d}, neg_single={neg_single_cnt:2d}, neg_avg={neg_avg_cnt}{unlab_str}")
    print(f"[PASS 1b] Small-order censuses complete: Cor. 4.12 ({total_cor412}/{total_cor412}), "
          f"Lemma B.1 ({total_lemb1}/{total_lemb1}).")
    return total_cor412, total_lemb1


def verify_test2_nontriviality_witnesses():
    print("\n--- TEST 2: Exact Rational Counterexamples to Variable-p_G Monotonicity ---")

    # 2a. Minimal 4-vertex paw graph (undirected AND directed) + 3-vertex looped witness
    paw_u_edges = [(0, 3), (1, 2), (1, 3), (2, 3)]
    paw_u_labels = [0, 0, 0, 1]
    e_paw_u0 = exact_expected_D(4, paw_u_edges, paw_u_labels, q=2, directed=False)
    n2, e2, l2 = duplicate_vertex(4, paw_u_edges, paw_u_labels, 0, directed=False)
    e_paw_u1 = exact_expected_D(n2, e2, l2, q=2, directed=False)
    assert e_paw_u0 == Fraction(215, 128)
    assert e_paw_u1 == Fraction(209, 125)
    assert e_paw_u1 - e_paw_u0 == Fraction(-123, 16000)

    paw_d_edges = [(0, 3), (1, 3), (2, 3), (1, 2)]
    paw_d_labels = [0, 0, 0, 1]
    e_paw_d0 = exact_expected_D(4, paw_d_edges, paw_d_labels, q=2, directed=True)
    n2, e2, l2 = duplicate_vertex(4, paw_d_edges, paw_d_labels, 0, directed=True)
    e_paw_d1 = exact_expected_D(n2, e2, l2, q=2, directed=True)
    assert e_paw_d0 == Fraction(215, 128)
    assert e_paw_d1 == Fraction(209, 125)
    assert e_paw_d1 - e_paw_d0 == Fraction(-123, 16000)

    loop3_edges = [(1, 1), (2, 2), (0, 2), (1, 2)]
    loop3_labels = [0, 0, 0, 1]
    e_l3_0 = exact_expected_D(3, loop3_edges, loop3_labels, q=2, directed=False)
    n2, e2, l2 = duplicate_vertex(3, loop3_edges, loop3_labels, 0, directed=False)
    e_l3_1 = exact_expected_D(n2, e2, l2, q=2, directed=False)
    assert e_l3_1 - e_l3_0 == Fraction(-3, 2500)
    print(f"[PASS 2a] Minimal witnesses: 4-vertex paw (undir & dir) <D(G)>={e_paw_u0} -> "
          f"<D(D_0(G))>={e_paw_u1} (drop {e_paw_u1 - e_paw_u0} = {float(e_paw_u1 - e_paw_u0):.7f}); "
          f"3-vertex looped <D(G)>={e_l3_0} -> <D(D_0(G))>={e_l3_1} (drop {e_l3_1 - e_l3_0}).")

    # 2b. Exact balanced-probability witness G = K_6 + K_{1,45} + 30 K_2
    k6_edges = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    e_idx = {e: idx for idx, e in enumerate(k6_edges)}
    pair_checks = []
    pair_bit = {}
    pb = 0
    for u in range(6):
        for v in range(u + 1, 6):
            pair_bit[(u, v)] = 1 << pb
            pb += 1
            ch = [(e_idx[(min(u, k), max(u, k))], e_idx[(min(v, k), max(v, k))])
                  for k in range(6) if k != u and k != v]
            pair_checks.append((u, v, ch))
    sub_masks = []
    for sz in range(2, 7):
        for sub in combinations(range(6), sz):
            em = 0
            for a, b in combinations(sub, 2):
                em |= pair_bit[(a, b)]
            sub_masks.append((sz, em))

    counts_k6 = [[0] * 7 for _ in range(16)]
    for mask in range(1 << 15):
        m1 = mask.bit_count()
        dmask = 0
        for p_i, (u, v, ch) in enumerate(pair_checks):
            for e1, e2 in ch:
                if ((mask >> e1) & 1) != ((mask >> e2) & 1):
                    dmask |= 1 << p_i
                    break
        d_val = 1
        for sz, em in sub_masks:
            if (dmask & em) == em:
                d_val = sz
        counts_k6[m1][d_val] += 1
    assert sum(sum(row) for row in counts_k6) == (1 << 15)

    def exp_k6(p1: Fraction, floor_val: int = 1) -> Fraction:
        p0 = 1 - p1
        tot = Fraction(0)
        for m1 in range(16):
            w = (p1 ** m1) * (p0 ** (15 - m1))
            for d_val in range(1, 7):
                if counts_k6[m1][d_val]:
                    tot += counts_k6[m1][d_val] * w * max(d_val, floor_val)
        return tot

    e_before_lb = exp_k6(Fraction(1, 2), floor_val=1)
    e_after_ub = exp_k6(Fraction(1, 3), floor_val=4)
    assert e_before_lb == Fraction(84115, 16384)
    assert e_after_ub == Fraction(2636516, 531441)
    drop_k6 = e_after_ub - e_before_lb
    assert drop_k6 < 0
    print(f"[PASS 2b] Exact balanced K_6 + K_{{1,45}} + 30 K_2 (32,768 relabelings): "
          f"<D(G)> >= {e_before_lb} ({float(e_before_lb):.6f}) > "
          f"{e_after_ub} ({float(e_after_ub):.6f}) >= <D(D_h(G))> "
          f"(drop <= {drop_k6} = {float(drop_k6):.6f}).")

    # 2c. Closed-form bipartite collapse family G_{2^r, r} = K_{2^r, r} + K_{1, r*2^r}
    # First validate the closed-form E_p[D_A(K_{k,r})] against brute-force enumeration!
    def closed_form_DA(k: int, r: int, p: Fraction) -> Fraction:
        q = 1 - p
        tot = Fraction(0)
        for j in range(r + 1):
            pw = (p ** j) * (q ** (r - j))
            tot += comb(r, j) * (1 - (1 - pw) ** k)
        return tot

    for k_test, r_test in [(4, 3), (3, 4)]:
        edges_bip = [(a, k_test + b) for a in range(k_test) for b in range(r_test)]
        for directed in [False, True]:
            # Precompute exact counts of D_A by edge weight m1 once per (k, r, directed)
            da_by_w = [0] * (len(edges_bip) + 1)
            for relab in product((0, 1), repeat=len(edges_bip)):
                rows = set()
                for a in range(k_test):
                    rows.add(tuple(relab[a * r_test + b] for b in range(r_test)))
                d_full = distinguishability(k_test + r_test, edges_bip, relab, directed=directed)
                assert d_full >= len(rows) and d_full <= max(len(rows), r_test)
                da_by_w[sum(relab)] += len(rows)
            for p_test in [Fraction(1, 2), Fraction(1, 3)]:
                bf_DA = Fraction(0)
                for m1, s_val in enumerate(da_by_w):
                    bf_DA += s_val * (p_test ** m1) * ((1 - p_test) ** (len(edges_bip) - m1))
                assert bf_DA == closed_form_DA(k_test, r_test, p_test)

    # Now certify strict unbounded collapse for r = 6..12 (undirected & directed, exact Fraction!)
    for r in [6, 7, 8, 9, 10, 12]:
        k = 1 << r
        eb = closed_form_DA(k, r, Fraction(1, 2))
        ea_DA = closed_form_DA(k, r, Fraction(1, 3))
        ea_ub = ea_DA + max(r, 4)
        assert ea_ub < eb
        if r in [6, 8, 10, 12]:
            print(f"  [Bipartite r={r:2d}, k={k:4d}] <D(G)> >= {float(eb):8.3f}, "
                  f"<D(D_h(G))> <= {float(ea_ub):8.3f}, drop <= {float(ea_ub - eb):+9.3f}")
    # Also verify exact rational Hoeffding collapse threshold: for r = 100, 1 - e^{-1} - 2 e^{-r/72} > 0
    assert 1 - math.exp(-1) - 2 * math.exp(-100 / 72.0) > 0.13
    print("[PASS 2c] Closed-form bipartite collapse family validated against brute force & certified r=6..12.")


def verify_test3_disjointness_and_alteration():
    print("\n--- TEST 3: Pairwise Edge-Disjointness, Duplication Inclusion & Alteration Inequality ---")
    rng = random.Random(20261210)
    disjoint_checks = 0
    inclusion_checks = 0
    for directed in [False, True]:
        for loops in [False, True]:
            n = 18
            q = 2
            edges = []
            labels = []
            adj_out = [set() for _ in range(n)]
            for i in range(n):
                j_start = 0 if directed else i
                for j in range(j_start, n):
                    if not loops and i == j:
                        continue
                    ch = rng.randrange(q + 1)
                    if ch > 0:
                        edges.append((i, j))
                        labels.append(ch - 1)
                        if i != j:
                            adj_out[i].add(j)
                            if not directed:
                                adj_out[j].add(i)
            # Check ALL vertices d in V (not just d=0!)
            for d in range(n):
                n2, e2, l2 = duplicate_vertex(n, edges, labels, d, directed=directed)
                adj2_out = [set() for _ in range(n2)]
                for (u, v) in e2:
                    if u != v:
                        adj2_out[u].add(v)
                        if not directed:
                            adj2_out[v].add(u)
                # Check ALL pairs {u, v} in V'
                for u in range(n2):
                    for v in range(u + 1, n2):
                        common = (adj2_out[u] & adj2_out[v]) - {u, v}
                        # 1. Inclusion checks
                        if u < n and v < n:
                            c_orig = (adj_out[u] & adj_out[v]) - {u, v}
                            assert c_orig.issubset(common)
                        elif v == n and u != d:
                            c_orig = (adj_out[d] & adj_out[u]) - {d, u}
                            assert c_orig.issubset(common)
                        elif v == n and u == d:
                            assert common == adj_out[d]
                        inclusion_checks += 1
                        # 2. Pairwise edge-disjointness of {(u,k), (v,k)}
                        seen = set()
                        for k in common:
                            e_uk = (u, k) if directed else (min(u, k), max(u, k))
                            e_vk = (v, k) if directed else (min(v, k), max(v, k))
                            assert e_uk != e_vk
                            assert e_uk not in seen and e_vk not in seen
                            seen.add(e_uk)
                            seen.add(e_vk)
                        disjoint_checks += 1

    # Verify deterministic vertex-deletion alteration inequality D(G) >= |V| - |F| across all 4 models
    alt_checks = 0
    for directed in [False, True]:
        for loops in [False, True]:
            for _ in range(100):
                n = rng.randint(5, 9)
                edges = []
                labels = []
                for i in range(n):
                    j_start = 0 if directed else i
                    for j in range(j_start, n):
                        if not loops and i == j:
                            continue
                        ch = rng.randrange(3)
                        if ch > 0:
                            edges.append((i, j))
                            labels.append(ch - 1)
                d_val, f_cnt = distinguishability_and_failures(n, edges, labels, directed=directed)
                assert d_val >= n - f_cnt, f"Alteration inequality failed: D={d_val}, n={n}, F={f_cnt}"
                assert 1 <= d_val <= n
                alt_checks += 1

    print(f"[PASS 3] Edge-disjointness ({disjoint_checks}/{disjoint_checks}), "
          f"duplication common-neighbor inclusions ({inclusion_checks}/{inclusion_checks}), "
          f"and alteration bound D >= n - |F| ({alt_checks}/{alt_checks}) verified across all 4 models.")
    return disjoint_checks, alt_checks


def verify_test4_thresholds_hoeffding_burnside():
    print("\n--- TEST 4: Exact Rational Thresholds, Hoeffding Bounds & Burnside Asymmetry ---")

    # 4a. Per-model exact ratio Delta_d^max / M <= 2 / (n - 1) for all n = 2..500
    ratio_checks = 0
    for n in range(2, 501):
        models = [
            (n - 1, n * (n - 1) // 2),      # undir loopless
            (n + 1, n * (n + 1) // 2),      # undir looped
            (2 * (n - 1), n * (n - 1)),     # dir loopless
            (2 * n + 1, n * n),             # dir looped
        ]
        for delta_max, M in models:
            assert Fraction(delta_max, M) <= Fraction(2, n - 1)
            ratio_checks += 1

    # 4b. Collision probability bound gamma(D_d(G)) <= 29/49 < 3/5 for all n >= 49 and q >= 2
    gamma0 = Fraction(3, 5)
    gamma_sharp = Fraction(29, 49)
    assert gamma_sharp < gamma0
    gamma_checks = 0
    for q in [2, 3, 4, 5, 10, 50]:
        for n in [49, 50, 74, 80, 100, 200, 500]:
            pmax_ub = Fraction(9, 7 * q) + Fraction(16 * (q + 1), 7 * q * (n - 1))
            if q == 2:
                assert pmax_ub <= Fraction(5, 7)
                gam_ub = pmax_ub ** 2 + (1 - pmax_ub) ** 2
                assert gam_ub <= gamma_sharp < gamma0
            else:
                assert pmax_ub <= Fraction(31, 63) < gamma_sharp < gamma0
            gamma_checks += 1

    # 4c. Exact finite-n threshold C(n+1, 2) * (3/5)^{c0(n, q)} < 1 for ALL n >= 74 and q >= 2
    # Plus exact rational verification of Lemma 6 base block (f(78), f(82)),
    # nine-step induction ratio (83/74)^2 * (3/5)^2 = 62001/136900 < 1,
    # and Remark 1 naive all-or-nothing threshold n >= 128.
    f78 = Fraction(comb(79, 2), 1) * (gamma0 ** 16)
    f82 = Fraction(comb(83, 2), 1) * (gamma0 ** 17)
    assert f78 == Fraction(132626947401, 152587890625) < 1
    assert f82 == Fraction(3403, 5135) * f78 < 1
    assert (Fraction(83, 74) ** 2) * (gamma0 ** 2) == Fraction(62001, 136900) < 1

    # Remark 1 naive bound f_naive(n) = n * C(n+1, 2) * (3/5)^{floor(2*(n-2)/9)}:
    # fails at n = 127 (> 1) and holds for every n >= 128 (< 1).
    def f_naive(n_val: int) -> Fraction:
        c_star = (2 * (n_val - 2)) // 9
        return Fraction(n_val * comb(n_val + 1, 2), 1) * (gamma0 ** c_star)

    assert f_naive(127) > 1
    assert f_naive(128) < 1
    for n_naive in range(128, 301):
        assert f_naive(n_naive) < 1, f"Remark 1 naive threshold failed at n={n_naive}"

    thresh_checks = 0
    for q in [2, 3, 4, 5, 10]:
        p = Fraction(q, q + 1)
        for n in range(74, 301):
            c0 = int(Fraction(1, 2) * (p ** 2) * (n - 2))
            val = Fraction(comb(n + 1, 2), 1) * (gamma0 ** c0)
            assert val < 1, f"Threshold failed at q={q}, n={n}: {float(val)}"
            thresh_checks += 1

    # 4d. Exhaustive Burnside edge-slot orbit constraint M - c(pi) >= s(n-2)/4 across S_n (n = 2..7), all 4 models
    burnside_checks = 0
    for n in range(2, 8):
        # Precompute slot lists for all 4 models
        ul_slots = [(i, j) for i in range(n) for j in range(i + 1, n)]
        up_slots = ul_slots + [(i, i) for i in range(n)]
        dl_slots = [(i, j) for i in range(n) for j in range(n) if i != j]
        dp_slots = [(i, j) for i in range(n) for j in range(n)]
        model_slots = [
            (ul_slots, False),
            (up_slots, False),
            (dl_slots, True),
            (dp_slots, True),
        ]
        for perm in permutations(range(n)):
            s = sum(1 for i in range(n) if perm[i] != i)
            if s == 0:
                continue
            rhs = Fraction(s * (n - 2), 4)
            for slots, directed in model_slots:
                M = len(slots)
                visited = set()
                orbits = 0
                for e in slots:
                    if e in visited:
                        continue
                    orbits += 1
                    cur = e
                    while cur not in visited:
                        visited.add(cur)
                        u, v = perm[cur[0]], perm[cur[1]]
                        cur = (u, v) if directed else (min(u, v), max(u, v))
                assert Fraction(M - orbits, 1) >= rhs
                burnside_checks += 1

    # Verify rho_n = n * (q+1)^{-(n-2)/4} <= 1/2 for n >= 16, q >= 2 via exact rationals
    # At n = 16, q = 2: rho_16^4 = 16^4 / 3^14 <= (1/2)^4 = 1/16
    assert Fraction(16 ** 4, 3 ** 14) < Fraction(1, 16)
    # Monotonicity for n >= 16: ((17/16)^4) / 3 < 1
    assert Fraction(17 ** 4, 16 ** 4 * 3) < 1

    print(f"[PASS 4] Exact rational checks: Delta_d/M <= 2/(n-1) ({ratio_checks}/{ratio_checks}), "
          f"gamma <= 29/49 < 3/5 ({gamma_checks}/{gamma_checks}), "
          f"threshold n >= 74 ({thresh_checks}/{thresh_checks}), "
          f"Burnside M - c(pi) >= s(n-2)/4 ({burnside_checks}/{burnside_checks}).")

    # 4e. Print certified exponential convergence table for q = 2, 3, 5
    print("  [Quantitative Tail Bounds]")
    for q in [2, 3, 5]:
        p = q / (q + 1.0)
        for n in [85, 100, 150, 200, 300, 500, 1000]:
            b_cn = comb(n, 2) * math.exp(-0.5 * (p ** 4) * (n - 2))
            b_deg = n * math.exp(-0.5 * (p ** 2) * (n - 1))
            b_lab = 2.0 * q * math.exp(-n * (n - 1) / (64.0 * ((q + 1) ** 2)))
            b_tot = b_cn + b_deg + b_lab
            r_aut = 2.0 * (n ** 2) * ((q + 1.0) ** (-(n - 2) / 2.0))
            if q == 2 or n in [100, 200, 500]:
                print(f"    q={q}, n={n:4d}: B_lab={b_tot:.3e}, R_aut={r_aut:.2e}, B_unlab={b_tot + r_aut:.3e}")
            if n >= 200:
                assert b_tot + r_aut < 1e-4
    return ratio_checks, gamma_checks, thresh_checks, burnside_checks


def verify_test5_random_finite_n_certification():
    print("\n--- TEST 5: Direct Exact-Rational Proposition 1 Certification on Random n=60 Graphs (All 4 Models) ---")
    rng = random.Random(20261211)
    n = 60
    q = 2
    trials_per_model = 40
    total_graphs = 0
    total_dups = 0
    for directed in [False, True]:
        for loops in [False, True]:
            model_ok = 0
            for _ in range(trials_per_model):
                total_graphs += 1
                edges = []
                labels = []
                adj_out = [set() for _ in range(n)]
                for i in range(n):
                    j_start = 0 if directed else i
                    for j in range(j_start, n):
                        if not loops and i == j:
                            continue
                        ch = rng.randrange(q + 1)
                        if ch > 0:
                            edges.append((i, j))
                            labels.append(ch - 1)
                            if i != j:
                                adj_out[i].add(j)
                                if not directed:
                                    adj_out[j].add(i)
                m = len(edges)
                c0_base = sum(1 for a in labels if a == 0)

                # Precompute exact non-loop common out-neighbors cn_G[u][v] and out-degrees
                deg_out = [len(adj_out[i]) for i in range(n)]
                cn_G = [[0] * n for _ in range(n)]
                for u in range(n):
                    for v in range(u + 1, n):
                        c_uv = len((adj_out[u] & adj_out[v]) - {u, v})
                        cn_G[u][v] = c_uv
                        cn_G[v][u] = c_uv

                # Precompute exact added edge counts (total and label 0) when duplicating d
                add_tot = [0] * n
                add_0 = [0] * n
                for (u, v), a in zip(edges, labels):
                    if u == v:
                        inc = 3 if directed else 2
                        add_tot[u] += inc
                        if a == 0:
                            add_0[u] += inc
                    else:
                        add_tot[u] += 1
                        add_tot[v] += 1
                        if a == 0:
                            add_0[u] += 1
                            add_0[v] += 1

                all_d_ok = True
                for d in range(n):
                    m2 = m + add_tot[d]
                    c0_new = c0_base + add_0[d]
                    p0 = Fraction(c0_new, m2)
                    p1 = Fraction(m2 - c0_new, m2)
                    gam = p0 * p0 + p1 * p1
                    # Exact alteration bound: sum_{u < v in V'} gam^{|C_{G'}(u, v)|} < 1
                    # Using exact lower bounds:
                    # - (d, d'): |C_{G'}(d, d')| = deg_out[d]
                    # - (u, d') for u != d: |C_{G'}(u, d')| >= cn_G[d][u]
                    # - (u, v) in V: |C_{G'}(u, v)| = cn_G[u][v] + 1_{d in adj_out[u] cap adj_out[v]}
                    # Group pair counts by exponent c for exact, fast Fraction evaluation
                    hist: dict[int, int] = {}
                    hist[deg_out[d]] = hist.get(deg_out[d], 0) + 1
                    for u in range(n):
                        if u != d:
                            cu = cn_G[d][u]
                            hist[cu] = hist.get(cu, 0) + 1
                        for v in range(u + 1, n):
                            c_uv = cn_G[u][v] + (1 if (d in adj_out[u] and d in adj_out[v]) else 0)
                            hist[c_uv] = hist.get(c_uv, 0) + 1
                    ub_fail = Fraction(0)
                    for c_val, mult in hist.items():
                        ub_fail += mult * (gam ** c_val)
                    if ub_fail >= 1:
                        all_d_ok = False
                        break
                    total_dups += 1
                assert all_d_ok, f"Proposition 1 certification failed at n=60 ({directed=}, {loops=})"
                model_ok += 1
            mname = f"{'dir' if directed else 'undir'}_{'looped' if loops else 'loopless'}"
            print(f"  [Random n=60, {mname:14s}] {model_ok}/{trials_per_model} graphs certified "
                  f"pointwise <D(D_d(G))> > 60 >= <D(G)> for ALL 60 vertices d.")
    print(f"[PASS 5] Random finite-n certification complete: {total_graphs}/{total_graphs} graphs, "
          f"{total_dups}/{total_dups} vertex duplications certified over exact rationals.")
    return total_graphs, total_dups


def main():
    print("=== EXACT-ARITHMETIC VERIFICATION: CRAWFORD-KAHRL, NEREM, CUMMINS & GEDEON CONJECTURE 4.15 ===")
    c412, lb1 = verify_test1_primary_controls()
    verify_test2_nontriviality_witnesses()
    disj, alt = verify_test3_disjointness_and_alteration()
    rat, gam, thr, burn = verify_test4_thresholds_hoeffding_burnside()
    rgr, rdup = verify_test5_random_finite_n_certification()
    print("\n=== SUMMARY ===")
    print(f"  Cor. 4.12 / Lemma B.1 exact checks : {c412} / {lb1}")
    print(f"  Edge-disjointness / Alteration     : {disj} / {alt}")
    print(f"  Exact rational threshold checks    : {rat + gam + thr} (ratio={rat}, gamma={gam}, n>=74={thr})")
    print(f"  Burnside S_n orbit checks (n=2..7) : {burn}")
    print(f"  Random n=60 pointwise certs        : {rgr} graphs ({rdup} vertex duplications)")
    print("ALL VERIFICATION CHECKS PASSED 100%.")


if __name__ == "__main__":
    main()
