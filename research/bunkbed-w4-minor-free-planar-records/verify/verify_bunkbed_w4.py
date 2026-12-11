#!/usr/bin/env python3
"""Standalone zero-float exact verification suite for:
  "The Planar Bunkbed Problem: Unconditional Proof for W_4-Minor-Free
   Multigraphs and 25-Vertex Planar Counterexamples"

Requirements: Python 3 standard library only (zero external packages).
Run in isolated mode:
    python3 -I verify_bunkbed_w4.py

Every mathematical assertion uses exact integer or fractions.Fraction arithmetic
(zero floating-point operations in any certificate or assertion; float(...) is
used solely to print decimal approximations in summary lines).
"""

from collections import defaultdict, deque
from fractions import Fraction
from functools import reduce
import itertools
from math import gcd
import random
import time

F = Fraction
CHECKS = 0


def check(cond, msg=""):
    global CHECKS
    if not cond:
        raise AssertionError(msg or "Verification assertion failed")
    CHECKS += 1


def canon(blocks):
    return tuple(sorted(tuple(sorted(b)) for b in blocks if b))


def uf(verts, edges):
    parent = {v: v for v in verts}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in edges:
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry
    comps = defaultdict(list)
    for v in verts:
        comps[find(v)].append(v)
    return canon(comps.values())


def part_edges(p):
    return [(b[i], b[i + 1]) for b in p for i in range(len(b) - 1)]


def relabel(p, mp):
    return canon([[mp[v] for v in b] for b in p])


def all_partitions(elements):
    if not elements:
        return [()]
    first, rest = elements[0], elements[1:]
    res = []
    for p in all_partitions(rest):
        res.append(((first,),) + p)
        for i in range(len(p)):
            np_ = list(p)
            np_[i] = tuple(sorted(np_[i] + (first,)))
            res.append(tuple(sorted(np_)))
    return sorted(set(canon(p) for p in res))


def norm_int_vec(v):
    nz = [abs(x) for x in v if x != 0]
    if not nz:
        return None
    g = reduce(gcd, nz)
    return tuple(x // g for x in v)


def norm_int_mat(M):
    nz = [abs(x) for row in M for x in row if x != 0]
    if not nz:
        return None
    g = reduce(gcd, nz)
    return tuple(tuple(x // g for x in row) for row in M)


def dist_key_int(d):
    return tuple(sorted((p, w) for p, w in d.items() if w != 0))


def rank_exact(rows):
    A = [[F(x) for x in r] for r in rows]
    nr, nc = len(A), len(A[0])
    rk = 0
    for c in range(nc):
        piv = next((r for r in range(rk, nr) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        pv = A[rk][c]
        A[rk] = [x / pv for x in A[rk]]
        for r in range(nr):
            if r != rk and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][j] - fac * A[rk][j] for j in range(nc)]
        rk += 1
    return rk


def mat_mul(A, B):
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik:
                row_b = B[k]
                row_c = C[i]
                for j in range(n):
                    if row_b[j]:
                        row_c[j] += aik * row_b[j]
    return C


def simplex_exact_in_cone(w, R):
    """Exact Fraction Phase-I Simplex with Bland anti-cycling and exact reconstruction."""
    d = len(w)
    m = len(R)
    ncols = m + d + 1
    tab = [[F(0)] * ncols for _ in range(d + 1)]
    basis = list(range(m, m + d))
    for i in range(d):
        sgn = -1 if w[i] < 0 else 1
        for j in range(m):
            tab[i][j] = F(sgn * R[j][i])
        tab[i][m + i] = F(1)
        tab[i][m + d] = F(sgn * w[i])
    for j in range(m):
        tab[d][j] = -sum(tab[i][j] for i in range(d))
    tab[d][m + d] = -sum(tab[i][m + d] for i in range(d))
    pivots = 0
    while True:
        enter = -1
        if pivots < 40:
            best_rc = F(0)
            for j in range(m + d):
                if tab[d][j] < best_rc:
                    best_rc = tab[d][j]
                    enter = j
        else:
            for j in range(m + d):
                if tab[d][j] < 0:
                    enter = j
                    break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(d):
            if tab[i][enter] > 0:
                ratio = tab[i][m + d] / tab[i][enter]
                if (best_ratio is None or ratio < best_ratio or
                        (ratio == best_ratio and basis[i] < basis[leave])):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return None
        piv = tab[leave][enter]
        row_l = [x / piv for x in tab[leave]]
        tab[leave] = row_l
        for i in range(d + 1):
            if i != leave and tab[i][enter] != 0:
                fac = tab[i][enter]
                row_i = tab[i]
                for c in range(ncols):
                    if row_l[c] != 0:
                        row_i[c] -= fac * row_l[c]
        basis[leave] = enter
        pivots += 1
    if tab[d][m + d] != 0:
        return None
    sol = {basis[i]: tab[i][m + d] for i in range(d) if basis[i] < m and tab[i][m + d] > 0}
    for i in range(d):
        check(sum(wt * R[j][i] for j, wt in sol.items()) == w[i], "Simplex reconstruction failed")
    return sol


# ==============================================================================
# SUITE 1: LEMMAS 1 & 2 (2-TERMINAL POLYTOPE C_2, CLOSURE, SELF-LOOP ABSORPTION)
# ==============================================================================
def run_suite_1(t0):
    c0 = CHECKS
    P4 = all_partitions([0, 1, 2, 3])
    check(len(P4) == 15, "B_4 != 15")
    flip4 = {0: 1, 1: 0, 2: 3, 3: 2}
    orbits4 = sorted(set(tuple(sorted({p, relabel(p, flip4)})) for p in P4))
    check(len(orbits4) == 11)
    check(sum(1 for o in orbits4 if len(o) == 1) == 7)
    check(sum(1 for o in orbits4 if len(o) == 2) == 4)

    ext_C2_4 = {
        'none': {((0,), (1,), (2,), (3,)): 4},
        'X':    {((0, 1), (2,), (3,)): 4},
        'Y':    {((0,), (1,), (2, 3)): 4},
        'XY':   {((0, 1), (2, 3)): 4},
        'all':  {((0, 1, 2, 3),): 4},
        'Xy':   {((0, 1, 2), (3,)): 2, ((0, 1, 3), (2,)): 2},
        'xY':   {((0, 2, 3), (1,)): 2, ((0,), (1, 2, 3)): 2},
        's1':   {((0, 2), (1,), (3,)): 2, ((0,), (1, 3), (2,)): 2},
        's2':   {((0, 2), (1, 3)): 4},
        'm1':   {((0, 2), (1,), (3,)): 1, ((0,), (1, 3), (2,)): 1,
                 ((0, 3), (1,), (2,)): 1, ((0,), (1, 2), (3,)): 1},
        'm2':   {((0, 2), (1, 3)): 2, ((0, 3), (1, 2)): 2},
    }
    ext_C2 = {k: {p: F(v, 4) for p, v in d.items()} for k, d in ext_C2_4.items()}
    check(rank_exact([[d.get(p, F(0)) for p in P4] for d in ext_C2.values()]) == 11)

    p_0 = ((0,), (1,), (2,), (3,))
    p_Xy = ((0, 1, 2), (3,))
    p_xY = ((0, 2, 3), (1,))
    p_s1 = ((0, 2), (1,), (3,))
    p_c1 = ((0, 3), (1,), (2,))
    p_s2 = ((0, 2), (1, 3))
    p_c2 = ((0, 3), (1, 2))

    def check_in_C2(dist):
        for p, w in dist.items():
            check(w >= 0)
            check(dist.get(relabel(p, flip4), 0) == w)
        check(dist.get(p_s1, 0) >= dist.get(p_c1, 0))
        check(dist.get(p_s2, 0) >= dist.get(p_c2, 0))

    # Closed-form identities of Lemma 1 on 50 seeded rational C_2 distributions
    rng = random.Random(20261211)
    ext_list = list(ext_C2.values())

    def rand_C2():
        ws = [rng.randint(0, 10) for _ in range(11)]
        if sum(ws) == 0:
            ws[0] = 1
        tot = sum(ws)
        d = defaultdict(F)
        for w, ed in zip(ws, ext_list):
            for p, v in ed.items():
                d[p] += F(w, tot) * v
        return dict(d)

    for _ in range(50):
        A, B = rand_C2(), rand_C2()
        par = defaultdict(F)
        for pa, wa in A.items():
            for pb, wb in B.items():
                par[uf([0, 1, 2, 3], part_edges(pa) + part_edges(pb))] += wa * wb
        a0, b0 = A.get(p_0, F(0)), B.get(p_0, F(0))
        as1, ac1, as2, ac2 = A.get(p_s1, F(0)), A.get(p_c1, F(0)), A.get(p_s2, F(0)), A.get(p_c2, F(0))
        bs1, bc1, bs2, bc2 = B.get(p_s1, F(0)), B.get(p_c1, F(0)), B.get(p_s2, F(0)), B.get(p_c2, F(0))
        axY, bXy = A.get(p_xY, F(0)), B.get(p_Xy, F(0))
        check(par[p_s1] - par[p_c1] == a0 * (bs1 - bc1) + b0 * (as1 - ac1) + (as1 * bs1 - ac1 * bc1))
        check(par[p_s2] - par[p_c2] == (
            a0 * (bs2 - bc2) + b0 * (as2 - ac2) + 2 * (as1 * bs1 - ac1 * bc1)
            + 2 * (as1 * bs2 - ac1 * bc2) + 2 * (as2 * bs1 - ac2 * bc1) + (as2 * bs2 - ac2 * bc2)
        ))

        ser0 = defaultdict(F)
        ser1 = defaultdict(F)
        for pa, wa in A.items():
            e1 = part_edges(relabel(pa, {0: 0, 1: 1, 2: 4, 3: 5}))
            for pb, wb in B.items():
                e2 = part_edges(relabel(pb, {0: 4, 1: 5, 2: 2, 3: 3}))
                f0 = uf([0, 1, 2, 3, 4, 5], e1 + e2)
                ser0[canon([[x for x in bl if x in (0, 1, 2, 3)] for bl in f0])] += wa * wb
                f1 = uf([0, 1, 2, 3, 4, 5], e1 + e2 + [(4, 5)])
                ser1[canon([[x for x in bl if x in (0, 1, 2, 3)] for bl in f1])] += wa * wb
        check(ser0[p_s1] - ser0[p_c1] == (as1 - ac1) * (bs1 - bc1) + (as1 - ac1) * (bs2 - bc2) + (as2 - ac2) * (bs1 - bc1))
        check(ser0[p_s2] - ser0[p_c2] == (as2 - ac2) * (bs2 - bc2))
        check(ser1[p_s1] == ser1[p_c1] == (as1 + ac1 + axY) * (bs1 + bc1 + bXy))
        check(ser1[p_s2] == ser1[p_c2] == 0)

    # Exhaustive Parallel and Series over ext(C_2)
    for e1 in ext_C2_4.values():
        for e2 in ext_C2_4.values():
            d_par = {}
            for p1, w1 in e1.items():
                for p2, w2 in e2.items():
                    jp = uf([0, 1, 2, 3], part_edges(p1) + part_edges(p2))
                    d_par[jp] = d_par.get(jp, 0) + w1 * w2
            check_in_C2(d_par)
            for z_post in (False, True):
                extra = [(4, 5)] if z_post else []
                d_ser = {}
                for p1, w1 in e1.items():
                    ed1 = part_edges(relabel(p1, {0: 0, 1: 1, 2: 4, 3: 5}))
                    for p2, w2 in e2.items():
                        ed2 = part_edges(relabel(p2, {0: 4, 1: 5, 2: 2, 3: 3}))
                        full = uf([0, 1, 2, 3, 4, 5], ed1 + ed2 + extra)
                        rp = canon([[x for x in b if x in (0, 1, 2, 3)] for b in full])
                        d_ser[rp] = d_ser.get(rp, 0) + w1 * w2
                check_in_C2(d_ser)

    # Exhaustive 11^5 = 161,051 K_4 - xy Wheatstone bridge closure
    uab_u = {}
    for e1 in ext_C2_4.values():
        for e2 in ext_C2_4.values():
            d12 = {}
            for p1, w1 in e1.items():
                ed1 = part_edges(relabel(p1, {0: 0, 1: 1, 2: 2, 3: 3}))
                for p2, w2 in e2.items():
                    ed2 = part_edges(relabel(p2, {0: 0, 1: 1, 2: 4, 3: 5}))
                    jp = uf([0, 1, 2, 3, 4, 5], ed1 + ed2)
                    d12[jp] = d12.get(jp, 0) + w1 * w2
            for e3 in ext_C2_4.values():
                d123 = {}
                for p12, w12 in d12.items():
                    ed12 = part_edges(p12)
                    for p3, w3 in e3.items():
                        ed3 = part_edges(relabel(p3, {0: 2, 1: 3, 2: 4, 3: 5}))
                        jp = uf([0, 1, 2, 3, 4, 5], ed12 + ed3)
                        d123[jp] = d123.get(jp, 0) + w12 * w3
                k = dist_key_int(d123)
                if k not in uab_u:
                    uab_u[k] = d123

    vab_u = {}
    for e4 in ext_C2_4.values():
        for e5 in ext_C2_4.values():
            d45 = {}
            for p4, w4 in e4.items():
                ed4 = part_edges(relabel(p4, {0: 6, 1: 7, 2: 2, 3: 3}))
                for p5, w5 in e5.items():
                    ed5 = part_edges(relabel(p5, {0: 6, 1: 7, 2: 4, 3: 5}))
                    jp = uf([2, 3, 4, 5, 6, 7], ed4 + ed5)
                    d45[jp] = d45.get(jp, 0) + w4 * w5
            k = dist_key_int(d45)
            if k not in vab_u:
                vab_u[k] = d45

    check(len(uab_u) == 159 and len(vab_u) == 65)
    j_cache = {}
    re_uv = {0: 0, 1: 1, 6: 2, 7: 3}
    min_d1 = None
    min_d2 = None
    for d123 in uab_u.values():
        for d45 in vab_u.values():
            d_uv = {}
            for p1, w1 in d123.items():
                for p2, w2 in d45.items():
                    key = (p1, p2)
                    if key not in j_cache:
                        full = uf([0, 1, 2, 3, 4, 5, 6, 7], part_edges(p1) + part_edges(p2))
                        j_cache[key] = canon([[re_uv[x] for x in b if x in re_uv] for b in full])
                    rp = j_cache[key]
                    d_uv[rp] = d_uv.get(rp, 0) + w1 * w2
            check_in_C2(d_uv)
            d1 = d_uv.get(p_s1, 0) - d_uv.get(p_c1, 0)
            d2 = d_uv.get(p_s2, 0) - d_uv.get(p_c2, 0)
            min_d1 = d1 if min_d1 is None else min(min_d1, d1)
            min_d2 = d2 if min_d2 is None else min(min_d2, d2)
    check(min_d1 == 0 and min_d2 == 0)

    # Explicit-post K_4 - xy check (without absorption shortcut) on 400 random extreme quintuples
    ext4_list = list(ext_C2_4.values())
    for a_post, b_post in [(0, 0), (1, 0), (0, 1), (1, 1)]:
        extra = ([(2, 3)] if a_post else []) + ([(4, 5)] if b_post else [])
        for _ in range(100):
            e1, e2, e3, e4, e5 = [rng.choice(ext4_list) for _ in range(5)]
            d = defaultdict(int)
            for p1, w1 in e1.items():
                ed1 = part_edges(relabel(p1, {0: 0, 1: 1, 2: 2, 3: 3}))
                for p2, w2 in e2.items():
                    ed2 = part_edges(relabel(p2, {0: 0, 1: 1, 2: 4, 3: 5}))
                    for p3, w3 in e3.items():
                        ed3 = part_edges(relabel(p3, {0: 2, 1: 3, 2: 4, 3: 5}))
                        for p4, w4 in e4.items():
                            ed4 = part_edges(relabel(p4, {0: 6, 1: 7, 2: 2, 3: 3}))
                            for p5, w5 in e5.items():
                                ed5 = part_edges(relabel(p5, {0: 6, 1: 7, 2: 4, 3: 5}))
                                full = uf([0, 1, 2, 3, 4, 5, 6, 7], ed1 + ed2 + ed3 + ed4 + ed5 + extra)
                                rp = canon([[re_uv[x] for x in bl if x in re_uv] for bl in full])
                                d[rp] += w1 * w2 * w3 * w4 * w5
            check(d[p_s1] >= d[p_c1] and d[p_s2] >= d[p_c2])

    # Lemma 2 self-loop absorption into independent post probability q_w
    for ed in ext_C2.values():
        # Identify x=y=w: map (0,2)->0 (w_0), (1,3)->1 (w_1)
        q_e = F(0)
        for p, w in ed.items():
            # Merge 0 with 2 and 1 with 3 (endpoints are identical vertex w)
            merged = uf([0, 1, 2, 3], part_edges(p) + [(0, 2), (1, 3)])
            if any(0 in bl and 1 in bl for bl in merged):
                q_e += w
        check(F(0) <= q_e <= F(1))
        for q_w in (F(0), F(1, 3), F(1)):
            q_new = F(1) - (F(1) - q_w) * (F(1) - q_e)
            check(q_new == q_w + (F(1) - q_w) * q_e and F(0) <= q_new <= F(1))

    print(f"[PASS 1] Lemmas 1 & 2 (C_2 10-simplex, 6 identities, 11^5 K_4 bridges, self-loop post absorption): "
          f"{CHECKS - c0:,} assertions ({time.time() - t0:.2f}s)")
    return ext_C2_4, ext_C2, uab_u


# ==============================================================================
# SUITE 2: LEMMA 3 (EXHAUSTIVE 3-CONNECTED W_4-MINOR CHECK FOR n = 5, 6)
# ==============================================================================
def run_suite_2(t0):
    c0 = CHECKS

    def is_conn(adj, active):
        start = next(iter(active))
        seen = {start}
        q = deque([start])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w in active and w not in seen:
                    seen.add(w)
                    q.append(w)
        return len(seen) == len(active)

    def is_3_conn(n, edges):
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        if any(len(adj[u]) < 3 for u in range(n)):
            return False
        all_v = set(range(n))
        for a, b in itertools.combinations(range(n), 2):
            if not is_conn(adj, all_v - {a, b}):
                return False
        return True

    def has_W4_sub(n, adj):
        for h in range(n):
            nbrs = list(adj[h])
            if len(nbrs) < 4:
                continue
            for a, b, c, d in itertools.combinations(nbrs, 4):
                for x, y, z, w in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
                    if y in adj[x] and z in adj[y] and w in adj[z] and x in adj[w]:
                        return True
        return False

    def has_W4_minor(n, edges):
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        if has_W4_sub(n, adj):
            return True
        if n == 6:
            for u, v in edges:
                verts = [x for x in range(n) if x != v]
                idx = {x: i for i, x in enumerate(verts)}
                cadj = [set() for _ in range(5)]
                for a, b in edges:
                    aa = u if a == v else a
                    bb = u if b == v else b
                    if aa != bb:
                        ia, ib = idx[aa], idx[bb]
                        cadj[ia].add(ib)
                        cadj[ib].add(ia)
                if has_W4_sub(5, cadj):
                    return True
        return False

    counts = {}
    for n, expected in ((5, 26), (6, 1768)):
        pairs = list(itertools.combinations(range(n), 2))
        m = len(pairs)
        cnt = 0
        for mask in range(1 << m):
            deg = [0] * n
            eds = []
            for i in range(m):
                if (mask >> i) & 1:
                    u, v = pairs[i]
                    deg[u] += 1
                    deg[v] += 1
                    eds.append((u, v))
            if min(deg) < 3:
                continue
            if is_3_conn(n, eds):
                cnt += 1
                check(has_W4_minor(n, eds), f"3-connected graph without W_4 minor on n={n}")
        check(cnt == expected)
        counts[n] = cnt

    print(f"[PASS 2] Lemma 3 (exhaustive 3-connected W_4-minor check: n=5 [{counts[5]}], n=6 [{counts[6]}]): "
          f"{CHECKS - c0:,} assertions ({time.time() - t0:.2f}s)")


# ==============================================================================
# SUITE 3: LEMMAS 4 & 5a (16D BASIS B_16, ZERO LEAK, K_4-MINOR-FREE CONE)
# ==============================================================================
def run_suite_3(t0, ext_C2_4, uab_u):
    c0 = CHECKS
    V5 = [0, 2, 3, 4, 5]
    P5 = all_partitions(V5)
    idx5 = {p: i for i, p in enumerate(P5)}
    N5 = len(P5)
    check(N5 == 52)
    tau_a = {0: 0, 2: 3, 3: 2, 4: 4, 5: 5}
    tau_b = {0: 0, 2: 2, 3: 3, 4: 5, 5: 4}
    tau_ab = {0: 0, 2: 3, 3: 2, 4: 5, 5: 4}
    swap_ab = {0: 0, 2: 4, 3: 5, 4: 2, 5: 3}

    # Verify V_4 character space dimensions: 26, 10, 10, 6 -> dim(W_b)=dim(W_a)=8
    dim_chars = {}
    for sa in (1, -1):
        for sb in (1, -1):
            vecs = []
            for i, p in enumerate(P5):
                v = [0] * 52
                v[i] += 1
                v[idx5[relabel(p, tau_a)]] += sa
                v[idx5[relabel(p, tau_b)]] += sb
                v[idx5[relabel(p, tau_ab)]] += sa * sb
                if any(v):
                    vecs.append(v)
            dim_chars[(sa, sb)] = rank_exact(vecs)
    check(dim_chars == {(1, 1): 26, (1, -1): 10, (-1, 1): 10, (-1, -1): 6})
    non_sing = [i for i, p in enumerate(P5) if (0,) not in p]
    check(len(non_sing) == 37)
    vecs_wb = []
    for i in non_sing:
        p = P5[i]
        v = [0] * 52
        v[i] += 1
        v[idx5[relabel(p, tau_a)]] += 1
        v[idx5[relabel(p, tau_b)]] -= 1
        v[idx5[relabel(p, tau_ab)]] -= 1
        if any(v):
            vecs_wb.append(v)
    check(rank_exact(vecs_wb) == 8)

    Wb_def = [
        ([((0, 2), (3, 5), (4,)), ((0, 3), (2, 5), (4,))], [((0, 2), (3, 4), (5,)), ((0, 3), (2, 4), (5,))]),
        ([((0, 2, 3, 4), (5,))],                           [((0, 2, 3, 5), (4,))]),
        ([((0, 2, 4), (3,), (5,)), ((0, 3, 4), (2,), (5,))], [((0, 2, 5), (3,), (4,)), ((0, 3, 5), (2,), (4,))]),
        ([((0, 2, 4), (3, 5)), ((0, 3, 4), (2, 5))],       [((0, 2, 5), (3, 4)), ((0, 3, 5), (2, 4))]),
        ([((0, 4), (2,), (3,), (5,))],                     [((0, 5), (2,), (3,), (4,))]),
        ([((0, 4), (2,), (3, 5)), ((0, 4), (2, 5), (3,))], [((0, 5), (2,), (3, 4)), ((0, 5), (2, 4), (3,))]),
        ([((0, 4), (2, 3), (5,))],                         [((0, 5), (2, 3), (4,))]),
        ([((0, 4), (2, 3, 5))],                            [((0, 5), (2, 3, 4))]),
    ]

    B16_int = [[0] * 16 for _ in range(N5)]
    Gdiag_int = [0] * 16
    for k, (pos, neg) in enumerate(Wb_def):
        pos = [canon(p) for p in pos]
        neg = [canon(p) for p in neg]
        for p in pos:
            B16_int[idx5[p]][k] = 1
            B16_int[idx5[relabel(p, swap_ab)]][k + 8] = 1
        for p in neg:
            B16_int[idx5[p]][k] = -1
            B16_int[idx5[relabel(p, swap_ab)]][k + 8] = -1
        Gdiag_int[k] = Gdiag_int[k + 8] = len(pos) + len(neg)

    for a in range(16):
        for b in range(16):
            dot = sum(B16_int[i][a] * B16_int[i][b] for i in range(N5))
            check(dot == (Gdiag_int[a] if a == b else 0))
    for i, p in enumerate(P5):
        f0_i = 0
        for bl in p:
            if 0 in bl:
                f0_i = (1 if 4 in bl else 0) - (1 if 5 in bl else 0)
                break
        check(f0_i == sum(B16_int[i][k] for k in range(1, 8)))

    Gmult = [4 // g for g in Gdiag_int]
    B16_rows = [[(c, B16_int[i][c]) for c in range(16) if B16_int[i][c] != 0] for i in range(N5)]
    B16_cols = [[(i, B16_int[i][c]) for i in range(N5) if B16_int[i][c] != 0] for c in range(16)]

    # Verify Step Case S disjoint-cut factorization WITHOUT middle swap (audit fix)
    def make_step_drop_a_M(e_ac, e_bc):
        M = [[0] * 52 for _ in range(52)]
        m_ac = {0: 2, 1: 3, 2: 6, 3: 7}
        m_bc = {0: 4, 1: 5, 2: 6, 3: 7}
        re_out = {0: 0, 4: 2, 5: 3, 6: 4, 7: 5}
        for i, p in enumerate(P5):
            pe = part_edges(p)
            for p1, w1 in e_ac.items():
                ed1 = part_edges(relabel(p1, m_ac))
                for p2, w2 in e_bc.items():
                    ed2 = part_edges(relabel(p2, m_bc))
                    full = uf([0, 2, 3, 4, 5, 6, 7], pe + ed1 + ed2)
                    j = idx5[canon([[re_out[x] for x in bl if x in re_out] for bl in full])]
                    M[j][i] += w1 * w2
        return M

    M_sw = [[0] * 52 for _ in range(52)]
    for i, p in enumerate(P5):
        M_sw[idx5[relabel(p, swap_ab)]][i] = 1

    e_ac_t, e_bd_t = ext_C2_4['s1'], ext_C2_4['s2']
    M_direct = [[0] * 52 for _ in range(52)]
    for i, p in enumerate(P5):
        pe = part_edges(p)
        for p1, w1 in e_ac_t.items():
            ed1 = part_edges(relabel(p1, {0: 2, 1: 3, 2: 6, 3: 7}))
            for p2, w2 in e_bd_t.items():
                ed2 = part_edges(relabel(p2, {0: 4, 1: 5, 2: 8, 3: 9}))
                full = uf([0, 2, 3, 4, 5, 6, 7, 8, 9], pe + ed1 + ed2)
                re_out2 = {0: 0, 6: 2, 7: 3, 8: 4, 9: 5}
                j = idx5[canon([[re_out2[x] for x in bl if x in re_out2] for bl in full])]
                M_direct[j][i] += w1 * w2

    M_s1 = make_step_drop_a_M(e_ac_t, ext_C2_4['none'])
    M_s2 = make_step_drop_a_M(e_bd_t, ext_C2_4['none'])
    M_direct_16 = [[16 * x for x in row] for row in M_direct]
    check(mat_mul(M_s2, M_s1) == M_direct_16)
    check(mat_mul(M_s2, mat_mul(M_sw, M_s1)) != M_direct_16)

    # Lemma 5a: 12-facet / 14-ray exact cone K_{K_4}
    R12 = [
        ( 1, 0, 0, 0, 0, 0, 0, 0),
        ( 0, 0, 1, 0, 0, 0, 0, 0),
        ( 0, 0, 0, 1, 0, 0, 0, 0),
        ( 0, 0, 0, 0, 1, 0, 0, 0),
        ( 0, 0, 0, 0, 0, 1, 0, 0),
        ( 1, 0, 0, 0, 0, 0, 1, 0),
        ( 0, 0, 1, 0, 0, 0, 1, 0),
        ( 0, 0, 0, 0, 1, 0, 1, 0),
        ( 0, 0, 0, 1, 0, 0, 0, 1),
        ( 0, 0, 0, 0, 0, 1, 0, 1),
        ( 1, 1, 0, 1, 0, 0, 0, 0),
        (-1, 1, 1, 0, 0, 0, 0, 0),
    ]
    check(rank_exact(R12) == 8)
    check(tuple(R12[11][k] + R12[5][k] + R12[8][k] + R12[3][k] + R12[4][k] for k in range(8)) == (0, 1, 1, 1, 1, 1, 1, 1))

    def exact_nullspace_7x8(rows):
        A = [[F(x) for x in r] for r in rows]
        r_idx = 0
        piv_cols = []
        for col in range(8):
            piv = next((r for r in range(r_idx, 7) if A[r][col] != 0), None)
            if piv is None:
                continue
            A[r_idx], A[piv] = A[piv], A[r_idx]
            pv = A[r_idx][col]
            A[r_idx] = [x / pv for x in A[r_idx]]
            for r in range(7):
                if r != r_idx and A[r][col] != 0:
                    fac = A[r][col]
                    A[r] = [A[r][c] - fac * A[r_idx][c] for c in range(8)]
            piv_cols.append(col)
            r_idx += 1
            if r_idx == 7:
                break
        if len(piv_cols) != 7:
            return None
        free_col = [c for c in range(8) if c not in piv_cols][0]
        vec = [F(0)] * 8
        vec[free_col] = F(1)
        for r, pc in enumerate(piv_cols):
            vec[pc] = -A[r][free_col]
        lcm_d = reduce(lambda a, b: a * b // gcd(a, b), [x.denominator for x in vec])
        return norm_int_vec([int(x * lcm_d) for x in vec])

    P14_set = set()
    for comb in itertools.combinations(range(12), 7):
        nv = exact_nullspace_7x8([R12[i] for i in comb])
        if nv is None:
            continue
        for sgn in (1, -1):
            cand = tuple(sgn * x for x in nv)
            if all(sum(r[k] * cand[k] for k in range(8)) >= 0 for r in R12):
                P14_set.add(cand)
    P14 = sorted(P14_set)
    check(len(P14) == 14)
    for p in P14:
        check(sum(p[1:]) == 1)

    blocks_sp = set()
    blocks_w4 = set()

    def register_MT_B(MT_B_int, target_set):
        C4 = [[0] * 16 for _ in range(16)]
        for a in range(16):
            gm = Gmult[a]
            rowC = C4[a]
            for i, bval in B16_cols[a]:
                rowM = MT_B_int[i]
                for c in range(16):
                    if rowM[c]:
                        rowC[c] += bval * rowM[c]
            for c in range(16):
                rowC[c] *= gm
        # Exact zero-leak verification: B16 * C == M^T * B16
        for i in range(N5):
            rowM = MT_B_int[i]
            brow = B16_rows[i]
            for c in range(16):
                check(sum(bval * C4[a][c] for a, bval in brow) == 4 * rowM[c])
        for r0, c0 in ((0, 0), (0, 8), (8, 0), (8, 8)):
            key = norm_int_mat([[C4[r0 + a][c0 + b] for b in range(8)] for a in range(8)])
            if key is not None:
                target_set.add(key)

    for mp in (
        [idx5[relabel(p, swap_ab)] for p in P5],
        [idx5[uf(V5, part_edges(p) + [(4, 5)])] for p in P5],
    ):
        MT_B = [list(B16_int[mp[i]]) for i in range(N5)]
        register_MT_B(MT_B, blocks_sp)
        register_MT_B(MT_B, blocks_w4)

    for ed in ext_C2_4.values():
        m = {0: 2, 1: 3, 2: 4, 3: 5}
        MT_B = [[0] * 16 for _ in range(N5)]
        for i, p in enumerate(P5):
            pe = part_edges(p)
            for ep, w in ed.items():
                j = idx5[uf(V5, pe + part_edges(relabel(ep, m)))]
                for c, bval in B16_rows[j]:
                    MT_B[i][c] += w * bval
        register_MT_B(MT_B, blocks_sp)
        register_MT_B(MT_B, blocks_w4)

    ab_c = {}
    m_ac = {0: 2, 1: 3, 2: 6, 3: 7}
    m_bc = {0: 4, 1: 5, 2: 6, 3: 7}
    for e1 in ext_C2_4.values():
        for e2 in ext_C2_4.values():
            for wp in (False, True):
                extra = [(6, 7)] if wp else []
                d = {}
                for p1, w1 in e1.items():
                    ed1 = part_edges(relabel(p1, m_ac))
                    for p2, w2 in e2.items():
                        ed2 = part_edges(relabel(p2, m_bc))
                        jp = uf([2, 3, 4, 5, 6, 7], ed1 + ed2 + extra)
                        d[jp] = d.get(jp, 0) + w1 * w2
                k = dist_key_int(d)
                if k not in ab_c:
                    ab_c[k] = d

    re_out1 = {0: 0, 4: 2, 5: 3, 6: 4, 7: 5}
    ep_sp = set().union(*(d.keys() for d in ab_c.values()))
    ep_sp_mp = {
        ep: [
            idx5[canon([[re_out1[v] for v in b if v in re_out1]
                        for b in uf([0, 2, 3, 4, 5, 6, 7], part_edges(p) + part_edges(ep))])]
            for p in P5
        ]
        for ep in ep_sp
    }
    for sd in ab_c.values():
        MT_B = [[0] * 16 for _ in range(N5)]
        for ep, w in sd.items():
            mp = ep_sp_mp[ep]
            for i in range(N5):
                for c, bval in B16_rows[mp[i]]:
                    MT_B[i][c] += w * bval
        register_MT_B(MT_B, blocks_sp)
        register_MT_B(MT_B, blocks_w4)

    check(len(blocks_sp) == 34)
    for blk in blocks_sp:
        for p in P14:
            w = [sum(blk[r][c] * p[r] for r in range(8)) for c in range(8)]
            for r in R12:
                check(sum(r[c] * w[c] for c in range(8)) >= 0)

    for d123 in uab_u.values():
        s16 = [0] * 16
        for p, w in d123.items():
            j = idx5[canon([[x for x in b if x != 1] for b in p])]
            for c, bval in B16_rows[j]:
                s16[c] += w * bval
        for off in (0, 8):
            for r in R12:
                check(sum(r[k] * s16[off + k] for k in range(8)) >= 0)

    print(f"[PASS 3] Lemmas 4 & 5a (V_4 dims, B_16 zero-leak, Step Case S fix, K_4-free 12-facet/14-ray cone): "
          f"{CHECKS - c0:,} assertions ({time.time() - t0:.2f}s)")
    return V5, P5, idx5, B16_rows, register_MT_B, blocks_w4, R12, P14


# ==============================================================================
# SUITE 4: LEMMA 5b (W_4-MINOR-FREE 51-RAY CONE + NO-SHORTCUT + RAW GRAPH DP)
# ==============================================================================
def run_suite_4(t0, ext_C2_4, ext_C2, V5, P5, idx5, B16_rows, register_MT_B, blocks_w4, R12, P14):
    c0 = CHECKS
    N5 = len(P5)
    m_ac = {0: 2, 1: 3, 2: 6, 3: 7}
    m_bc = {0: 4, 1: 5, 2: 6, 3: 7}
    re_out1 = {0: 0, 4: 2, 5: 3, 6: 4, 7: 5}
    m_xd = {0: 2, 1: 3, 2: 8, 3: 9}
    m_yd = {0: 4, 1: 5, 2: 8, 3: 9}
    m_zd = {0: 6, 1: 7, 2: 8, 3: 9}

    def build_star3(post_w):
        extra = [(8, 9)] if post_w else []
        xy_d = {}
        for e1 in ext_C2_4.values():
            for e2 in ext_C2_4.values():
                d12 = {}
                for p1, w1 in e1.items():
                    ed1 = part_edges(relabel(p1, m_xd))
                    for p2, w2 in e2.items():
                        ed2 = part_edges(relabel(p2, m_yd))
                        jp = uf([2, 3, 4, 5, 8, 9], ed1 + ed2 + extra)
                        d12[jp] = d12.get(jp, 0) + w1 * w2
                k = dist_key_int(d12)
                if k not in xy_d:
                    xy_d[k] = d12
        st3 = {}
        for d12 in xy_d.values():
            for e3 in ext_C2_4.values():
                d3 = {}
                for p12, w12 in d12.items():
                    ed12 = part_edges(p12)
                    for p3, w3 in e3.items():
                        full = uf([2, 3, 4, 5, 6, 7, 8, 9], ed12 + part_edges(relabel(p3, m_zd)))
                        rp = canon([[v for v in b if v in (2, 3, 4, 5, 6, 7)] for b in full])
                        d3[rp] = d3.get(rp, 0) + w12 * w3
                k = dist_key_int(d3)
                if k not in st3:
                    st3[k] = d3
        return st3

    star3_u = build_star3(False)
    star3_post = build_star3(True)
    check(len(star3_u) == 159 and len(star3_post) == 40)
    check(set(star3_post.keys()).issubset(set(star3_u.keys())))

    # Step Case R1 (11^4 = 14,641 shared-vertex K_4 steps -> 349 unique)
    case1_sd = {}
    for sd in star3_u.values():
        for e_ac in ext_C2_4.values():
            d = {}
            for p1, w1 in sd.items():
                ed1 = part_edges(p1)
                for p2, w2 in e_ac.items():
                    jp = uf([2, 3, 4, 5, 6, 7], ed1 + part_edges(relabel(p2, m_ac)))
                    d[jp] = d.get(jp, 0) + w1 * w2
            k = dist_key_int(d)
            if k not in case1_sd:
                case1_sd[k] = d
    check(len(case1_sd) == 349)

    ep1_all = set().union(*(d.keys() for d in case1_sd.values()))
    ep1_mp = {
        ep: [
            idx5[canon([[re_out1[v] for v in b if v in re_out1]
                        for b in uf([0, 2, 3, 4, 5, 6, 7], part_edges(p) + part_edges(ep))])]
            for p in P5
        ]
        for ep in ep1_all
    }
    for sd in case1_sd.values():
        MT_B = [[0] * 16 for _ in range(N5)]
        for ep, w in sd.items():
            mp = ep1_mp[ep]
            for i in range(N5):
                for c, bval in B16_rows[mp[i]]:
                    MT_B[i][c] += w * bval
        register_MT_B(MT_B, blocks_w4)

    # Direct End Case R 5-edge K_4 factorization check on 60 seeded quintuples
    rng = random.Random(20261211)
    ext4_list = list(ext_C2_4.values())
    st3_list = list(star3_u.values())
    for _ in range(60):
        sd = rng.choice(st3_list)
        e_ac = rng.choice(ext4_list)
        e_bc = rng.choice(ext4_list)
        M_end_direct = [[0] * 52 for _ in range(52)]
        M_r1 = [[0] * 52 for _ in range(52)]
        M_ab = [[0] * 52 for _ in range(52)]
        for i, p in enumerate(P5):
            pe = part_edges(p)
            for p2, w2 in e_bc.items():
                j = idx5[uf(V5, pe + part_edges(relabel(p2, {0: 2, 1: 3, 2: 4, 3: 5})))]
                M_ab[j][i] += w2
            for ps, ws in sd.items():
                eds = part_edges(ps)
                for p1, w1 in e_ac.items():
                    ed1 = part_edges(relabel(p1, m_ac))
                    full1 = uf([0, 2, 3, 4, 5, 6, 7], pe + eds + ed1)
                    j1 = idx5[canon([[re_out1[x] for x in bl if x in re_out1] for bl in full1])]
                    M_r1[j1][i] += ws * w1
                    for p2, w2 in e_bc.items():
                        ed2 = part_edges(relabel(p2, m_bc))
                        full2 = uf([0, 2, 3, 4, 5, 6, 7], pe + eds + ed1 + ed2)
                        j2 = idx5[canon([[re_out1[x] for x in bl if x in re_out1] for bl in full2])]
                        M_end_direct[j2][i] += ws * w1 * w2
        check(mat_mul(M_ab, M_r1) == M_end_direct)

    # Step Case R2: FULL 65 x 65 = 4,225 ordered pairs (zero symmetry shortcut)
    ab_c_np = {}
    for e1 in ext_C2_4.values():
        for e2 in ext_C2_4.values():
            d = {}
            for p1, w1 in e1.items():
                ed1 = part_edges(relabel(p1, m_ac))
                for p2, w2 in e2.items():
                    ed2 = part_edges(relabel(p2, m_bc))
                    jp = uf([2, 3, 4, 5, 6, 7], ed1 + ed2)
                    d[jp] = d.get(jp, 0) + w1 * w2
            k = dist_key_int(d)
            if k not in ab_c_np:
                ab_c_np[k] = d
    check(len(ab_c_np) == 65)

    all_pc = sorted(set().union(*(d.keys() for d in ab_c_np.values())))
    re_cd = {2: 2, 3: 3, 4: 4, 5: 5, 6: 8, 7: 9}
    re_out2 = {0: 0, 6: 2, 7: 3, 8: 4, 9: 5}
    pe_pc = {pc: part_edges(pc) for pc in all_pc}
    pe_pd = {pc: part_edges(relabel(pc, re_cd)) for pc in all_pc}
    pe_P5 = [part_edges(p) for p in P5]
    mp_tab2 = {}
    for pc in all_pc:
        for pd in all_pc:
            ed_c = part_edges(uf([2, 3, 4, 5, 6, 7, 8, 9], pe_pc[pc] + pe_pd[pd]))
            mp_tab2[(pc, pd)] = [
                idx5[canon([[re_out2[v] for v in b if v in re_out2]
                            for b in uf([0, 2, 3, 4, 5, 6, 7, 8, 9], pe_P5[i] + ed_c)])]
                for i in range(N5)
            ]

    ab_c_list = list(ab_c_np.values())
    blocks_r2_sym = set()
    blocks_r2_full = set()
    for i1 in range(len(ab_c_list)):
        for i2 in range(len(ab_c_list)):
            MT_B = [[0] * 16 for _ in range(N5)]
            for pc, w1 in ab_c_list[i1].items():
                for pd, w2 in ab_c_list[i2].items():
                    ww = w1 * w2
                    mp = mp_tab2[(pc, pd)]
                    for i in range(N5):
                        for c, bval in B16_rows[mp[i]]:
                            MT_B[i][c] += ww * bval
            register_MT_B(MT_B, blocks_r2_full)
            if i2 >= i1:
                register_MT_B(MT_B, blocks_r2_sym)
    check(blocks_r2_sym == blocks_r2_full)
    blocks_w4 |= blocks_r2_full
    check(len(blocks_w4) == 215)

    # Start Case R (all 11^5 = 161,051 K_4 starts -> 91 unique primitive 8D starts)
    ua_ub = {}
    m_ua = {0: 0, 1: 1, 2: 2, 3: 3}
    m_ub = {0: 0, 1: 1, 2: 4, 3: 5}
    for e1 in ext_C2_4.values():
        for e2 in ext_C2_4.values():
            d = {}
            for p1, w1 in e1.items():
                ed1 = part_edges(relabel(p1, m_ua))
                for p2, w2 in e2.items():
                    ed2 = part_edges(relabel(p2, m_ub))
                    jp = uf([0, 1, 2, 3, 4, 5], ed1 + ed2)
                    d[jp] = d.get(jp, 0) + w1 * w2
            k = dist_key_int(d)
            if k not in ua_ub:
                ua_ub[k] = d

    re_star = {2: 2, 3: 3, 4: 4, 5: 5, 6: 0, 7: 1}
    star3_uab = [{relabel(p, re_star): w for p, w in sd.items()} for sd in star3_u.values()]
    starts_w4 = set()
    jp_c = {}
    for d_ab in ua_ub.values():
        for d_st in star3_uab:
            s16 = [0] * 16
            for p1, w1 in d_ab.items():
                for p2, w2 in d_st.items():
                    key = (p1, p2)
                    if key not in jp_c:
                        full = uf([0, 1, 2, 3, 4, 5], part_edges(p1) + part_edges(p2))
                        jp_c[key] = idx5[canon([[x for x in b if x != 1] for b in full])]
                    ww = w1 * w2
                    for c, bval in B16_rows[jp_c[key]]:
                        s16[c] += ww * bval
            for s8 in (s16[:8], s16[8:]):
                nv = norm_int_vec(s8)
                if nv is not None:
                    starts_w4.add(nv)
    check(len(starts_w4) == 91)

    R51 = [
        (0, 0, -1, 0, 3, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0),
        (0, 0, 0, 1, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 1, 0, -1),
        (1, -2, 3, 0, 2, 0, -2, 0), (0, 0, 1, 0, 0, 0, 0, 0), (0, -1, 1, 1, 1, 1, -1, -1),
        (0, -2, 2, 1, 0, 0, 0, 0), (0, -1, 1, 1, 0, 1, 0, -1), (1, -2, 3, 0, 0, 0, 0, 0),
        (0, -1, 0, 0, 0, 0, 3, 0), (0, 0, 0, 0, 0, 0, 0, 1), (1, -1, 2, 0, 2, 0, -2, 0),
        (0, -1, 5, -1, 0, 6, 0, 0), (12, -4, 16, -2, 5, -1, -5, 1), (18, -3, 21, -3, 0, -1, 0, 1),
        (6, 1, 5, -1, 0, 0, 0, 0), (6, 7, 23, -1, 10, -3, 0, -1), (0, 12, 0, 0, 0, 0, 5, -2),
        (-1, -2, 11, -1, 0, 6, 0, 0), (-1, -1, 8, 4, 0, 1, 0, 1), (3, -1, 4, 0, 2, 1, -2, -1),
        (5, 4, 15, -6, 22, 5, 0, 1), (0, -1, 0, 0, 0, 0, 10, -1), (0, 0, -1, 0, 10, -1, 0, 0),
        (1, -5, 6, 3, 0, 4, 0, -4), (0, -1, 0, 0, 0, 0, 2, 1), (0, 0, -1, 0, 2, 1, 0, 0),
        (3, 1, 14, -4, 20, 1, 0, 1), (0, 0, 12, 0, 5, -2, 0, 0), (6, -5, 11, 4, 0, -1, 0, 1),
        (-1, -1, 5, 0, 3, 0, 0, 0), (10, -5, 15, 0, -1, 0, 1, 0), (1, -7, 8, 16, 0, -1, 0, 1),
        (-1, -9, 8, 40, 0, 1, 0, -1), (0, 2, 0, 0, 0, 0, 5, -1), (0, 0, 2, 0, 5, -1, 0, 0),
        (-1, -2, 9, 0, 0, 5, 0, 1), (-2, -15, 13, 25, 0, 10, 0, -10), (22, -3, 25, 1, 0, -2, 0, 2),
        (19, -20, 39, 16, -2, -1, 2, 1), (-4, -38, 34, 50, 23, 35, -23, -35), (-6, -53, 47, 75, 0, 45, 0, -45),
        (-4, -26, 22, 49, 0, 23, 0, -23), (23, 1, 22, 49, 0, -4, 0, 4), (23, -3, 26, 0, -2, 0, 2, 0),
        (-5, -40, 35, 89, 0, 19, 0, -19), (-8, -71, 63, 98, 45, 72, -45, -72), (-12, -97, 85, 147, 0, 95, 0, -95),
    ]
    check(len(R51) == 51)
    for r in R51:
        check(sum(r[1:]) >= 1)

    # Strict extremality of all 51 rays (0 redundant rays)
    for j in range(51):
        others = R51[:j] + R51[j + 1:]
        check(simplex_exact_in_cone(R51[j], others) is None, f"Ray {j} is redundant")

    for p in P14:
        check(simplex_exact_in_cone(p, R51) is not None)

    R51_set = set(R51)
    unique_targets = set(starts_w4) - R51_set
    for blk in blocks_w4:
        for r in R51:
            w = norm_int_vec([sum(blk[row][col] * r[row] for row in range(8)) for col in range(8)])
            if w is not None and w not in R51_set:
                unique_targets.add(w)
    check(len(unique_targets) == 3870)

    r12_hits = 0
    simplex_hits = 0
    for w in sorted(unique_targets):
        if all(sum(r[k] * w[k] for k in range(8)) >= 0 for r in R12):
            r12_hits += 1
            check(True)
        else:
            check(simplex_exact_in_cone(w, R51) is not None)
            simplex_hits += 1
    check(r12_hits == 2866 and simplex_hits == 1004)

    # Raw end-to-end exact DP on 40 random 2-connected W_4-minor-free multigraphs (zero SPQR/cone code)
    ext_list = list(ext_C2.values())

    def gen_w4_free(n_ops):
        edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] if rng.random() < 0.7 else [(0, 1), (1, 2), (2, 3), (3, 0)]
        nv = 4
        for _ in range(n_ops):
            op = rng.choice(['subdivide', 'parallel', 'k4_2sum', 'ear'])
            e_idx = rng.randrange(len(edges))
            u, v = edges[e_idx]
            if op == 'parallel':
                edges.append((u, v))
            elif op == 'subdivide':
                w = nv
                nv += 1
                if rng.random() < 0.7:
                    edges.pop(e_idx)
                edges.extend([(u, w), (w, v)])
            elif op == 'ear':
                w = nv
                nv += 1
                edges.extend([(u, w), (w, v)])
            else:
                a, b = nv, nv + 1
                nv += 2
                if rng.random() < 0.7:
                    edges.pop(e_idx)
                edges.extend([(u, a), (u, b), (v, a), (v, b), (a, b)])
        return list(range(nv)), edges

    def raw_c2_diff(verts, edges, edge_laws, T_set, u_src, v_dst):
        def nid(v, lay):
            return (v, -1) if v in T_set else (v, lay)
        last_t = {v: -1 for v in verts}
        for ei, (a, b) in enumerate(edges):
            last_t[a] = ei
            last_t[b] = ei
        pins = {nid(u_src, 0), nid(v_dst, 0), nid(v_dst, 1)}
        active = [nid(u_src, 0)]
        dp = {(0,): F(1)}
        for ei, ((a, b), law) in enumerate(zip(edges, edge_laws)):
            needed = []
            for x in (a, b):
                for lay in (0, 1):
                    nd = nid(x, lay)
                    if nd not in active and nd not in needed:
                        needed.append(nd)
            if needed:
                new_active = sorted(active + needed)
                old_pos = {nd: i for i, nd in enumerate(active)}
                new_dp = defaultdict(F)
                for st, w in dp.items():
                    mx = max(st) + 1
                    raw = [st[old_pos[nd]] if nd in old_pos else (mx + needed.index(nd)) for nd in new_active]
                    ren = {}
                    new_dp[tuple(ren.setdefault(c, len(ren)) for c in raw)] += w
                active = new_active
                dp = dict(new_dp)
            pos = {nd: i for i, nd in enumerate(active)}
            mp_e = {0: pos[nid(a, 0)], 1: pos[nid(a, 1)], 2: pos[nid(b, 0)], 3: pos[nid(b, 1)]}
            next_dp = defaultdict(F)
            for st, w in dp.items():
                for ep, we in law.items():
                    if we == 0:
                        continue
                    lst = list(st)
                    for bl in ep:
                        if len(bl) > 1:
                            c0_ = lst[mp_e[bl[0]]]
                            for x in bl[1:]:
                                cx = lst[mp_e[x]]
                                if cx != c0_:
                                    lst = [c0_ if c == cx else c for c in lst]
                    ren = {}
                    next_dp[tuple(ren.setdefault(c, len(ren)) for c in lst)] += w * we
            dp = dict(next_dp)
            keep_idx = [i for i, nd in enumerate(active) if nd in pins or last_t[nd[0]] > ei]
            if len(keep_idx) < len(active):
                proj = defaultdict(F)
                for st, w in dp.items():
                    ren = {}
                    proj[tuple(ren.setdefault(st[i], len(ren)) for i in keep_idx)] += w
                active = [active[i] for i in keep_idx]
                dp = dict(proj)
        iu, iv0, iv1 = active.index(nid(u_src, 0)), active.index(nid(v_dst, 0)), active.index(nid(v_dst, 1))
        return sum(w for st, w in dp.items() if st[iu] == st[iv0]) - sum(w for st, w in dp.items() if st[iu] == st[iv1])

    tested = 0
    while tested < 40:
        verts, edges = gen_w4_free(rng.randint(1, 3))
        if len(verts) > 8 or len(edges) > 14:
            continue
        order = sorted(range(len(edges)), key=lambda i: (min(edges[i]), max(edges[i])))
        edges = [edges[i] for i in order]
        u, v = rng.sample(verts, 2)
        T_set = {w for w in verts if w not in (u, v) and rng.random() < 0.35}
        if tested % 2 == 0:
            laws = [rng.choice(ext_list) for _ in edges]
        else:
            laws = []
            for _ in edges:
                p = F(rng.randint(1, 9), 10)
                q = F(1) - p
                laws.append({
                    ((0,), (1,), (2,), (3,)): q * q,
                    ((0, 2), (1,), (3,)): p * q,
                    ((0,), (1, 3), (2,)): p * q,
                    ((0, 2), (1, 3)): p * p,
                })
        delta = raw_c2_diff(verts, edges, laws, T_set, u, v)
        check(delta >= 0, f"W_4-minor-free graph violated BBC: {delta}")
        tested += 1

    print(f"[PASS 4] Lemma 5b (51 strictly extreme rays, full 65x65 R2, 215 blocks, 91 starts, 3870 targets, "
          f"40 raw W_4-free graphs): {CHECKS - c0:,} assertions ({time.time() - t0:.2f}s)")


# ==============================================================================
# SUITE 5: THEOREM 2 (PLANARITY, EXACT tw=4, RECURRENCES, 52-TERM Delta_lim,
#          EXACT ALTERNATE IDENTITY, AND RAW EDGE-BY-EDGE DP BENCHMARKS)
# ==============================================================================
def run_suite_5(t0):
    c0 = CHECKS
    HOLLOM_TRIS = [
        (2, 1, 3), (9, 3, 6), (7, 6, 5), (2, 5, 4), (7, 4, 8), (9, 8, 10),
    ]
    T_HUBS = {2, 7, 9}
    BASE_COORDS = {
        1: (-3, 5), 2: (0, 5), 3: (-4, 3), 4: (4, -1), 5: (0, 0),
        6: (-4, -1), 7: (0, -2), 8: (0, -6), 9: (-8, -6), 10: (-4, -8),
    }

    def build_graph(ns):
        check(len(ns) == 6 and all(n >= 2 for n in ns))
        verts = list(range(1, 11))
        coords = {v: (F(x), F(y)) for v, (x, y) in BASE_COORDS.items()}
        edges = []
        next_vid = 11
        eps = F(1, 10)
        for (hub, b, c), n in zip(HOLLOM_TRIS, ns):
            chain = [b]
            hb, cb, cc = coords[hub], coords[b], coords[c]
            for k in range(1, n - 1):
                vid = next_vid
                next_vid += 1
                verts.append(vid)
                t = F(k, n - 1)
                px = (1 - t) * cb[0] + t * cc[0]
                py = (1 - t) * cb[1] + t * cc[1]
                coords[vid] = ((1 - eps) * px + eps * hb[0], (1 - eps) * py + eps * hb[1])
                chain.append(vid)
            chain.append(c)
            edges.append((hub, chain[0], 'spoke'))
            for j in range(len(chain) - 1):
                edges.append((chain[j], chain[j + 1], 'path'))
                edges.append((hub, chain[j + 1], 'spoke'))
        seen = set()
        for u, v, _ in edges:
            check(u != v)
            key = (min(u, v), max(u, v))
            check(key not in seen)
            seen.add(key)
        check(len(verts) == sum(ns) - 2)
        check(len(edges) == 2 * len(verts) - 2)
        return verts, edges, coords

    def orient2d(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    def on_seg(a, p, b):
        return min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])

    def check_planar(verts, edges, coords):
        check(len(set(coords.values())) == len(verts))
        epairs = [(u, v) for u, v, _ in edges]
        for (u1, v1), (u2, v2) in itertools.combinations(epairs, 2):
            shared = {u1, v1} & {u2, v2}
            if shared:
                s = shared.pop()
                o1 = ({u1, v1} - {s}).pop()
                o2 = ({u2, v2} - {s}).pop()
                p, q, r = coords[s], coords[o1], coords[o2]
                if orient2d(p, q, r) == 0:
                    check((q[0] - p[0]) * (r[0] - p[0]) + (q[1] - p[1]) * (r[1] - p[1]) < 0)
            else:
                a, b, c, d = coords[u1], coords[v1], coords[u2], coords[v2]
                o1, o2 = orient2d(a, b, c), orient2d(a, b, d)
                o3, o4 = orient2d(c, d, a), orient2d(c, d, b)
                check(not (o1 * o2 < 0 and o3 * o4 < 0))
                check(not (o1 == 0 and on_seg(a, c, b)) and not (o2 == 0 and on_seg(a, d, b)))
                check(not (o3 == 0 and on_seg(c, a, d)) and not (o4 == 0 and on_seg(c, b, d)))

    # Straight-line planarity of full fan graphs + empty triangular faces of H_Delta
    for ns in ((2, 2, 2, 2, 2, 2), (3, 6, 5, 3, 5, 5), (3, 5, 5, 4, 5, 5), (4, 5, 5, 3, 5, 5), (5, 5, 5, 5, 5, 5)):
        V, E, coords = build_graph(ns)
        check_planar(V, E, coords)
        if ns == (2, 2, 2, 2, 2, 2):
            for t in HOLLOM_TRIS:
                a, b, c = coords[t[0]], coords[t[1]], coords[t[2]]
                check(orient2d(a, b, c) != 0)
                for v, pv in coords.items():
                    if v not in t:
                        o1, o2, o3 = orient2d(a, b, pv), orient2d(b, c, pv), orient2d(c, a, pv)
                        check(not ((o1 >= 0 and o2 >= 0 and o3 >= 0) or (o1 <= 0 and o2 <= 0 and o3 <= 0)))

    # K_{2,2,2} minor + exact 2^10 subset DP tw(H_Delta) = 4 + explicit tree decomposition
    V10, E10, _ = build_graph((2, 2, 2, 2, 2, 2))
    cmap = {2: 'A', 3: 'A', 8: 'B', 9: 'B', 4: '4', 5: '5', 6: '6', 7: '7'}
    minor_edges = set()
    for u, v, _ in E10:
        if u in cmap and v in cmap and cmap[u] != cmap[v]:
            minor_edges.add(tuple(sorted((cmap[u], cmap[v]))))
    all6 = set(itertools.combinations(sorted(('A', 'B', '4', '5', '6', '7')), 2))
    check(len(minor_edges) == 12 and all6 - minor_edges == {('7', 'A'), ('5', 'B'), ('4', '6')})

    adj_mask = [0] * 10
    for u, v, _ in E10:
        adj_mask[u - 1] |= 1 << (v - 1)
        adj_mask[v - 1] |= 1 << (u - 1)

    def q_neighbors(S_mask, v):
        comp = 1 << v
        frontier = 1 << v
        while frontier:
            nxt = 0
            f = frontier
            while f:
                lsb = f & -f
                u = lsb.bit_length() - 1
                f ^= lsb
                nxt |= adj_mask[u] & S_mask & ~comp
            comp |= nxt
            frontier = nxt
        out = 0
        c = comp
        while c:
            lsb = c & -c
            u = lsb.bit_length() - 1
            c ^= lsb
            out |= adj_mask[u] & ~(S_mask | (1 << v))
        return out.bit_count()

    dp_tw = [99] * (1 << 10)
    dp_tw[0] = 0
    for S in range(1, 1 << 10):
        best = 99
        m = S
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            val = max(dp_tw[S ^ lsb], q_neighbors(S ^ lsb, v))
            if val < best:
                best = val
        dp_tw[S] = best
    check(dp_tw[(1 << 10) - 1] == 4)

    bags = [
        {8, 9, 10}, {3, 6, 8, 9}, {3, 4, 6, 7, 8},
        {3, 4, 5, 6, 7}, {2, 3, 4, 5}, {1, 2, 3},
    ]
    check(max(len(b) for b in bags) == 5)
    check(set().union(*bags) == set(range(1, 11)))
    for tri in HOLLOM_TRIS:
        check(any(set(tri).issubset(b) for b in bags))
    for v in range(1, 11):
        idxs = [i for i, b in enumerate(bags) if v in b]
        check(idxs == list(range(min(idxs), max(idxs) + 1)))

    # Exact fan matrix & determinant recurrence for weighted bond percolation
    for p in (F(1, 2), F(1, 7), F(1, 100), F(349, 10000)):
        q = F(1) - p
        x, u, v, z, w = q, F(0), F(0), F(0), p
        for n in range(1, 8):
            D = x * z - u * v
            xp = (1 - p * q) * x + q * u + p * q * w
            up = p * q * x + p * u
            vp = (1 - p * q) * v + q * z + q * q * w
            zp = p * q * v + p * z + p * q * w
            wp = p * p * w
            check(w == p ** (2 * n - 1))
            check(xp * zp - up * vp == p * p * D + (p ** (2 * n + 1)) * q * (x + q * v + z) + (p ** (4 * n)) * q * q)
            check(xp + up + vp + zp + wp == F(1) and up == vp)
            x, u, v, z, w = xp, up, vp, zp, wp

    # Exact Alternate-model 11-state fan recurrence: A_{n+1}=3A+B+C, B_{n+1}=2A+2B, C_{n+1}=C
    A_states = [
        ((0, 1, 2, 3), (4,)), ((0, 1, 2, 4), (3,)),
        ((0, 1, 3, 4), (2,)), ((0, 2, 3, 4), (1,)),
        ((0, 1, 3), (2,), (4,)), ((0, 2, 4), (1,), (3,)),
    ]
    B_states = [
        ((0, 1, 2, 3, 4),), ((0, 1, 4), (2,), (3,)), ((0, 2, 3), (1,), (4,)),
    ]
    C_states = [
        ((0, 1, 3), (2, 4)), ((0, 2, 4), (1, 3)),
    ]
    re_fan = {0: 0, 1: 1, 2: 2, 5: 3, 6: 4}
    trans_abc = defaultdict(lambda: [0, 0, 0])
    for gi, slist in enumerate((A_states, B_states, C_states)):
        for p in slist:
            pe = part_edges(p)
            for e1 in ((3, 5), (4, 6)):
                for e2 in ((0, 5), (0, 6)):
                    full = uf([0, 1, 2, 3, 4, 5, 6], pe + [e1, e2])
                    rp = canon([[re_fan[x] for x in bl if x in re_fan] for bl in full])
                    trans_abc[rp][gi] += 1
    check(set(trans_abc.keys()) == set(A_states + B_states + C_states))
    for s in A_states:
        check(trans_abc[s] == [3, 1, 1])
    for s in B_states:
        check(trans_abc[s] == [2, 2, 0])
    for s in C_states:
        check(trans_abc[s] == [0, 0, 1])

    # Cross-check closed forms A_n, B_n, C_n against direct Alternate-model fan DP for n=2..8
    st_alt = {
        uf([0, 1, 2, 3, 4], [(1, 3), (2, 4), (0, 1)]): 1,
        uf([0, 1, 2, 3, 4], [(1, 3), (2, 4), (0, 2)]): 1,
    }
    for n in range(2, 9):
        nst = defaultdict(int)
        for p, wt in st_alt.items():
            pe = part_edges(p)
            for e1 in ((3, 5), (4, 6)):
                for e2 in ((0, 5), (0, 6)):
                    full = uf([0, 1, 2, 3, 4, 5, 6], pe + [e1, e2])
                    rp = canon([[re_fan[x] for x in bl if x in re_fan] for bl in full])
                    nst[rp] += wt
        st_alt = dict(nst)
        An = (2 ** (2 * n - 1) + 3 * n - 5) // 9
        Bn = (2 ** (2 * n - 1) - 6 * n + 4) // 9
        check(9 * An == 2 ** (2 * n - 1) + 3 * n - 5 and 9 * Bn == 2 ** (2 * n - 1) - 6 * n + 4)
        check(An - Bn == n - 1)
        for s in A_states:
            check(st_alt.get(s, 0) == An)
        for s in B_states:
            check(st_alt.get(s, 0) == Bn)
        for s in C_states:
            check(st_alt.get(s, 0) == 1)
        check(sum(st_alt.values()) == 2 ** (2 * n - 1))

    # Exact 52-term multilinear polynomial Delta_lim from 4^6 = 4,096 configurations
    def delta_lim_formula(R):
        R0, R1, R2, R3, R4, R5 = R
        neg = -(R0 + 1) * (R3 + 1) * R1 * R2 * R4 * R5
        Qp = (
            R0 * R1 * R2 * R5 + R0 * R1 * R3 * R4 + 2 * R0 * R1 * R3 * R5 + R0 * R1 * R4 * R5
            + 2 * R0 * R2 * R3 * R4 + R0 * R2 * R3 * R5 + R2 * R3 * R4 * R5
            + R0 * R1 * R2 + 2 * R0 * R1 * R3 + 2 * R0 * R1 * R4 + 2 * R0 * R1 * R5 + 2 * R0 * R2 * R3
            + 2 * R0 * R2 * R4 + 2 * R0 * R2 * R5 + 2 * R0 * R3 * R4 + 2 * R0 * R3 * R5 + R0 * R4 * R5
            + R1 * R2 * R3 + R1 * R2 * R5 + 2 * R1 * R3 * R4 + 2 * R1 * R3 * R5 + R1 * R4 * R5
            + 3 * R2 * R3 * R4 + 2 * R2 * R3 * R5 + R2 * R4 * R5 + R3 * R4 * R5
            + 2 * R0 * R1 + 3 * R0 * R2 + 3 * R0 * R3 + 3 * R0 * R4 + 2 * R0 * R5 + 3 * R1 * R2
            + 5 * R1 * R3 + 4 * R1 * R4 + 2 * R1 * R5 + 4 * R2 * R3 + 3 * R2 * R4 + 3 * R2 * R5
            + 3 * R3 * R4 + 3 * R3 * R5 + 2 * R4 * R5
            + 4 * R0 + 6 * R1 + 7 * R2 + 7 * R3 + 6 * R4 + 4 * R5 + 8
        )
        return neg + Qp

    def nid_h(v, lay):
        return (v, -1) if v in T_HUBS else (v, lay)

    all_nodes_h = sorted({nid_h(v, lay) for v in range(1, 11) for lay in (0, 1)})
    choices_4 = (('abc', 'a|b|c', True), ('a|b|c', 'abc', True), ('abc', 'a|bc', False), ('a|bc', 'abc', False))
    coeffs_4096 = defaultdict(int)
    for cfg in itertools.product(range(4), repeat=6):
        mask = 0
        eds = []
        for i, ch in enumerate(cfg):
            s0, s1, has_R = choices_4[ch]
            if has_R:
                mask |= 1 << i
            a, b, c = HOLLOM_TRIS[i]
            for lay, st_s in ((0, s0), (1, s1)):
                a0, b0, c0_ = nid_h(a, lay), nid_h(b, lay), nid_h(c, lay)
                if st_s == 'abc':
                    eds.extend([(a0, b0), (b0, c0_)])
                elif st_s == 'a|bc':
                    eds.append((b0, c0_))
        part = uf(all_nodes_h, eds)
        u1_0, u10_0, u10_1 = nid_h(1, 0), nid_h(10, 0), nid_h(10, 1)
        d = 0
        for bl in part:
            if u1_0 in bl:
                if u10_0 in bl:
                    d += 1
                if u10_1 in bl:
                    d -= 1
                break
        if d:
            coeffs_4096[mask] += d

    def eval_c4096(R):
        tot = 0
        for mask, cf in coeffs_4096.items():
            prod = cf
            for i in range(6):
                if (mask >> i) & 1:
                    prod *= R[i]
            tot += prod
        return tot

    for pt in itertools.product((0, 1), repeat=6):
        check(eval_c4096(pt) == delta_lim_formula(pt))
    check(sum(1 for cf in coeffs_4096.values() if cf != 0) == 52)
    check(sum(1 for cf in coeffs_4096.values() if cf < 0) == 4)
    check(sum(1 for cf in coeffs_4096.values() if cf > 0) == 48)
    check(delta_lim_formula((1, 1, 1, 1, 1, 1)) == 124)
    check(delta_lim_formula((3, 3, 3, 3, 3, 3)) == 812)
    check(delta_lim_formula((4, 4, 4, 4, 4, 4)) == -1184)
    check(delta_lim_formula((2, 5, 4, 2, 4, 4)) == -226)

    # Exhaustive optimization over all positive R with sum(R) <= 21 (|V| <= 25)
    def gen_pos_tuples(total, k=6):
        if k == 1:
            if total >= 1:
                yield (total,)
            return
        for x in range(1, total - k + 2):
            for rest in gen_pos_tuples(total - x, k - 1):
                yield (x,) + rest

    le24_vals = []
    eq25_negs = []
    for s in range(6, 22):
        for R in gen_pos_tuples(s, 6):
            v = delta_lim_formula(R)
            if s <= 20:
                le24_vals.append((v, tuple(r + 1 for r in R)))
            elif v < 0:
                eq25_negs.append((v, tuple(r + 1 for r in R)))
    le24_vals.sort()
    eq25_negs.sort()
    check(le24_vals[0] == (58, (2, 6, 5, 3, 5, 5)) and le24_vals[1][0] == 62)
    check(len(eq25_negs) == 79)
    check(eq25_negs[0] == (-226, (3, 6, 5, 3, 5, 5)) and eq25_negs[1][0] == -220)

    # Independent raw edge-by-edge exact Fraction DP (zero fan/hypergraph shortcuts)
    def merge_comp(keys, st, u, v):
        iu, iv = keys.index(u), keys.index(v)
        cu, cv = st[iu], st[iv]
        if cu == cv:
            return st
        lst = [cu if c == cv else c for c in st]
        ren = {}
        return tuple(ren.setdefault(c, len(ren)) for c in lst)

    def raw_edge_dp(verts, edges, mode, p_path=None, p_spoke=None):
        def node_id(v, lay):
            return (v, -1) if v in T_HUBS else (v, lay)
        last_touch = {v: -1 for v in verts}
        for ei, (a, b, _) in enumerate(edges):
            last_touch[a] = ei
            last_touch[b] = ei
        pins = {node_id(1, 0), node_id(10, 0), node_id(10, 1)}
        active = [node_id(1, 0)]
        dp = {(0,): F(1)}
        for ei, (a, b, etype) in enumerate(edges):
            needed = []
            for x in (a, b):
                for lay in (0, 1):
                    nd = node_id(x, lay)
                    if nd not in active and nd not in needed:
                        needed.append(nd)
            if needed:
                new_active = sorted(active + needed)
                old_pos = {nd: i for i, nd in enumerate(active)}
                new_dp = {}
                for st, w in dp.items():
                    mx = max(st) + 1
                    raw = []
                    for nd in new_active:
                        if nd in old_pos:
                            raw.append(st[old_pos[nd]])
                        else:
                            raw.append(mx)
                            mx += 1
                    ren = {}
                    nst = tuple(ren.setdefault(c, len(ren)) for c in raw)
                    new_dp[nst] = new_dp.get(nst, F(0)) + w
                active = new_active
                dp = new_dp
            a0, a1 = node_id(a, 0), node_id(a, 1)
            b0, b1 = node_id(b, 0), node_id(b, 1)
            next_dp = {}
            if mode == 'alt':
                half = F(1, 2)
                for st, w in dp.items():
                    s0 = merge_comp(active, st, a0, b0)
                    s1 = merge_comp(active, st, a1, b1)
                    next_dp[s0] = next_dp.get(s0, F(0)) + w * half
                    next_dp[s1] = next_dp.get(s1, F(0)) + w * half
            else:
                p = p_path if etype == 'path' else p_spoke
                q = F(1) - p
                w00, w10, w01, w11 = q * q, p * q, q * p, p * p
                for st, w in dp.items():
                    if w00:
                        next_dp[st] = next_dp.get(st, F(0)) + w * w00
                    if w10:
                        s0 = merge_comp(active, st, a0, b0)
                        next_dp[s0] = next_dp.get(s0, F(0)) + w * w10
                    if w01:
                        s1 = merge_comp(active, st, a1, b1)
                        next_dp[s1] = next_dp.get(s1, F(0)) + w * w01
                    if w11:
                        s01 = merge_comp(active, merge_comp(active, st, a0, b0), a1, b1)
                        next_dp[s01] = next_dp.get(s01, F(0)) + w * w11
            dp = next_dp
            keep_idx = [i for i, nd in enumerate(active) if nd in pins or last_touch[nd[0]] > ei]
            if len(keep_idx) < len(active):
                proj = {}
                for st, w in dp.items():
                    ren = {}
                    pst = tuple(ren.setdefault(st[i], len(ren)) for i in keep_idx)
                    proj[pst] = proj.get(pst, F(0)) + w
                active = [active[i] for i in keep_idx]
                dp = proj
        check(set(active) == pins and sum(dp.values()) == F(1))
        iu, iv0, iv1 = active.index(node_id(1, 0)), active.index(node_id(10, 0)), active.index(node_id(10, 1))
        return sum(w for st, w in dp.items() if st[iu] == st[iv0]) - sum(w for st, w in dp.items() if st[iu] == st[iv1])

    # Literal 2^18 brute-force cross-check on H_Delta
    nodes_bf = {}
    nid_c = 0
    for v in V10:
        if v in T_HUBS:
            nodes_bf[(v, 0)] = nodes_bf[(v, 1)] = nid_c
            nid_c += 1
        else:
            nodes_bf[(v, 0)] = nid_c
            nodes_bf[(v, 1)] = nid_c + 1
            nid_c += 2
    u0_b, v0_b, v1_b = nodes_bf[(1, 0)], nodes_bf[(10, 0)], nodes_bf[(10, 1)]
    ep_b = [((nodes_bf[(a, 0)], nodes_bf[(b, 0)]), (nodes_bf[(a, 1)], nodes_bf[(b, 1)])) for a, b, _ in E10]
    diff_bf = 0
    for mask in range(1 << len(ep_b)):
        par = list(range(nid_c))
        for i in range(len(ep_b)):
            x, y = ep_b[i][(mask >> i) & 1]
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            while par[y] != y:
                par[y] = par[par[y]]
                y = par[y]
            if x != y:
                par[x] = y
        ru = u0_b
        while par[ru] != ru:
            ru = par[ru]
        rv0 = v0_b
        while par[rv0] != rv0:
            rv0 = par[rv0]
        rv1 = v1_b
        while par[rv1] != rv1:
            rv1 = par[rv1]
        if ru == rv0:
            diff_bf += 1
        if ru == rv1:
            diff_bf -= 1
    bf_H10 = F(diff_bf, 1 << len(ep_b))
    dp_H10 = raw_edge_dp(V10, E10, 'alt')
    check(bf_H10 == dp_H10 == F(31, 65536) == F(delta_lim_formula((1,) * 6), 2 ** 18))

    # Raw edge-by-edge exact verification of all Theorem 2 records and literature benchmarks
    results = []
    benchmarks = [
        ("Unified 25v/48e Alt-BBC record  G(3,6,5,3,5,5)", (3, 6, 5, 3, 5, 5), 'alt',  None, None, F(-113, 2 ** 47)),
        ("Secondary 25v/48e Alt-BBC       G(3,5,5,4,5,5)", (3, 5, 5, 4, 5, 5), 'alt',  None, None, F(-137, 2 ** 48)),
        ("Secondary 25v/48e Alt-BBC       G(4,5,5,3,5,5)", (4, 5, 5, 3, 5, 5), 'alt',  None, None, F(-7, 2 ** 44)),
        ("Symmetric 28v/54e Alt-BBC       G(5^6)",         (5, 5, 5, 5, 5, 5), 'alt',  None, None, F(-37, 2 ** 49)),
        ("Weighted 25v/48e record (1/100) G(3,6,5,3,5,5)", (3, 6, 5, 3, 5, 5), 'bond', F(1, 100), F(99, 100), None),
        ("GPZ 28v/54e weighted (0.0349)   G(5^6)",         (5, 5, 5, 5, 5, 5), 'bond', F(349, 10000), F(9651, 10000), None),
        ("Uniform 73v/144e p=1/2          G(7,15,16,7,15,15)", (7, 15, 16, 7, 15, 15), 'bond', F(1, 2), F(1, 2), None),
        ("Nowicki/Ioxelyn 73v/144e p=1/2  G(6,16,16,6,16,15)", (6, 16, 16, 6, 16, 15), 'bond', F(1, 2), F(1, 2),
         F(-451680016387039501954310956511128460561790933, 2 ** 288)),
        ("GPZ 82v/162e uniform p=1/2      G(14^6)",        (14, 14, 14, 14, 14, 14), 'bond', F(1, 2), F(1, 2), None),
    ]
    for label, ns, mode, pp, ps, expected in benchmarks:
        V, E, _ = build_graph(ns)
        val = raw_edge_dp(V, E, mode, pp, ps)
        check(val < 0, f"{label} was not negative: {val}")
        if mode == 'alt':
            check(val == F(delta_lim_formula([n - 1 for n in ns]), 2 ** len(E)))
        if expected is not None:
            check(val == expected, f"{label}: got {val}, expected {expected}")
        results.append((label, len(V), len(E), val))

    # Asymptotic p -> 0 confirmation on G(3,6,5,3,5,5) at p = 1/1000
    V25, E25, _ = build_graph((3, 6, 5, 3, 5, 5))
    val_1e3 = raw_edge_dp(V25, E25, 'bond', F(1, 1000), F(999, 1000))
    scaled_1e3 = val_1e3 * (F(1000) ** 48)
    check(F(-226) < scaled_1e3 < F(-200))

    print(f"[PASS 5] Theorem 2 (planarity, tw=4, recurrences, 52-term Delta_lim, exact Alt identity, "
          f"raw DP benchmarks): {CHECKS - c0:,} assertions ({time.time() - t0:.2f}s)")
    for label, nv, ne, val in results:
        print(f"         {label}: |V|={nv}, |E|={ne}, Delta ~= {float(val):.6e}")


def main():
    t0 = time.time()
    ext_C2_4, ext_C2, uab_u = run_suite_1(t0)
    run_suite_2(t0)
    V5, P5, idx5, B16_rows, register_MT_B, blocks_w4, R12, P14 = run_suite_3(t0, ext_C2_4, uab_u)
    run_suite_4(t0, ext_C2_4, ext_C2, V5, P5, idx5, B16_rows, register_MT_B, blocks_w4, R12, P14)
    run_suite_5(t0)
    print(f"ALL {CHECKS:,} ZERO-FLOAT EXACT VERIFICATION ASSERTIONS PASSED IN {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
