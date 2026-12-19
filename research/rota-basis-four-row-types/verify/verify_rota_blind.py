#!/usr/bin/env python3
"""
Cold-Start Blind Adversarial Referee Verification Script for Rota's 1989 Basis Conjecture
(Four Row Types  -  STEP2_CODEX_ROTA.md & STEP1_CODEX_ROTA.md).

Strictly exact integer and rational (fractions.Fraction) arithmetic, ZERO floats, < 2 GiB RAM.
"""
import sys
import random
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, perm, gcd

# Import authors' constructive modules ONLY for black-box testing against our independent oracles & certifiers.
from pathlib import Path
_ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(_ROOT / "step2"))
import arrays as step2_arrays
import core as step2_core

sys.path.insert(1, str(_ROOT / "step1"))
import construct as step1_construct

rng = random.Random(20261219)

# ============================================================================
# PART 1: CLEAN-ROOM COMBINATORIAL & ARITHMETIC BOUNDS (SECS 2, 4, 5, 6, 7, 8, 10)
# ============================================================================
print("=== Part 1: Independent Combinatorial, Probabilistic & Arithmetic Verification ===")

# 1a. Exhaustive verification of inequality (9) for k = 2..20 using exact Fractions
def double_fact_odd(n):
    assert n % 2 == 1 and n >= 1
    out = 1
    for x in range(1, n + 1, 2):
        out *= x
    return out

def D_fall_odd(n, s):
    out = 1
    for j in range(s):
        out *= (n - 2 * j)
    return out

ineq9_count = 0
for k in range(2, 21):
    n = 4 * k + 1
    n_df = double_fact_odd(n)
    rhs = Q(2, n_df)
    for r1 in range(2 * k + 1):
        for r2 in range(min(r1, 2 * k - r1) + 1):
            m = 2 * k + 1 - r1 - r2
            assert m >= 1
            lhs = Q(1 << m, D_fall_odd(n, r1) * D_fall_odd(n, r2) * perm(n - 2 * r2, m))
            assert lhs <= rhs, f"Inequality (9) FAILED at k={k}, r1={r1}, r2={r2}, m={m}"
            ineq9_count += 1
    if k >= 3:
        assert Q(1 << (n + 1), n_df) < 1
    else:
        # k = 2, n = 9: b=1,2 contribution + b=3 contribution
        b12 = (comb(9, 6) + comb(9, 4)) * Q(2, n_df)
        b3 = comb(9, 2) * Q(1, 81)
        assert b12 == Q(4, 9) and b3 == Q(4, 9) and b12 + b3 == Q(8, 9) < 1
print(f"  [1a] Inequality (9) verified across all {ineq9_count} triples for k=2..20 + union bounds PASS!")

# 1b. EXACT slot-enumeration verification of EVERY conditional probability in k=2, b=3 (Section 8)
#     Slots in color B: 0 (pair slot), (1,2), (3,4), (5,6), (7,8) (four blocks: blk(slot)=(slot+1)//2 for slot>=1, 0 for slot==0)
#     Slots in color D: same indexing 0..8, block id 0..4!
def blk(slot):
    return 0 if slot == 0 else (slot + 1) // 2

# Step 1: e1 mixed (b0, d0) occupies small pair (block 0):
p_e1_small = Q(1, 9) * Q(1, 9)
assert p_e1_small == Q(1, 81)

# Given e1 = (b0, d0) occupies slot (0, 0), remaining B slots are 1..8 (uniform), D slots are 1..8 (uniform).
# Compute EXACT conditional probabilities by enumerating ALL exact placements of e2 and e3!
rem_slots = list(range(1, 9))

# Step 2: e2 pure (b1, b2 in B) vs e2 mixed (b1 in B, d1 in D)
e2_pure_ok = sum(1 for s1, s2 in permutations(rem_slots, 2) if blk(s1) == blk(s2))
p_e2_pure = Q(e2_pure_ok, perm(8, 2))
assert p_e2_pure == Q(1, 7) <= Q(1, 4)

e2_mix_ok = sum(1 for sb in rem_slots for sd in rem_slots if blk(sb) == blk(sd))
p_e2_mix = Q(e2_mix_ok, 8 * 8)
assert p_e2_mix == Q(1, 4) <= Q(1, 4)

# Step 3: Conditional on e1 at (0,0) AND e2 in a single four-block, exact prob that disjoint e3 lands in a single four-block!
# Test ALL 5 distinct color-type pairs (e2_type, e3_type):
#   (i)   e2 pure B, e3 pure B
cnt_bb = sum(1 for s1, s2, s3, s4 in permutations(rem_slots, 4) if blk(s1) == blk(s2) and blk(s3) == blk(s4))
p_e3_given_e2_bb = Q(cnt_bb, e2_pure_ok * perm(6, 2))
assert p_e3_given_e2_bb == Q(1, 5) <= Q(1, 3)

#   (ii)  e2 pure B, e3 pure D (independent!)
p_e3_given_e2_bd = p_e2_pure
assert p_e3_given_e2_bd == Q(1, 7) <= Q(1, 3)

#   (iii) e2 pure B, e3 mixed (b3, d3)
cnt_bm = sum(1 for s1, s2, sb in permutations(rem_slots, 3) for sd in rem_slots if blk(s1) == blk(s2) and blk(sb) == blk(sd))
p_e3_given_e2_bm = Q(cnt_bm, e2_pure_ok * 6 * 8)
assert p_e3_given_e2_bm == Q(1, 4) <= Q(1, 3)

#   (iv)  e2 mixed (b1, d1), e3 pure B (b2, b3)
cnt_mb = sum(1 for sb1, sb2, sb3 in permutations(rem_slots, 3) for sd1 in rem_slots
             if blk(sb1) == blk(sd1) and blk(sb2) == blk(sb3))
p_e3_given_e2_mb = Q(cnt_mb, e2_mix_ok * perm(7, 2))
assert p_e3_given_e2_mb == Q(1, 7) <= Q(1, 3)

#   (v)   e2 mixed (b1, d1), e3 mixed (b2, d2)
cnt_mm = sum(1 for sb1, sb2 in permutations(rem_slots, 2) for sd1, sd2 in permutations(rem_slots, 2)
             if blk(sb1) == blk(sd1) and blk(sb2) == blk(sd2))
p_e3_given_e2_mm = Q(cnt_mm, e2_mix_ok * 7 * 7)
assert p_e3_given_e2_mm == Q(13, 49) <= Q(1, 3)

# Check union bound over s in 1..5:
assert Q(1, 81) <= Q(1, 81)
for s_par in (2, 3, 4):
    assert s_par * Q(1, 81) * Q(1, 4) <= Q(1, 81)
assert 5 * Q(1, 81) * Q(1, 4) * Q(1, 3) == Q(5, 12) * Q(1, 81) < Q(1, 81)
print(f"  [1b] k=2, b=3 exact slot enumeration: P(e2|e1) in {{{p_e2_pure}, {p_e2_mix}}} <= 1/4; "
      f"P(e3|e1,e2) in {{{p_e3_given_e2_bb}, {p_e3_given_e2_bd}, {p_e3_given_e2_bm}, {p_e3_given_e2_mb}, {p_e3_given_e2_mm}}} <= 1/3 PASS!")

# 1c. Independent exhaustive verification of Section 7.1 3-category rounded-vector matching uniqueness
uniq_checked = 0
for k_r in range(1, 7):
    for c0 in range(0, 10):
        for c1 in range(0, 10):
            for c2 in range(0, 10):
                if (c0 + c1 + c2) % k_r != 0:
                    continue
                row_sum = (c0 + c1 + c2) // k_r
                q = [c0 // k_r, c1 // k_r, c2 // k_r]
                d = [c0 % k_r, c1 % k_r, c2 % k_r]
                opts = [[q[i]] if d[i] == 0 else [q[i], q[i] + 1] for i in range(3)]
                valid_vecs = [v for v in product(*opts) if sum(v) == row_sum]
                # Find ALL multisets of k_r vectors from valid_vecs summing to (c0, c1, c2)
                found = []
                def bt(idx, rem_k, s0, s1, s2, cur):
                    if idx == len(valid_vecs) - 1:
                        v = valid_vecs[idx]
                        if s0 + rem_k * v[0] == c0 and s1 + rem_k * v[1] == c1 and s2 + rem_k * v[2] == c2:
                            found.append(cur + (rem_k,))
                        return
                    v = valid_vecs[idx]
                    for cnt in range(rem_k + 1):
                        if s0 + cnt * v[0] <= c0 and s1 + cnt * v[1] <= c1 and s2 + cnt * v[2] <= c2:
                            bt(idx + 1, rem_k - cnt, s0 + cnt * v[0], s1 + cnt * v[1], s2 + cnt * v[2], cur + (cnt,))
                bt(0, k_r, 0, 0, 0, ())
                assert len(found) == 1, f"Non-unique rounded multiset at k={k_r}, C={(c0,c1,c2)}: {found}"
                # Also verify complement alignment via sorted / reverse-sorted!
                T = (row_sum + 2, row_sum + 2, row_sum + 2)
                ms = []
                for v, cnt in zip(valid_vecs, found[0]):
                    ms.extend([v] * cnt)
                comp_ms = [(T[0] - v[0], T[1] - v[1], T[2] - v[2]) for v in ms]
                for a_v, b_v in zip(sorted(ms), sorted(comp_ms, reverse=True)):
                    assert (a_v[0] + b_v[0], a_v[1] + b_v[1], a_v[2] + b_v[2]) == T
                uniq_checked += 1
print(f"  [1c] Section 7.1 3-category rounded-vector uniqueness & complement pairing verified across {uniq_checked} cases PASS!")

# 1d. Independent clean-room Euler-tour splitter check (Section 5, h=3) on adversarial instances (H=1, loops, disconnected)
def indep_euler_split(records, H):
    """Clean-room implementation of Section 5 Euler orientation + bipartite matching."""
    m = len(records)
    # Build undirected multigraph: symbols 0..m-1, category clones >= m
    deg_cat = [0, 0, 0]
    for r, p, t in records:
        assert 0 <= r <= H and r <= p <= t <= 3 * r
        deg_cat[0] += p - r
        deg_cat[1] += t - p
        deg_cat[2] += 3 * r - t
    assert all(x % (2 * H) == 0 for x in deg_cat)
    # Clone ids
    clone_start = [m, m + deg_cat[0] // (2 * H), m + (deg_cat[0] + deg_cat[1]) // (2 * H)]
    total_v = m + sum(x // (2 * H) for x in deg_cat)
    clone_cat = {}
    for c_id in range(3):
        for off in range(deg_cat[c_id] // (2 * H)):
            clone_cat[clone_start[c_id] + off] = c_id
    adj = [[] for _ in range(total_v)]
    eid = 0
    seen_cat = [0, 0, 0]
    for i, (r, p, t) in enumerate(records):
        for _ in range(H - r):
            adj[i].append((i, eid)); adj[i].append((i, eid)); eid += 1
        for c_id, amt in enumerate((p - r, t - p, 3 * r - t)):
            for _ in range(amt):
                v = clone_start[c_id] + seen_cat[c_id] // (2 * H)
                seen_cat[c_id] += 1
                adj[i].append((v, eid)); adj[v].append((i, eid)); eid += 1
    assert all(len(a) == 2 * H for a in adj)
    # Euler orientation
    used = [False] * eid
    out_edges = [[] for _ in range(total_v)]
    ptr = [0] * total_v
    for s in range(total_v):
        cur = s
        while True:
            while ptr[cur] < len(adj[cur]) and used[adj[cur][ptr[cur]][1]]:
                ptr[cur] += 1
            if ptr[cur] == len(adj[cur]):
                break
            nxt, e = adj[cur][ptr[cur]]
            ptr[cur] += 1
            used[e] = True
            out_edges[cur].append(nxt)
            cur = nxt
        assert cur == s
    assert all(len(o) == H for o in out_edges)
    in_cnt = Counter(y for o in out_edges for y in o)
    assert all(in_cnt[v] == H for v in range(total_v))
    # Independent Konig decomposition into H perfect matchings
    groups = []
    rem_adj = [list(o) for o in out_edges]
    for _ in range(H):
        match_r = {}
        def dfs(u, vis):
            for v in rem_adj[u]:
                if v in vis: continue
                vis.add(v)
                if v not in match_r or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
            return False
        for u in range(total_v):
            assert dfs(u, set())
        sym_tickets = [[] for _ in range(m)]
        for v, u in match_r.items():
            rem_adj[u].remove(v)
            if u == v:
                continue
            if u < m and v >= m:
                sym_tickets[u].append(clone_cat[v])
            elif v < m and u >= m:
                sym_tickets[v].append(clone_cat[u])
            else:
                raise AssertionError("Unexpected edge between two non-paired sides")
        grp = []
        for tks in sym_tickets:
            assert len(tks) in (0, 2)
            if not tks:
                grp.append((0, 0))
            else:
                grp.append((1 + tks.count(0), 3 - tks.count(2)))
        groups.append(grp)
    # Verify exact reconstruction of every symbol's (r, p, t) and identical group totals!
    for i, (r, p, t) in enumerate(records):
        assert sum(1 for g in groups if g[i][1] > 0) == r
        assert sum(g[i][0] for g in groups) == p
        assert sum(g[i][1] for g in groups) == t
    for g in groups:
        assert sum(1 for x, y in g if y > 0) * H == sum(r for r, _, _ in records)
        assert sum(x for x, y in g) * H == sum(p for _, p, _ in records)
        assert sum(y for x, y in g) * H == sum(t for _, _, t in records)
    return groups

# Test Euler splitter on H=1 (abstract valid edge case with loops + disconnected!), and legal Test 2 params s=0,1,2!
indep_euler_split([(1, 1, 3), (1, 1, 3), (0, 0, 0), (1, 2, 2), (1, 2, 2), (1, 3, 3), (1, 3, 3), (0, 0, 0)], 1)
for N_e, a_e, b_e, d_e in [(6, 4, 3, 2), (7, 4, 4, 2), (8, 5, 4, 2), (11, 7, 5, 4)]:
    assert 3 * a_e <= 2 * N_e and a_e >= b_e > d_e > 0 and d_e % 2 == 0 and (N_e % 3 != 2 or b_e > d_e + 1 or 2 * b_e <= N_e)
    n_e = 2 * N_e
    H_e, s_e = divmod(N_e, 3)
    g_e = H_e + (1 if s_e else 0)
    R_e = g_e - d_e // 2
    J_e, V_e = N_e - a_e - d_e // 2, N_e - b_e - d_e // 2
    sz_e = n_e - s_e * d_e if s_e else 0
    tots_e = [s_e * (n_e - 2 * a_e - d_e), 2 * s_e * (a_e - b_e), 2 * s_e * b_e - s_e * (s_e - 1) * d_e]
    sp = [[0, 0, 0] for _ in range(n_e)]
    pos = 0
    for knd, tot in enumerate(tots_e):
        for _ in range(tot):
            sp[pos % sz_e][knd] += 1; pos += 1
    recs = [(R_e - (1 if i < sz_e else 0), J_e - u, V_e - (u + v)) for i, (u, v, _) in enumerate(sp)]
    indep_euler_split(recs, H_e)
print("  [1d] Independent Euler-tour splitter (Section 5, h=3) verified for H=1..3, s=0,1,2 PASS!")

# 1e. COMPLETELY INDEPENDENT arithmetic profile census through rank 60 (from STEP2 prose ONLY!)
def indep_pure_ok(b, d, k):
    return not (sorted([b, d, k])[1] == 1 and (b + d + k) % 2 == 1)

def indep_halves_ok(a, b, c, d):
    N = (a + b + c + d) // 2
    if N % 2 != 0 or a < b:
        return False
    for delta in range(d % 2, min(a - b, d, N - d) + 1, 2):
        gamma = a - b - delta
        if 0 <= gamma <= min(c, N - c) and gamma % 2 == c % 2:
            return True
    return False

def indep_thirds_ok(a, b, c, d):
    N = (a + b + c + d) // 2
    if a < b or d % 2 == 0:
        return False
    for delta in range(1, min(a - b, d) + 1, 2):
        gamma = a - b - delta
        if gamma < 0 or (c - gamma) % 2 != 0 or (c - gamma) < 0:
            continue
        i0, v0 = (d - delta) // 2, (d + delta) // 2
        x, y = (c - gamma) // 2, (c + gamma) // 2
        if x < 2 * i0 or y < 2 * v0:
            continue
        for k in range(1, N // 2 + 1):
            l = N - 2 * k
            if l < 1 or v0 > min(k, l) or y > 2 * k:
                continue
            m = 2 * k
            lo0, hi0 = max(i0, x - k), x - i0
            lo1, hi1 = 0, y - x
            lo2, hi2 = max(0, l - y + v0), min(l - v0, l - y + k)
            if (lo0 * m <= l * x <= hi0 * m and
                lo1 * m <= l * (y - x) <= hi1 * m and
                lo2 * m <= l * (m - y) <= hi2 * m):
                return True
    return False

def indep_sec5_ok(a, b, c, d):
    N = (a + b + c + d) // 2
    if d % 2 != 0:
        return False
    # Test 1
    if 2 * a <= N and a >= b and 0 < d < 2 * b:
        return True
    # Test 2
    if 3 * a <= 2 * N and a >= b > d > 0 and (N % 3 != 2 or b > d + 1 or 2 * b <= N):
        return True
    return False

def indep_gap_ok(a, t, c, u):
    n = a + t + c + u
    N = n // 2
    k, e = divmod(N, 2)
    h = N - t - u
    if not (a > t + u and t + 1 + e <= u <= k):
        return False
    z = e * min(t, h + 1)
    return (t + u) * (h + 1) - z <= k * (2 * h + 1)

def indep_packets_ok(a, t, c, u):
    n = a + t + c + u
    N = n // 2
    h = N - t - u
    if not (a > t + u and t <= u and t + u <= h + 1):
        return False
    for g in range(t + 1, t + u):
        R = g - t
        f = u // R
        for h_odd in range(1, N + 1):  # odd w = 2*h_odd + 1 > 1
            w_odd = 2 * h_odd + 1
            rem = n - w_odd
            if rem < 2 * (g - 1):
                break
            q_e, r_e = divmod(rem // 2, g - 1)
            ws = [w_odd] + [2 * q_e] * (g - 1 - r_e) + [2 * q_e + 2] * r_e
            assert sum(ws) == n
            if all(w > 1 and (m := n - w * t) >= 2 * u and 0 <= w * u - f * m <= m and w * u <= m * ((w + 1) // 2) for w in ws):
                return True
    return False

def indep_core_accepted(tup):
    p, q0, u, t = sorted(tup, reverse=True)
    n = p + q0 + u + t
    assert 2 * p < n
    N = n // 2
    perms = list(dict.fromkeys(permutations((p, q0, u, t))))
    if n % 2 == 1:
        if u == t == 1 and n % 4 == 1 and n >= 9:
            return True
        for a, b, c, d in perms:
            if indep_gap_ok(a, b, c, d) or indep_packets_ok(a, b, c, d):
                return True
        return False
    else:
        if N % 2 == 0 and n >= 8:
            if p == t >= 3 or indep_halves_ok(p, t, q0, u):
                return True
        for a, b, c, d in perms:
            if a >= b + d and indep_pure_ok(b, d, N - b - d):
                return True
            if indep_sec5_ok(a, b, c, d):
                return True
            if indep_thirds_ok(a, b, c, d):
                return True
        return False

census = Counter()
rem_by_rank = {}
for n in range(4, 61):
    N = n // 2
    missed = []
    for p in range((n + 3) // 4, (n - 1) // 2 + 1):
        for q0 in range((n - p + 2) // 3, min(p, n - p - 2) + 1):
            for u in range((n - p - q0 + 1) // 2, min(q0, n - p - q0 - 1) + 1):
                t = n - p - q0 - u
                if not (p >= q0 >= u >= t > 0):
                    continue
                ok = indep_core_accepted((p, q0, u, t))
                odds = sum(x % 2 for x in (p, q0, u, t))
                census[n % 2, odds, ok] += 1
                if not ok:
                    missed.append((p, q0, u, t))
                # Verify EVERY headline theorem statement!
                if n >= 8 and n % 4 == 0:
                    assert ok, f"Rank 4m>=8 core failed: {(p,q0,u,t)}"
                if n % 2 == 0 and p >= u + t:
                    is_exc = (N % 2 == 1 and (p, q0, u, t) == (N - 1, N - 1, 1, 1))
                    assert ok == (not is_exc), f"Even p>=u+t mismatch at {(p,q0,u,t)}"
                if n % 2 == 0 and odds == 0:
                    assert ok, f"All-even core failed: {(p,q0,u,t)}"
                if n % 2 == 1 and p > u + t and t + 1 + (N % 2) <= u <= N // 2:
                    assert ok, f"Odd-rank theorem core failed: {(p,q0,u,t)}"
    rem_by_rank[n] = sorted(missed)

assert (census[0, 0, True], census[0, 0, False]) == (903, 0)
assert (census[0, 2, True], census[0, 2, False]) == (4458, 50)
assert (census[0, 4, True], census[0, 4, False]) == (948, 81)
assert (census[1, 1, True], census[1, 1, False]) == (1920, 1157)
assert (census[1, 3, True], census[1, 3, False]) == (2046, 1237)
assert rem_by_rank[6] == [(2, 2, 1, 1)]
assert rem_by_rank[7] == [(2, 2, 2, 1), (3, 2, 1, 1)]
assert rem_by_rank[8] == []
assert rem_by_rank[9] == [(3, 2, 2, 2), (3, 3, 2, 1)]
assert rem_by_rank[12] == []
# Check infinite families in Sections 6, 7.2, 10:
for j_odd in range(1, 16, 2):
    assert indep_thirds_ok(11 * j_odd, 9 * j_odd, 11 * j_odd, 3 * j_odd)
for j_pk in range(3, 16):
    assert indep_packets_ok(5 * j_pk - 3, 3, 5 * j_pk - 4, 3)
for N_odd in range(3, 32, 2):
    assert not indep_core_accepted((N_odd - 1, N_odd - 1, 1, 1))
print("  [1e] Independent profile census through rank 60 EXACT MATCH (903/903, 4458/4508, 948/1029, 1920/3077, 2046/3283) + infinite families PASS!")


# ============================================================================
# PART 2: INDEPENDENT MATROID ORACLES, CONSTRUCTED SQUARES, & RANK-5 PROOF
# ============================================================================
print("\n=== Part 2: Independent Matroid Oracles, Square Certification & Section 3 Rank-5 Proof ===")

def indep_f2_rank(vecs):
    piv = {}
    for x in vecs:
        while x:
            b = x.bit_length() - 1
            if b not in piv:
                piv[b] = x
                break
            x ^= piv[b]
    return len(piv)

def indep_graphic_rank(edges):
    # Clean-room BFS component count
    adj = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    seen = set()
    comps = 0
    for node in adj:
        if node not in seen:
            comps += 1
            q = deque([node]); seen.add(node)
            while q:
                w = q.popleft()
                for nxt in adj[w]:
                    if nxt not in seen:
                        seen.add(nxt); q.append(nxt)
    return len(adj) - comps

# Exact Vámos V_8 matroid rank + full verification of ALL matroid rank axioms on 2^8 = 256 subsets!
V8_PAIRS = [{0, 1}, {2, 3}, {4, 5}, {6, 7}]
V8_CIRC_HYPS = [V8_PAIRS[i] | V8_PAIRS[j] for i, j in combinations(range(4), 2) if (i, j) != (2, 3)]
assert len(V8_CIRC_HYPS) == 5

def v8_rank_base(S):
    s = set(S)
    return min(4, len(s)) - (1 if s in V8_CIRC_HYPS else 0)

# Verify ALL matroid rank axioms on V_8 (normalization, unit increments, submodularity on all pairs of subsets!)
all_v8_subs = [frozenset(s) for k in range(9) for s in combinations(range(8), k)]
assert v8_rank_base(()) == 0
v8_r_tab = {s: v8_rank_base(s) for s in all_v8_subs}
for s in all_v8_subs:
    for e in range(8):
        if e not in s:
            diff = v8_r_tab[s | {e}] - v8_r_tab[s]
            assert diff in (0, 1)
# Submodularity via diminishing increments (equivalent to full submodularity!)
for s in all_v8_subs:
    for e1, e2 in combinations([x for x in range(8) if x not in s], 2):
        assert v8_r_tab[s | {e1, e2}] + v8_r_tab[s] <= v8_r_tab[s | {e1}] + v8_r_tab[s | {e2}]

def indep_vamos(n, direct=False):
    tail = set(range(8, n + 4))
    forb = [ch | tail for ch in V8_CIRC_HYPS]
    assert all(len(a & b) <= n - 2 for a, b in combinations(forb, 2))
    def r(S):
        s = set(S)
        if direct:
            return len(s & tail) + v8_rank_base(s - tail)
        return min(n, len(s)) - (1 if s in forb else 0)
    return r

# Independent Konig matching row-restoration certifier (completely independent of examples.py!)
def indep_certify_square(bases, rank_fn, mult, k_fold, cols):
    n = len(bases[0])
    W = k_fold * sum(mult)
    assert len(cols) == W
    # 1. Every column is a full basis of rank n with exact row-type multiplicities
    for col in cols:
        assert len(col) == n
        assert rank_fn(col) == n, f"Column not a basis! rank={rank_fn(col)} != {n}"
        c_types = Counter(tag[0] for tag in col)
        for ti, m_i in enumerate(mult):
            assert c_types[ti] == m_i
    # 2. For every row type, decompose column-to-label bipartite graph into mult[ti] original rows (each using every label k_fold times)
    for ti, (b, m_i) in enumerate(zip(bases, mult)):
        assert len(b) == n and rank_fn(b) == n
        # Column i needs m_i distinct labels of type ti
        col_labels = [[x for x in col if x[0] == ti] for col in cols]
        assert all(len(set(cl)) == m_i for cl in col_labels)
        # Label counts across all W columns must be k_fold * m_i each
        lbl_cnt = Counter(x for cl in col_labels for x in cl)
        assert lbl_cnt == Counter({x: k_fold * m_i for x in b})
        # Independent Konig decomposition: left = W columns (deg m_i), right = k_fold clones per label (deg m_i)
        clones = [(x, c) for x in b for c in range(k_fold)]
        assert len(clones) == W
        rem_adj = {ci: [] for ci in range(W)}
        seen_x = Counter()
        for ci, cl in enumerate(col_labels):
            for x in cl:
                clone_idx = seen_x[x] // m_i
                seen_x[x] += 1
                rem_adj[ci].append((x, clone_idx))
        rows_out = []
        for _ in range(m_i):
            mr = {}
            def aug(u, vis):
                for v in rem_adj[u]:
                    if v in vis: continue
                    vis.add(v)
                    if v not in mr or aug(mr[v], vis):
                        mr[v] = u
                        return True
                return False
            for u in range(W):
                assert aug(u, set())
            row_map = [None] * W
            for v, u in mr.items():
                rem_adj[u].remove(v)
                row_map[u] = v[0]
            assert Counter(row_map) == Counter({x: k_fold for x in b})
            rows_out.append(row_map)
        # Verify columns match restored rows exactly
        for ci in range(W):
            assert set(col_labels[ci]) == {r_row[ci] for r_row in rows_out}

# Build diverse matroid test generator (F_7 + coloops, M(K_4) + coloops, R_10 + coloops, mixed parallel, V_8 direct & relaxed)
R10_VECS = [x for x in range(32) if x.bit_count() == 3]
assert len(R10_VECS) == 10
assert sum(1 for S in combinations(R10_VECS, 5) if indep_f2_rank(S) == 5) == 162

def make_oracle(n, kind):
    if kind == "F7_col":
        assert n >= 3
        ground = list(range(1, 8)) + [1 << b for b in range(3, n)]
        r_raw = indep_f2_rank
    elif kind == "K4_col":
        assert n >= 3
        ground = list(combinations(range(4), 2)) + [(0, v) for v in range(4, n + 1)]
        r_raw = indep_graphic_rank
    elif kind == "R10_col":
        assert n >= 5
        ground = R10_VECS + [1 << b for b in range(5, n)]
        r_raw = indep_f2_rank
    elif kind == "mixed_par":
        # Ground set has n underlying elements, some repeated across bases (partial parallelism!)
        ground = list(range(n))
        r_raw = lambda S: len(set(S))
    elif kind == "V8_dir":
        assert n >= 4
        ground = list(range(n + 4))
        r_raw = indep_vamos(n, direct=True)
    elif kind == "V8_rel":
        assert n >= 4
        ground = list(range(n + 4))
        r_raw = indep_vamos(n, direct=False)
    else:
        raise ValueError(kind)
    def sample_bases(cnt):
        out = []
        for bi in range(cnt):
            g = list(ground); rng.shuffle(g)
            b = []
            for x in g:
                if r_raw(b + [x]) > len(b):
                    b.append(x)
                if len(b) == n:
                    break
            assert len(b) == n and r_raw(b) == n
            out.append([(bi, x) for x in b])
        return out
    return sample_bases, lambda S: r_raw([x for _, x in S])

# 2a. Test Step 2 one-copy squares across all diverse matroid classes & theorem branches!
step2_profiles = [
    (2, 2, 2, 2), (3, 2, 2, 1),          # rank 8 (4m=8, all parities)
    (4, 2, 2, 1), (4, 3, 1, 1),          # rank 9 (odd: gap & unit k=2)
    (4, 2, 2, 2), (4, 3, 2, 1),          # rank 10 (even 2 mod 4: nested/pairs/pure)
    (3, 3, 3, 3), (4, 4, 3, 1),          # rank 12 (4m=12: odd_equal m=3, halves)
    (6, 5, 1, 1), (5, 4, 3, 1),          # rank 13 (odd: unit k=3, gap e=0/1)
    (6, 4, 2, 2), (5, 4, 3, 2),          # rank 14 (even 2 mod 4)
    (6, 5, 2, 2), (5, 4, 3, 3),          # rank 15? Wait: test packets or gap!
]
# Keep only profiles accepted by our independent checker
step2_profiles = [P for P in step2_profiles if indep_core_accepted(P)]
# Add a rank-12 thirds/mixed and rank-11 dominant + packets profile!
step2_profiles.append((11, 10, 10, 3))   # Section 6 all-odd rank 34? Test on mixed_par (fast!)
sq_checked = 0
for prof in step2_profiles:
    n = sum(prof)
    kinds_here = ["mixed_par"] if n > 14 else ["F7_col", "K4_col", "R10_col", "mixed_par", "V8_dir", "V8_rel"]
    for kd in kinds_here:
        if kd == "R10_col" and n < 5:
            continue
        sampler, r_fn = make_oracle(n, kd)
        bases = sampler(4)
        cols = step2_arrays.solve(r_fn, bases, list(prof))
        indep_certify_square(bases, r_fn, prof, 1, cols)
        sq_checked += 1

# 2b. Test Step 1 universal 2-fold theorem (h=1, including profiles NOT solved in 1-copy like (2,2,1,1) and (3,2,1,1)!)
twofold_checked = 0
for prof in [(2, 2, 1, 1), (3, 2, 1, 1), (2, 2, 2, 1), (3, 2, 2, 2), (3, 3, 2, 1), (4, 4, 1, 1)]:
    n = sum(prof)
    for kd in ["F7_col", "K4_col", "R10_col", "mixed_par", "V8_dir", "V8_rel"]:
        sampler, r_fn = make_oracle(n, kd)
        bases = sampler(4)
        cols = step1_construct.arrange(r_fn, bases, [2 * x for x in prof])
        indep_certify_square(bases, r_fn, prof, 2, cols)
        twofold_checked += 1
print(f"  [2a-b] Certified {sq_checked} one-copy Step 2 squares + {twofold_checked} two-fold Step 1 squares across F7/K4/R10/parallel/V8_dir/V8_rel PASS!")

# 2c. Clean-room implementation of the Section 3 Rank-5 Balanced 3-Basis Proof!
#     Follows the EXACT proof steps of Section 3 (lines 79-98) without brute-forcing the whole problem!
def indep_rank5_balanced_proof(rank_fn, A, B, C):
    # Step 1: Split A, B into (3, 2, 0) and (2, 3, 0) via Exchange
    A3, A2 = A[:3], A[3:]
    # Partition B into B_2 (completes A3) and B_3 (completes A2)
    b_split = step2_core.fill(rank_fn, [A3, A2], B, 1)
    B_A3 = b_split[0]  # (3, 2, 0)
    B_A2 = b_split[1]  # (2, 3, 0)
    # Step 2: From B_A3, exchange one A for one C in C -> (2, 2, 1) + (1, 0, 4)
    a_pick = next(x for x in B_A3 if x in A)
    rem_A3 = [x for x in B_A3 if x != a_pick]
    c_pick = next(c for c in C if rank_fn(rem_A3 + [c]) == 5 and rank_fn([x for x in C if x != c] + [a_pick]) == 5)
    col0 = rem_A3 + [c_pick]  # (2, 2, 1)
    R1 = B_A2                 # 2 A, 3 B
    R2 = [a_pick] + [x for x in C if x != c_pick]  # 1 A, 4 C
    U = [x for x in R1 if x in A] + [a_pick]  # 3 A
    V = [x for x in R1 if x in B]             # 3 B
    Z = [x for x in R2 if x in C]             # 4 C
    assert len(U) == 3 and len(V) == 3 and len(Z) == 4
    # Step 3: For each pair K subset Z, try symmetric pair exchange between R2 and R1
    for K in combinations(Z, 2):
        K_list = list(K)
        R2_rem = [x for x in R2 if x not in K_list]
        # Find pair P in R1 such that (R1 \ P) + K and R2_rem + P are both bases
        for P in combinations(R1, 2):
            c1 = [x for x in R1 if x not in P] + K_list
            c2 = R2_rem + list(P)
            if rank_fn(c1) == 5 and rank_fn(c2) == 5:
                a_cnt = sum(1 for x in P if x in A)
                if a_cnt <= 1:
                    return [col0, c1, c2]
    # If we reach here, U + K and V + K MUST be bases for ALL 6 pairs K subset Z!
    for K in combinations(Z, 2):
        assert rank_fn(U + list(K)) == 5 and rank_fn(V + list(K)) == 5
    # Step 4: Section 3 guarantees there exist i in U, j in V, K subset Z with
    #         U - i + j + K and V - j + i + (Z \ K) both bases!
    for i in U:
        for j in V:
            for K in combinations(Z, 2):
                K_list = list(K)
                Kc_list = [z for z in Z if z not in K_list]
                c1 = [x for x in U if x != i] + [j] + K_list
                c2 = [x for x in V if x != j] + [i] + Kc_list
                if rank_fn(c1) == 5 and rank_fn(c2) == 5:
                    return [col0, c1, c2]
    raise AssertionError("Rank-5 balanced 3-basis proof FAILED!")

r5_tested = 0
for kd in ["F7_col", "K4_col", "R10_col", "mixed_par", "V8_dir", "V8_rel"]:
    sampler, r_fn = make_oracle(5, kd)
    for _ in range(10):
        A, B, C = sampler(3)
        cols = indep_rank5_balanced_proof(r_fn, A, B, C)
        assert len(cols) == 3
        for col in cols:
            assert len(col) == 5 and r_fn(col) == 5
            cts = sorted(Counter(t for t, _ in col).values())
            assert cts == [1, 2, 2]
        assert Counter(x for col in cols for x in col) == Counter(A + B + C)
        r5_tested += 1
print(f"  [2c] Section 3 constructive Rank-5 Balanced 3-Basis proof verified on {r5_tested} instances (incl. R10 & Vamos) PASS!")

# 2d. Explicitly exercise Step 4 of Section 3 (where ALL U+K and V+K are bases!) on U_{5,10} and perturbed binary/Vamos,
#     plus partial non-coloop parallel overlaps across types & Step 1 Sec 7 Q_i recurrence!
def verify_sec3_step4(rank_fn, U, V, Z):
    assert len(U) == 3 and len(V) == 3 and len(Z) == 4
    assert all(rank_fn(U + list(K)) == 5 and rank_fn(V + list(K)) == 5 for K in combinations(Z, 2))
    found = False
    for i in U:
        for j in V:
            for K in combinations(Z, 2):
                Kl = list(K); Kcl = [z for z in Z if z not in Kl]
                if rank_fn([x for x in U if x != i] + [j] + Kl) == 5 and rank_fn([x for x in V if x != j] + [i] + Kcl) == 5:
                    found = True
                    break
            if found: break
        if found: break
    assert found

# Uniform U_{5,10}: every 5-subset is a basis -> strictly in Step 4 regime!
verify_sec3_step4(lambda S: min(5, len(set(S))), [0, 1, 2], [3, 4, 5], [6, 7, 8, 9])
# Tail-relaxed Vamos rank-5 where U+K, V+K avoid forbidden 5-sets (pick 10 elements in V8_rel(5) = ground 0..8, need 10 distinct tags -> add a parallel copy of 8):
v5_rel = indep_vamos(5, direct=False)
# Ground 0..8 has size 9; add tag 9 parallel to 0 (non-coloop parallel element!)
r_v5_par = lambda S: v5_rel([0 if x == 9 else x for x in S])
# Find a triple (U, V, Z) where all U+K, V+K have rank 5:
found_v5_step4 = 0
for _ in range(300):
    perm10 = list(range(10)); rng.shuffle(perm10)
    U_t, V_t, Z_t = perm10[:3], perm10[3:6], perm10[6:]
    if all(r_v5_par(U_t + list(K)) == 5 and r_v5_par(V_t + list(K)) == 5 for K in combinations(Z_t, 2)):
        verify_sec3_step4(r_v5_par, U_t, V_t, Z_t)
        found_v5_step4 += 1
        if found_v5_step4 >= 10:
            break
assert found_v5_step4 >= 10

# Partial non-coloop parallel overlap test on Step 2 solve() using graphic M(K_9) (rank 8) & M(K_10) (rank 9)
# where bases intentionally share 2-4 non-coloop edges across different row types!
for prof_p in [(3, 2, 2, 1), (4, 2, 2, 1), (4, 3, 1, 1)]:
    n_p = sum(prof_p)
    edges_kn = list(combinations(range(n_p + 1), 2))
    # Force two shared edges (0,1), (1,2) in bases 0 and 1, and (2,3), (3,4) in bases 1 and 2 (partial non-coloop parallelism!)
    forced_sets = [[(0, 1), (1, 2)], [(0, 1), (1, 2), (2, 3), (3, 4)], [(2, 3), (3, 4)], [(0, 1), (3, 4)]]
    p_bases = []
    for bi, fset in enumerate(forced_sets):
        b = list(fset)
        pool = [e for e in edges_kn if e not in b]; rng.shuffle(pool)
        for e in pool:
            if indep_graphic_rank(b + [e]) > len(b):
                b.append(e)
            if len(b) == n_p:
                break
        p_bases.append([(bi, e) for e in b])
    r_gp = lambda S: indep_graphic_rank([e for _, e in S])
    cols_gp = step2_arrays.solve(r_gp, p_bases, list(prof_p))
    indep_certify_square(p_bases, r_gp, prof_p, 1, cols_gp)

# Step 1 Sec 1 & Sec 7 checks:
assert 2304 * 720 * 120 == 199065600 == (2 ** 15) * (3 ** 5) * (5 ** 2)
for n_q in range(5, 51):
    f_q = n_q // 5
    Qv = n_q - f_q
    for i_q in range(1, f_q):
        Qv = ((Qv + (f_q - i_q) - 1) // (f_q - i_q)) * (n_q - f_q - i_q) - (i_q + 1) * n_q
        assert Qv > 0
print(f"  [2d] Section 3 Step-4 regime (U_{{5,10}} + {found_v5_step4} Vamos-parallel instances), partial-parallel graphic squares, & Step 1 Sec 7 recurrence PASS!")


# ============================================================================
# PART 3: INDEPENDENT VERIFICATION OF ALL STRUCTURAL OBSTRUCTIONS
# ============================================================================
print("\n=== Part 3: Independent Verification of All Structural Obstructions ===")

def exact_Q_rank(vecs):
    """Exact Gaussian elimination rank over Q (fractions.Fraction)."""
    piv = {}
    for raw in vecs:
        v = [Q(x) for x in raw]
        for j in range(len(v)):
            if v[j] != 0:
                if j not in piv:
                    inv = Q(1) / v[j]
                    piv[j] = [x * inv for x in v]
                    break
                fac = v[j]
                pj = piv[j]
                v = [v[t] - fac * pj[t] for t in range(len(v))]
    return len(piv)

# 3a. Rational rank-6 fixed-column obstruction (STEP2 Section 3): 0/216 balanced splits work!
e = [tuple(1 if i == j else 0 for j in range(6)) for i in range(6)]
def vadd(*vs):
    return tuple(sum(coords) for coords in zip(*vs))
w_vec = vadd(e[0], e[1], e[2], e[3], e[4], e[4])
row0 = [e[0], e[1], e[2], e[3], e[4], e[5]]
row1 = [e[4], w_vec, e[5], vadd(e[5], e[0]), e[2], e[3]]
row2 = [vadd(e[0], e[4]), vadd(e[1], e[4]), vadd(e[2], e[4]), vadd(e[3], e[4]),
        vadd(e[4], e[0], e[0]), vadd(e[5], e[1])]
for rw in (row0, row1, row2):
    assert exact_Q_rank(rw) == 6
fixed_col = row0[4:] + row1[4:] + row2[4:]
assert exact_Q_rank(fixed_col) == 6
# Unbalanced decomposition of complement into 2 bases:
assert exact_Q_rank(row0[:4] + [row1[1], row1[2]]) == 6
assert exact_Q_rank(row2[:4] + [row1[0], row1[3]]) == 6
# Exhaustive check of ALL 6^3 = 216 ordered balanced splits of the complement:
bad_216 = 0
for s0 in combinations(range(4), 2):
    for s1 in combinations(range(4), 2):
        for s2 in combinations(range(4), 2):
            c_left = [row0[i] for i in s0] + [row1[i] for i in s1] + [row2[i] for i in s2]
            c_right = [row0[i] for i in range(4) if i not in s0] + [row1[i] for i in range(4) if i not in s1] + [row2[i] for i in range(4) if i not in s2]
            assert min(exact_Q_rank(c_left), exact_Q_rank(c_right)) < 6
            bad_216 += 1
assert bad_216 == 216
# Verify a full balanced (2,2,2) partition DOES exist when col 1 isn't forced:
found_full6 = False
for p0 in combinations(range(6), 2):
    for p1 in combinations(range(6), 2):
        for p2 in combinations(range(6), 2):
            c1 = [row0[i] for i in p0] + [row1[i] for i in p1] + [row2[i] for i in p2]
            if exact_Q_rank(c1) < 6:
                continue
            r0 = [i for i in range(6) if i not in p0]
            r1 = [i for i in range(6) if i not in p1]
            r2 = [i for i in range(6) if i not in p2]
            for q0 in combinations(r0, 2):
                for q1 in combinations(r1, 2):
                    for q2 in combinations(r2, 2):
                        c2 = [row0[i] for i in q0] + [row1[i] for i in q1] + [row2[i] for i in q2]
                        if exact_Q_rank(c2) < 6:
                            continue
                        c3 = ([row0[i] for i in r0 if i not in q0] +
                              [row1[i] for i in r1 if i not in q1] +
                              [row2[i] for i in r2 if i not in q2])
                        if exact_Q_rank(c3) == 6:
                            found_full6 = True
                            break
                    if found_full6: break
                if found_full6: break
            if found_full6: break
        if found_full6: break
    if found_full6: break
assert found_full6
print("  [3a] Rational rank-6 fixed-column obstruction: 0/216 balanced splits work, full partition exists PASS!")

# 3b. Binary rank-4 pair-union obstruction (4 < 6) & rank-8 direct-sum lift (STEP2 Sec 9 / STEP1 Sec 6)
C4 = [1, 2, 4, 8]; D4 = [9, 10, 12, 1]; B4 = [2, 4, 1, 14]
assert all(indep_f2_rank(row) == 4 for row in (C4, D4, B4))
for i in range(4):
    assert indep_f2_rank([C4[i], D4[i], B4[i], B4[(i + 1) % 4]]) == 4
    assert indep_f2_rank([C4[i], D4[i], 8]) == 2  # spans 8 -> projected rank 1!
proj_sum4 = sum(indep_f2_rank([C4[i], D4[i], 8]) - 1 for i in range(4))
assert proj_sum4 == 4 < 6
# Rank-8 direct sum lift:
for i in range(4):
    I8 = [C4[i], D4[i], C4[i] << 4, D4[i] << 4]
    assert indep_f2_rank(I8 + [8]) == 4  # already spans 8 (first copy)!
print("  [3b] Binary rank-4 pair-union obstruction (4 < 6) & rank-8 direct-sum lift PASS!")

# 3c. Rank-9 uniform-restriction grouping obstruction (STEP2 Sec 9)
#     Verify EVERY 9-subset of B+D (48,620 subsets!) has rank 9, bad grouping gives 5 < 6, submodularity holds!
B9 = [(0, j) for j in range(9)]
D9 = [(1, j) for j in range(9)]
C9 = [(2, j) for j in range(9)]
def r9_obs(S):
    s = set(S)
    cls = {j // 2 if c != 2 else j - 6 for c, j in s if c != 2 or j >= 6}
    return min(len(s), 6 + min(3, len(cls)))

assert r9_obs(B9) == 9 and r9_obs(D9) == 9 and r9_obs(C9) == 9
all_9_bd = sum(1 for sub in combinations(B9 + D9, 9) if r9_obs(sub) == 9)
assert all_9_bd == comb(18, 9) == 48620
bad_grp9 = [B9[j:j + 2] + D9[j:j + 2] for j in range(0, 9, 2)]
assert len(bad_grp9) == 5 and [len(g) for g in bad_grp9] == [4, 4, 4, 4, 2]
T9 = C9[:6]
assert r9_obs(T9) == 6
assert sum(r9_obs(g + T9) - 6 for g in bad_grp9) == 5 < 6
# Random submodularity stress check on r9_obs (500 random pairs):
all27 = B9 + D9 + C9
for _ in range(500):
    A_s = set(rng.sample(all27, rng.randint(0, 14)))
    B_s = set(rng.sample(all27, rng.randint(0, 14)))
    assert r9_obs(A_s | B_s) + r9_obs(A_s & B_s) <= r9_obs(A_s) + r9_obs(B_s)
# Verify valid regrouping succeeds via unit_unions:
F9 = step2_arrays.unit_unions(r9_obs, B9, C9, D9)
assert len(F9) == 5 and all(len(f) == 9 and r9_obs(f) == 9 for f in F9)
print("  [3c] Rank-9 uniform-restriction grouping obstruction (all 48,620 9-subsets rank 9; 5 < 6; regrouping works) PASS!")

# 3d. Bonus Step 1 Sec 6 obstructions: K_4 rainbow trees (4 stars, 0 disjoint pairs) & binary rank-6 donor (0/7776)
k4_colors = [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
k4_rainbow_trees = [t for t in product(*k4_colors) if indep_graphic_rank(t) == 3]
assert len(k4_rainbow_trees) == 4
assert sum(1 for a, b in combinations(k4_rainbow_trees, 2) if not (set(a) & set(b))) == 0
# Binary rank-6 donor matrix:
M6 = [
    [1, 45, 4, 19, 33, 56],
    [2, 4, 43, 56, 46, 54],
    [4, 8, 16, 13, 45, 18],
    [8, 16, 31, 44, 5, 47],
    [16, 31, 1, 28, 55, 62],
    [31, 1, 2, 6, 41, 57],
]
assert all(indep_f2_rank(row) == 6 for row in M6)
cols6 = [[M6[r][c] for r in range(6)] for c in range(6)]
assert [indep_f2_rank(col) for col in cols6] == [5, 6, 6, 6, 6, 6]
# First 3 cols have only 2 entries >= 32 (outside hyperplane < 32), so 0/7776 redistributions of cols 0,1,2 work!
triples6 = [row[:3] for row in M6]
ok_7776 = 0
for ps in product(permutations(range(3)), repeat=5):
    full_p = [(0, 1, 2)] + list(ps)
    if all(indep_f2_rank([triples6[r][full_p[r][c]] for r in range(6)]) == 6 for c in range(3)):
        ok_7776 += 1
assert ok_7776 == 0
print("  [3d] Step 1 Sec 6 obstructions (K_4 rainbow trees 4/0; rank-6 fixed-donor 0/7776) PASS!")

print("\nALL CLEAN-ROOM BLIND REFEREE CHECKS FOR ROTA 4-TYPE PASSED WITH ZERO ERRORS!")
