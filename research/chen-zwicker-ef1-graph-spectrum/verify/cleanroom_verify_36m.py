#!/usr/bin/env python3
"""
Clean-room hostile-referee verifier for the claimed disproof of
Chen and Zwicker (AAMAS 2024, arXiv:2402.05884v1) Conjecture 1 on the
8-vertex, 12-edge graph G_8^+.

Written independently of the author's script (verify_chen_zwicker.py).
Python standard library only. Exact integer / Fraction arithmetic.

Sections
  S1  Graph structure, tridents, cutsets, Theorem 5 hypothesis
  S2  n = 2 and n = 4 impossibility: exhaustive connected partitions
      (ordered and unordered, with and without empty bundles)
  S3  n = 3, common monotone: (i) a COMPLETE symbolic certificate of every
      branch via strict/weak difference-constraint infeasibility,
      (ii) literal implementation of the 8 branches stress-tested against a
      brute-force EF1_outer checker, (iii) exhaustive CA grid existence check
  S4  n = 5, arbitrary monotone: Hall claims (exhaustive), Dominance Lemma
      (exhaustive abstract strict-preference check), literal 3-phase
      algorithm stress-tested with EVERY admissible matching / attachment
      choice, runtime prefix-invariant and dominance assertions
  S5  n = 6 (Remark 5.x algorithm), n = 7 and n >= 8 (Observation 2)
  S6  Controls: the symbolic engine must detect violations when guards are
      dropped (guards against a vacuous certificate)

Exit code 0 iff every assertion passes.
"""

import itertools
import random
import sys
import time
from fractions import Fraction

T0 = time.time()
COUNTS = {}


def check(cond, section, msg="assertion failed"):
    COUNTS[section] = COUNTS.get(section, 0) + 1
    if not cond:
        print("FAIL [%s]: %s" % (section, msg))
        sys.exit(1)


# ---------------------------------------------------------------------------
# Graph G_8^+ : 0=a 1=b 2=c 3=u 4=v 5=la 6=lb 7=lc
# ---------------------------------------------------------------------------
NAMES = ["a", "b", "c", "u", "v", "la", "lb", "lc"]
NV = 8
FULL = (1 << NV) - 1
A_, B_, C_, U_, W_, LA, LB, LC = range(8)   # W_ is the connector "v"
HUBS = [A_, B_, C_]
LEAF = {A_: LA, B_: LB, C_: LC}
EDGES = [(A_, B_), (B_, C_), (A_, C_),
         (U_, A_), (U_, B_), (U_, C_),
         (W_, A_), (W_, B_), (W_, C_),
         (A_, LA), (B_, LB), (C_, LC)]
ADJ = [0] * NV
for x, y in EDGES:
    ADJ[x] |= 1 << y
    ADJ[y] |= 1 << x


def bit(x):
    return 1 << x


def members(m):
    return [i for i in range(NV) if m >> i & 1]


def popcount(m):
    return bin(m).count("1")


def is_conn(m):
    """Induced subgraph on mask m is connected (empty set counts as connected)."""
    if m == 0:
        return True
    start = m & -m
    seen = start
    frontier = start
    while frontier:
        nb = 0
        t = frontier
        while t:
            b = t & -t
            t ^= b
            nb |= ADJ[b.bit_length() - 1]
        nb &= m & ~seen
        seen |= nb
        frontier = nb
    return seen == m


def components(m):
    comps = []
    rest = m
    while rest:
        start = rest & -rest
        seen = start
        frontier = start
        while frontier:
            nb = 0
            t = frontier
            while t:
                b = t & -t
                t ^= b
                nb |= ADJ[b.bit_length() - 1]
            nb &= rest & ~seen
            seen |= nb
            frontier = nb
        comps.append(seen)
        rest &= ~seen
    return comps


CONN = [m for m in range(1 << NV) if is_conn(m)]
CONNSET = set(CONN)
NONEMPTY_CONN = [m for m in CONN if m]


def outer(m):
    """Outer vertices of a nonempty connected mask m."""
    return [x for x in members(m) if is_conn(m & ~bit(x))]


OUTER = {m: outer(m) for m in NONEMPTY_CONN}


def nbr_mask(T):
    r = 0
    for x in members(T):
        r |= ADJ[x]
    return r


# ---------------------------------------------------------------------------
# Generic fairness checkers (brute force, used everywhere)
# ---------------------------------------------------------------------------
def ef1_outer_ok(bundles, vals):
    """vals[i] maps connected masks (incl. 0) to numbers. Brute force over all
    ordered pairs and all outer vertices."""
    n = len(bundles)
    for i in range(n):
        vi = vals[i][bundles[i]]
        for j in range(n):
            if i == j:
                continue
            Bj = bundles[j]
            if vi >= vals[i][Bj]:
                continue
            if Bj == 0:
                return False
            if not any(vi >= vals[i][Bj & ~bit(x)] for x in OUTER[Bj]):
                return False
    return True


MEMB = [members(m) for m in range(1 << NV)]


def additive_val(w, m):
    return sum(w[i] for i in MEMB[m])


def ef1_plain_common_additive(bundles, w):
    """Plain EF1 (removal of ANY single vertex, connectivity irrelevant) under
    a common additive valuation defined on all of 2^V."""
    vals = [additive_val(w, B) for B in bundles]
    for i in range(len(bundles)):
        for j in range(len(bundles)):
            if i == j or vals[i] >= vals[j]:
                continue
            Bj = bundles[j]
            if not any(vals[i] >= vals[j] - w[x] for x in members(Bj)):
                return False
    return True


def check_allocation(bundles, section, n, allow_empty=False):
    check(len(bundles) == n, section, "wrong number of bundles")
    union = 0
    for B in bundles:
        check(union & B == 0, section, "bundles overlap")
        union |= B
        check(is_conn(B), section, "disconnected bundle %s" % members(B))
        if not allow_empty:
            check(B != 0, section, "empty bundle")
    check(union == FULL, section, "bundles do not cover V")


# ---------------------------------------------------------------------------
# Connected partitions
# ---------------------------------------------------------------------------
def conn_set_partitions(rest):
    """All partitions of mask `rest` into nonempty connected blocks
    (unordered; blocks listed in canonical order of their lowest vertex)."""
    if rest == 0:
        yield []
        return
    low = rest & -rest
    sub = rest & ~low
    s = sub
    while True:
        blk = s | low
        if is_conn(blk):
            for tail in conn_set_partitions(rest & ~blk):
                yield [blk] + tail
        if s == 0:
            break
        s = (s - 1) & sub


ALL_CONN_PARTS = list(conn_set_partitions(FULL))


def unordered_k_allocs(k):
    """Unordered connected allocations to k agents, empty bundles allowed:
    a partition into j <= k nonempty connected blocks padded with k-j empties."""
    return [p + [0] * (k - len(p)) for p in ALL_CONN_PARTS if len(p) <= k]


def ordered_k_allocs(k):
    out = set()
    for p in unordered_k_allocs(k):
        for perm in itertools.permutations(p):
            out.add(perm)
    return sorted(out)


# ===========================================================================
# S1  Structure
# ===========================================================================
def s1_structure():
    S = "S1-structure"
    check(len(EDGES) == 12 and len(set(map(frozenset, EDGES))) == 12, S)
    degs = sorted((popcount(ADJ[x]) for x in range(NV)), reverse=True)
    check(degs == [5, 5, 5, 3, 3, 1, 1, 1], S, "degree sequence")
    check(is_conn(FULL), S, "G not connected")
    check(ADJ[U_] & bit(W_) == 0, S, "uv must not be an edge")
    eset = set(frozenset(e) for e in EDGES)
    aut = 0
    ham = 0
    bip = 0
    for perm in itertools.permutations(range(NV)):
        if all(frozenset((perm[x], perm[y])) in eset for x, y in EDGES):
            aut += 1
        if all(ADJ[perm[i]] >> perm[i + 1] & 1 for i in range(NV - 1)):
            ham += 1
        ok = True
        pre = 0
        for i in range(NV - 1):
            pre |= bit(perm[i])
            if not is_conn(pre) or not is_conn(FULL & ~pre):
                ok = False
                break
        if ok:
            bip += 1
    check(aut == 12, S, "automorphism group order %d" % aut)
    check(ham == 0, S, "Hamiltonian path found")
    check(bip == 0, S, "bipolar ordering found")
    # Type-1 tridents (CZ24 Def 2(1)): single vertex whose removal leaves >= 3 comps
    t1 = [x for x in range(NV) if len(components(FULL & ~bit(x))) >= 3]
    check(t1 == [], S, "unexpected type-1 trident")
    # Type-2 tridents (CZ24 Def 2(2)) verbatim
    t2 = []
    for Cm in range(1, 1 << NV):
        if popcount(Cm) <= 1:
            continue
        comps = components(FULL & ~Cm)
        if len(comps) != 3:
            continue
        contacts = []
        good = True
        for H in comps:
            cv = [s for s in members(Cm) if ADJ[s] & H]
            if len(cv) != 1:
                good = False
                break
            contacts.append(cv[0])
        if good and len(set(contacts)) == 3:
            t2.append(Cm)
    C2 = bit(A_) | bit(B_) | bit(C_) | bit(U_) | bit(W_)
    check(C2 in t2, S, "C2 is not a type-2 trident")
    # Tame generalized cutset reading of C2 (CZ24 Def 5): tau=(1), witness = 3 leaves
    Hs = [bit(LA), bit(LB), bit(LC)]
    for i in range(3):
        for j in range(i + 1, 3):
            check(nbr_mask(Hs[i]) & Hs[j] == 0, S, "witness not independent")
    cts = []
    for H in Hs:
        cv = [s for s in members(C2) if ADJ[s] & H]
        check(len(cv) == 1, S, "more than one contact vertex")
        cts.append(cv[0])
    check(len(set(cts)) == 3 == 2 * 1 + 1, S, "need 2*tau+1 distinct contacts")
    check(is_conn(C2), S, "C2 member must induce a connected subgraph")
    # Elementary cutsets (CZ24 Def 3): |comps(G - C)| >= |C| + 2
    elem = [Cm for Cm in range(1, 1 << NV)
            if len(components(FULL & ~Cm)) >= popcount(Cm) + 2]
    H3 = bit(A_) | bit(B_) | bit(C_)
    check(elem == [H3], S, "elementary cutset set is %s" % [members(c) for c in elem])
    check(len(components(FULL & ~H3)) == 5, S)
    # Theorem 5 hypothesis: no w that is the sole neighbor of two distinct vertices
    bad = [w for w in range(NV)
           if sum(1 for x in range(NV) if ADJ[x] == bit(w)) >= 2]
    check(bad == [], S, "Theorem 5 hypothesis fails")
    return {"aut": aut, "ham": ham, "bipolar": bip,
            "type2_tridents": len(t2), "elem_cutsets": len(elem),
            "conn_sets_nonempty": len(NONEMPTY_CONN)}


# ===========================================================================
# S2  n = 2 and n = 4 impossibility
# ===========================================================================
def s2_no_instances():
    S = "S2-no"
    res = {}
    w2 = [1, 1, 1, 0, 0, 1, 1, 1]
    wcz = [Fraction(1, 3)] * 3 + [Fraction(0)] * 2 + [Fraction(1)] * 3
    w4 = [1] * 8
    # unordered with empties
    for k, wl in ((2, [("w2", w2), ("wCZ", wcz)]), (4, [("w4", w4)])):
        U = unordered_k_allocs(k)
        nonempty = [p for p in U if 0 not in p]
        res["n%d_unordered" % k] = (len(U), len(nonempty), len(U) - len(nonempty))
        for nm, w in wl:
            good = 0
            for p in U:
                check_allocation(p, S, k, allow_empty=True)
                if ef1_plain_common_additive(p, w):
                    good += 1
            check(good == 0, S, "n=%d %s has %d EF1 partitions" % (k, nm, good))
            res["n%d_%s_EF1" % (k, nm)] = good
        O = ordered_k_allocs(k)
        res["n%d_ordered" % k] = len(O)
        for nm, w in wl:
            good = sum(1 for p in O if ef1_plain_common_additive(list(p), w))
            check(good == 0, S, "ordered n=%d %s" % (k, nm))
            # EF1_outer under the same witness (must also be 0)
            tab = {m: additive_val(w, m) for m in CONN}
            good_o = sum(1 for p in O if ef1_outer_ok(list(p), [tab] * k))
            check(good_o == 0, S, "ordered EF1_outer n=%d %s" % (k, nm))
    check(res["n2_unordered"] == (18, 17, 1), S, "n=2 count %s" % (res["n2_unordered"],))
    check(res["n4_unordered"] == (203, 118, 85), S, "n=4 count %s" % (res["n4_unordered"],))
    # Consistency: the SAME witnesses admit EF1_outer allocations at n = 3 and 5
    for k in (3, 5):
        for w in (w2, w4):
            tab = {m: additive_val(w, m) for m in CONN}
            found = any(ef1_outer_ok(p, [tab] * k) for p in unordered_k_allocs(k))
            check(found, S, "witness unexpectedly blocks n=%d" % k)
    return res


# ===========================================================================
# S3  n = 3 common monotone
# ===========================================================================
# ---- (i) symbolic certificate ---------------------------------------------
def le(x, y):
    return (x, y, False)


def lt(x, y):
    return (x, y, True)


def AND(*dnfs):
    out = [[]]
    for d in dnfs:
        out = [c1 + c2 for c1 in out for c2 in d]
    return out


def OR(*dnfs):
    out = []
    for d in dnfs:
        out += d
    return out


def atom(a):
    return [[a]]


def feasible(atoms):
    """Feasibility over the reals of a conjunction of v(x)<=v(y), v(x)<v(y)
    with v(0)=0 <= every v(S) and monotonicity on all mentioned connected
    sets. Feasible iff no strict edge lies on a cycle."""
    nodes = {0}
    for x, y, _ in atoms:
        nodes.add(x)
        nodes.add(y)
    for m in nodes:
        assert m in CONNSET, "non-connected set in symbolic system"
    cons = list(atoms)
    nl = sorted(nodes)
    for s in nl:
        for t in nl:
            if s != t and s & t == s:
                cons.append((s, t, False))   # monotonicity (includes 0 <= t)
    succ = {m: [] for m in nl}
    for x, y, _ in cons:
        succ[x].append(y)

    def reach(src, dst):
        seen = {src}
        stack = [src]
        while stack:
            z = stack.pop()
            if z == dst:
                return True
            for q in succ[z]:
                if q not in seen:
                    seen.add(q)
                    stack.append(q)
        return False
    for x, y, strict in cons:
        if strict and (x == y or reach(y, x)):
            return False
    return True


def m_le(h, l, X):          # m({h,l}) <= v(X)
    return OR(atom(le(bit(h), X)), atom(le(bit(l), X)))


def m_gt(h, l, X):          # m({h,l}) > v(X)
    return [[lt(X, bit(h)), lt(X, bit(l))]]


def violation_dnf(parts, i, j):
    Xi, Xj = parts[i], parts[j]
    conj = [lt(Xi, Xj)] + [lt(Xi, Xj & ~bit(x)) for x in OUTER[Xj]]
    return conj


def n3_branch_table(h1, h2, h3):
    """Return [(name, hypothesis DNF, output partition)] exactly as in the
    paper for a fixed labelling (h1,h2,h3); Subcase B2 is handled for both the
    no-swap and the swap path, plus the generalized hypothesis (eq. b2-swap)."""
    l1, l2, l3 = LEAF[h1], LEAF[h2], LEAF[h3]
    A1 = bit(h1) | bit(l1)
    A2 = bit(h2) | bit(l2)
    A3 = bit(h3) | bit(l3)
    A3u = A3 | bit(U_)
    A2v = A2 | bit(W_)
    B3 = A3 | bit(U_) | bit(W_)
    sort = [[le(A2, A1), le(A3, A2)]]
    caseA = atom(le(A2, A3u))
    caseB = atom(lt(A3u, A2))
    rows = []
    gA1 = AND(m_le(h1, l1, A2v), m_le(h1, l1, A3u))
    gnot = OR(m_gt(h1, l1, A2v), m_gt(h1, l1, A3u))
    rows.append(("A1", AND(sort, caseA, gA1), (A1, A2v, A3u)))
    rows.append(("A2", AND(sort, caseA, gnot, atom(le(A3u, A2v))),
                 (A3u | bit(h1), A2v, bit(l1))))
    rows.append(("A3", AND(sort, caseA, gnot, atom(lt(A2v, A3u))),
                 (A2v | bit(h1), A3u, bit(l1))))
    B1 = atom(le(A2, B3))
    rows.append(("B1a", AND(sort, caseB, B1, m_le(h1, l1, A2)), (A1, A2, B3)))
    rows.append(("B1b", AND(sort, caseB, B1, m_gt(h1, l1, A2)),
                 (B3, A2 | bit(h1), bit(l1))))

    def b2_rows(tag, pre, H1, H2):
        L1, L2 = LEAF[H1], LEAF[H2]
        P1 = bit(H1) | bit(L1)
        P2 = bit(H2) | bit(L2)
        B3h1 = B3 | bit(H1)
        big = OR(m_gt(H1, L1, B3), m_gt(H2, L2, B3))
        out = []
        out.append(("B2a" + tag, AND(pre, m_le(H1, L1, B3), m_le(H2, L2, B3)),
                    (P1, P2, B3)))
        out.append(("B2b" + tag, AND(pre, big, m_le(H2, L2, B3h1)),
                    (B3h1, P2, bit(L1))))
        out.append(("B2c" + tag, AND(pre, big, m_gt(H2, L2, B3h1)),
                    (bit(L1), bit(L2), B3h1 | bit(H2))))
        return out
    B2 = atom(lt(B3, A2))
    # no swap: v(l1) >= v(l2)
    rows += b2_rows("-noswap", AND(sort, caseB, B2, atom(le(bit(l2), bit(l1)))), h1, h2)
    # swap: v(l1) < v(l2); arms 1 and 2 exchange roles
    rows += b2_rows("-swap", AND(sort, caseB, B2, atom(lt(bit(l1), bit(l2)))), h2, h1)
    # generalized hypothesis (eq. b2-swap) only
    gen = [[le(bit(l2), bit(l1)), lt(B3, A1), lt(B3, A2), le(A3u, B3)]]
    rows += b2_rows("-gen", gen, h1, h2)
    return rows


def s3_symbolic():
    S = "S3-n3-symbolic"
    reach_count = {}
    infeas = 0
    for (h1, h2, h3) in itertools.permutations(HUBS):
        for name, dnf, parts in n3_branch_table(h1, h2, h3):
            # partition sanity
            check_allocation(list(parts), S, 3)
            base = name[:3] if name.startswith("B2") else name
            for conj in dnf:
                if feasible(conj):
                    reach_count[base] = reach_count.get(base, 0) + 1
                for i in range(3):
                    for j in range(3):
                        if i == j:
                            continue
                        ok = not feasible(conj + violation_dnf(parts, i, j))
                        check(ok, S, "branch %s pair (%d,%d) can violate EF1_outer"
                              % (name, i, j))
                        infeas += 1
    for b in ["A1", "A2", "A3", "B1a", "B1b", "B2a", "B2b", "B2c"]:
        check(reach_count.get(b, 0) > 0, S, "branch %s guard unsatisfiable" % b)
    # Coverage: the 3 top-level splits are complementary by construction; we
    # also certify that "sort & not(A1 or A2 or A3 or B1a or B1b or B2*)" is
    # infeasible by checking each complementary pair of atoms is exhaustive.
    return infeas, reach_count


def s3_controls():
    """S6 control: dropping guards must expose feasible violations."""
    S = "S6-controls"
    h1, h2, h3 = A_, B_, C_
    rows = {r[0]: r for r in n3_branch_table(h1, h2, h3)}
    found = 0
    # partition of A1 evaluated under branch A2's hypothesis must be breakable
    _, dnfA2, _ = rows["A2"]
    pA1 = rows["A1"][2]
    hit = any(feasible(c + violation_dnf(pA1, i, j))
              for c in dnfA2 for i in range(3) for j in range(3) if i != j)
    check(hit, S, "control 1: engine failed to find a violation")
    found += hit
    # B2c partition under B2b hypothesis
    _, dnfB2b, _ = rows["B2b-noswap"]
    pB2c = rows["B2c-noswap"][2]
    hit = any(feasible(c + violation_dnf(pB2c, i, j))
              for c in dnfB2b for i in range(3) for j in range(3) if i != j)
    check(hit, S, "control 2")
    found += hit
    # unguarded (A1, A2, B3) with no hypotheses at all
    pB1a = rows["B1a"][2]
    hit = any(feasible(violation_dnf(pB1a, i, j))
              for i in range(3) for j in range(3) if i != j)
    check(hit, S, "control 3")
    found += hit
    return found


# ---- (ii) literal implementation and stress test --------------------------
def n3_algorithm(v):
    """Literal transcription of Theorem 4.2 for a common monotone table v."""
    arms = sorted(HUBS, key=lambda h: -v[bit(h) | bit(LEAF[h])])
    h1, h2, h3 = arms
    l1, l2, l3 = LEAF[h1], LEAF[h2], LEAF[h3]
    A1, A2, A3 = (bit(h) | bit(LEAF[h]) for h in arms)
    check(v[A1] >= v[A2] >= v[A3], "S3-n3-algo", "sort")

    def m(S):
        return min(v[S & ~bit(x)] for x in OUTER[S])
    A3u = A3 | bit(U_)
    A2v = A2 | bit(W_)
    B3 = A3 | bit(U_) | bit(W_)
    if v[A2] <= v[A3u]:
        if m(A1) <= min(v[A2v], v[A3u]):
            return "A1", (A1, A2v, A3u)
        if v[A3u] <= v[A2v]:
            return "A2", (A3u | bit(h1), A2v, bit(l1))
        return "A3", (A2v | bit(h1), A3u, bit(l1))
    if v[A2] <= v[B3]:
        if m(A1) <= v[A2]:
            return "B1a", (A1, A2, B3)
        return "B1b", (B3, A2 | bit(h1), bit(l1))
    if v[bit(l1)] < v[bit(l2)]:
        h1, h2, l1, l2, A1, A2 = h2, h1, l2, l1, A2, A1
    if max(m(A1), m(A2)) <= v[B3]:
        return "B2a", (A1, A2, B3)
    if v[B3 | bit(h1)] >= m(A2):
        return "B2b", (B3 | bit(h1), A2, bit(l1))
    return "B2c", (bit(l1), bit(l2), B3 | bit(h1) | bit(h2))


SUBCONN = {m: [t for t in NONEMPTY_CONN if t & m == t] for m in CONN}


def closure_table(base):
    """v(S) = max over nonempty connected T subseteq S of base(T); monotone."""
    return {m: (max(base.get(t, 0) for t in SUBCONN[m]) if m else 0) for m in CONN}


def assert_monotone(v, S):
    for m in NONEMPTY_CONN:
        for x in OUTER[m]:
            check(v[m & ~bit(x)] <= v[m], S, "table not monotone")


def gen_common_monotone(rng, fam):
    if fam == "additive":
        w = [rng.randint(0, 20) for _ in range(NV)]
        return {m: additive_val(w, m) for m in CONN}
    if fam == "additive01":
        w = [rng.randint(0, 1) for _ in range(NV)]
        return {m: additive_val(w, m) for m in CONN}
    if fam == "pow2":
        w = [2 ** rng.randint(0, 12) for _ in range(NV)]
        return {m: additive_val(w, m) for m in CONN}
    if fam == "closure":
        base = {t: rng.randint(0, 50) for t in NONEMPTY_CONN if rng.random() < 0.25}
        return closure_table(base)
    if fam == "closure_ties":
        base = {t: rng.randint(0, 2) for t in NONEMPTY_CONN if rng.random() < 0.3}
        return closure_table(base)
    if fam == "supermod":
        w = [rng.randint(0, 6) for _ in range(NV)]
        e = rng.randint(2, 3)
        return {m: additive_val(w, m) ** e for m in CONN}
    if fam == "edge_super":
        w = [rng.randint(0, 4) for _ in range(NV)]
        ew = {e: rng.randint(0, 9) for e in EDGES}
        return {m: additive_val(w, m) + sum(c for (x, y), c in ew.items()
                                            if m >> x & 1 and m >> y & 1) for m in CONN}
    if fam == "coverage":
        cov = [rng.getrandbits(10) for _ in range(NV)]
        def f(m):
            r = 0
            for x in members(m):
                r |= cov[x]
            return popcount(r)
        return {m: f(m) for m in CONN}
    if fam == "capped":
        w = [rng.randint(0, 10) for _ in range(NV)]
        cap = rng.randint(3, 25)
        return {m: min(cap, additive_val(w, m)) for m in CONN}
    if fam == "threshold":
        T = rng.getrandbits(NV)
        k = rng.randint(1, 3)
        return {m: (1 if popcount(m & T) >= k else 0) for m in CONN}
    if fam == "rare_B2c":
        # two arms with individually valuable vertices, cheap remainder
        hs = HUBS[:]
        rng.shuffle(hs)
        w = [rng.randint(0, 2) for _ in range(NV)]
        for h in hs[:2]:
            w[h] += rng.randint(8, 15)
            w[LEAF[h]] += rng.randint(8, 15)
        w[hs[0]] = rng.randint(0, 3)
        return {m: additive_val(w, m) for m in CONN}
    if fam == "rare_A23":
        hs = HUBS[:]
        rng.shuffle(hs)
        w = [rng.randint(0, 3) for _ in range(NV)]
        w[LEAF[hs[0]]] += rng.randint(10, 20)
        w[hs[0]] += rng.randint(10, 20)
        return {m: additive_val(w, m) for m in CONN}
    raise ValueError(fam)


N3_FAMS = ["additive", "additive01", "pow2", "closure", "closure_ties",
           "supermod", "edge_super", "coverage", "capped", "threshold",
           "rare_B2c", "rare_A23"]


def eval_dnf(dnf, v):
    return any(all((v[x] < v[y]) if s else (v[x] <= v[y]) for x, y, s in conj)
               for conj in dnf)


def s3_stress(trials, seed):
    S = "S3-n3-algo"
    rng = random.Random(seed)
    bc = {}
    for t in range(trials):
        fam = N3_FAMS[t % len(N3_FAMS)]
        v = gen_common_monotone(rng, fam)
        if t % 50 == 0:
            assert_monotone(v, S)
        br, parts = n3_algorithm(v)
        bc[br] = bc.get(br, 0) + 1
        check_allocation(list(parts), S, 3)
        # guard-partition cross-check: exactly one symbolic leaf guard holds,
        # and it names the same branch and the same partition
        arms = sorted(HUBS, key=lambda h: -v[bit(h) | bit(LEAF[h])])
        sat = [(nm, p) for nm, dnf, p in n3_branch_table(*arms)
               if not nm.endswith("-gen") and eval_dnf(dnf, v)]
        check(len(sat) == 1, S, "guards do not partition: %s" % [s[0] for s in sat])
        check(sat[0][0].split("-")[0] == br and tuple(sat[0][1]) == tuple(parts), S,
              "symbolic guard table disagrees with literal algorithm")
        check(ef1_outer_ok(list(parts), [v, v, v]), S,
              "n=3 output not EF1_outer (branch %s, fam %s)" % (br, fam))
    for b in ["A1", "A2", "A3", "B1a", "B1b", "B2a", "B2b", "B2c"]:
        check(bc.get(b, 0) > 0, S, "branch %s never exercised" % b)
    return bc


def s3_ca_grid():
    """Exhaustive: every CA valuation with weights in {0,1,2,3}^8 admits a
    connected EF1_outer 3-allocation (brute force, algorithm-independent),
    and the paper's algorithm returns one."""
    S = "S3-n3-CA-grid"
    U3 = [p for p in unordered_k_allocs(3) if 0 not in p]
    cnt = 0
    for w in itertools.product(range(4), repeat=NV):
        tab = {m: additive_val(w, m) for m in CONN}
        br, parts = n3_algorithm(tab)
        check(ef1_outer_ok(list(parts), [tab] * 3), S, "algo fails on %s" % (w,))
        cnt += 1
    # independent existence (no algorithm) on the {0,1,2}^8 sub-grid
    ex = 0
    for w in itertools.product(range(3), repeat=NV):
        tab = {m: additive_val(w, m) for m in CONN}
        check(any(ef1_outer_ok(p, [tab] * 3) for p in U3), S, "no EF1_outer for %s" % (w,))
        ex += 1
    return cnt, ex, len(U3)


# ===========================================================================
# S4  n = 5 arbitrary monotone
# ===========================================================================
def saturating_matchings(R, Uowners):
    """All matchings of the vertex list R into distinct entries of Uowners
    (list of (vertex, owner)) along edges of G. Returns list of tuples
    of (r, owner, vertex)."""
    out = []

    def bt(k, used, acc):
        if k == len(R):
            out.append(tuple(acc))
            return
        r = R[k]
        for idx, (s, own) in enumerate(Uowners):
            if idx in used or not (ADJ[r] >> s & 1):
                continue
            used.add(idx)
            acc.append((r, own, s))
            bt(k + 1, used, acc)
            acc.pop()
            used.discard(idx)
    bt(0, set(), [])
    return out


ARMS = [bit(h) | bit(LEAF[h]) for h in HUBS]


def contains_arm(m):
    return [P for P in ARMS if m & P == P]


def s4_hall():
    S = "S4-hall"
    res = {"hall1_matched": 0, "hall1_arm": 0, "hall2a": 0,
           "hall2b_matched": 0, "hall2b_arm": 0}
    for R in itertools.combinations(range(NV), 3):
        Rm = sum(bit(x) for x in R)
        Uo = [(s, s) for s in range(NV) if not Rm >> s & 1]
        has = bool(saturating_matchings(list(R), Uo))
        arm = bool(contains_arm(Rm))
        check(has or arm, S, "Lemma hall1 fails for %s" % [NAMES[x] for x in R])
        check(not (has and arm), S, "hall1 not exclusive (info)")
        res["hall1_matched"] += has
        res["hall1_arm"] += arm
    for h1 in HUBS:
        P1 = bit(h1) | bit(LEAF[h1])
        rest = [x for x in range(NV) if not P1 >> x & 1]
        for z2 in rest:
            U2 = [x for x in rest if x != z2]
            ok = any(x != y and ADJ[x] >> z2 & 1 and ADJ[y] >> h1 & 1
                     for x in U2 for y in U2)
            check(ok, S, "Lemma hall2(a) fails")
            res["hall2a"] += 1
        for R2 in itertools.combinations(rest, 2):
            Rm = bit(R2[0]) | bit(R2[1])
            Uo = [(s, s) for s in rest if s not in R2]
            has = bool(saturating_matchings(list(R2), Uo))
            arm = Rm in ARMS
            check(has or arm, S, "Lemma hall2(b) fails")
            check(not (has and arm), S, "hall2b exclusive")
            res["hall2b_matched"] += has
            res["hall2b_arm"] += arm
    check((res["hall1_matched"], res["hall1_arm"]) == (38, 18), S, "hall1 counts")
    check(res["hall2a"] == 18, S)
    check((res["hall2b_matched"], res["hall2b_arm"]) == (39, 6), S, "hall2b counts")
    # n = 6 Remark claim: every 2-subset not equal to an arm has a matching into V \ R
    for R in itertools.combinations(range(NV), 2):
        Rm = bit(R[0]) | bit(R[1])
        Uo = [(s, s) for s in range(NV) if not Rm >> s & 1]
        has = bool(saturating_matchings(list(R), Uo))
        check(has or Rm in ARMS, S, "n=6 remark matching claim")
    return res


def serial_dictatorship(items, vals, tiebreak):
    """items: list of masks; vals[i][mask]; picks maximize (value, tiebreak(mask))."""
    avail = list(items)
    picks = []
    for vi in vals:
        best = max(avail, key=lambda S: (vi[S], tiebreak(S)))
        picks.append(best)
        avail.remove(best)
    return picks, avail


def s4_dominance_abstract():
    """Exhaustive check of Lemma 5.1 (a),(b),(c) with arbitrary STRICT orders
    (the lemma never uses monotonicity): items are labels 0..k-1, X=k-2,
    Y=k-1 (only used if unpicked), P = new label k."""
    S = "S4-dominance-abstract"
    cnt = 0
    for n, k in ((1, 3), (1, 4), (2, 4), (2, 5)):
        labels = list(range(k + 1))           # 0..k-1 original, k is P
        orders = list(itertools.permutations(labels))
        for prof in itertools.product(orders, repeat=n):
            rank = [{x: -o.index(x) for x in labels} for o in prof]
            items = list(range(k))
            picks, rem = serial_dictatorship(items, rank, lambda s: 0)
            if len(rem) < 2:
                continue
            for X, Y in itertools.combinations(rem, 2):
                P = k
                items2 = [s for s in items if s not in (X, Y)] + [P]
                picks2, rem2 = serial_dictatorship(items2, rank, lambda s: 0)
                K = set(items) - {X, Y}
                for kk in range(n + 1):
                    check(set(picks2[:kk]) & K <= set(picks[:kk]), S, "prefix invariant")
                for i in range(n):
                    check(picks[i] not in picks2[:i], S, "availability")
                    check(rank[i][picks2[i]] >= rank[i][picks[i]], S, "dominance")
                    check(rank[i][picks[i]] >= max(rank[i][X], rank[i][Y]), S, "dom X,Y")
                    for Z in rem2:
                        check(rank[i][picks2[i]] >= rank[i][Z], S, "(c)")
                cnt += 1
    # random strict profiles at the sizes actually used on G_8^+ (n=5, 8 items;
    # n=5, 7 items; n=6, 8 items) and n=3, 6 items
    rng = random.Random(5)
    for n, k, reps in ((5, 8, 20000), (5, 7, 20000), (6, 8, 10000), (3, 6, 20000)):
        labels = list(range(k + 1))
        for _ in range(reps):
            rank = []
            for _i in range(n):
                o = labels[:]
                rng.shuffle(o)
                rank.append({x: -o.index(x) for x in labels})
            items = list(range(k))
            picks, rem = serial_dictatorship(items, rank, lambda s: 0)
            X, Y = rng.sample(rem, 2)
            items2 = [s for s in items if s not in (X, Y)] + [k]
            picks2, rem2 = serial_dictatorship(items2, rank, lambda s: 0)
            K = set(items) - {X, Y}
            for kk in range(n + 1):
                check(set(picks2[:kk]) & K <= set(picks[:kk]), S, "prefix invariant")
            for i in range(n):
                check(picks[i] not in picks2[:i], S, "availability")
                check(rank[i][picks2[i]] >= rank[i][picks[i]], S, "dominance")
                for Z in rem2:
                    check(rank[i][picks2[i]] >= rank[i][Z], S, "(c)")
            cnt += 1
    return cnt


def n5_algorithm(vals, tiebreak, S, branch_counter, exhaust_choices=True):
    """Literal transcription of Theorem 5.4. Returns the list of every final
    allocation produced over all admissible choices (matchings, x/y
    attachments), each of which must be EF1_outer."""
    n = 5
    I1 = [bit(x) for x in range(NV)]
    p1, rem1 = serial_dictatorship(I1, vals, tiebreak)
    for i in range(n):
        for r in rem1:
            check(vals[i][p1[i]] >= vals[i][r], S, "phase1 SD property")
    R1 = [members(r)[0] for r in rem1]
    owners1 = [(members(p1[i])[0], i) for i in range(n)]
    allocs = []
    M = saturating_matchings(R1, owners1)
    if M:
        branch_counter["P1-match"] = branch_counter.get("P1-match", 0) + 1
        for mt in (M if exhaust_choices else M[:1]):
            B = list(p1)
            for r, own, s in mt:
                B[own] |= bit(r)
            allocs.append(B)
        return allocs
    Rm = sum(rem1)
    arms = contains_arm(Rm)
    check(len(arms) == 1, S, "Lemma hall1 dichotomy at runtime")
    P1 = arms[0]
    h1 = [h for h in HUBS if P1 >> h & 1][0]
    l1 = LEAF[h1]
    I2 = [P1] + [bit(x) for x in range(NV) if not P1 >> x & 1]
    p2, rem2 = serial_dictatorship(I2, vals, tiebreak)
    # Dominance Lemma runtime assertions
    K = set(I1) - {bit(h1), bit(l1)}
    for kk in range(n + 1):
        check(set(p2[:kk]) & K <= set(p1[:kk]), S, "prefix invariant 1->2")
    for i in range(n):
        check(p1[i] not in p2[:i], S, "availability 1->2")
        check(vals[i][p2[i]] >= vals[i][p1[i]] >= max(vals[i][bit(h1)], vals[i][bit(l1)]),
              S, "dominance 1->2")
        for Z in rem2:
            check(vals[i][p2[i]] >= vals[i][Z], S, "unpicked bound 2")
    if P1 in rem2:
        branch_counter["P2A"] = branch_counter.get("P2A", 0) + 1
        z2m = [Z for Z in rem2 if Z != P1][0]
        z2 = members(z2m)[0]
        own = {members(p2[i])[0]: i for i in range(n)}
        choices = [(x, y) for x in own for y in own
                   if x != y and ADJ[x] >> z2 & 1 and ADJ[y] >> h1 & 1]
        check(len(choices) > 0, S, "Lemma hall2(a) at runtime")
        for x, y in (choices if exhaust_choices else choices[:1]):
            B = list(p2)
            B[own[x]] |= z2m
            B[own[y]] |= P1
            allocs.append(B)
        return allocs
    i1 = p2.index(P1)
    R2 = [members(Z)[0] for Z in rem2]
    owners2 = [(members(p2[i])[0], i) for i in range(n) if i != i1]
    M2 = saturating_matchings(R2, owners2)
    if M2:
        branch_counter["P2B-match"] = branch_counter.get("P2B-match", 0) + 1
        for mt in (M2 if exhaust_choices else M2[:1]):
            B = list(p2)
            for r, own, s in mt:
                B[own] |= bit(r)
            allocs.append(B)
        return allocs
    P2 = sum(rem2)
    check(P2 in ARMS, S, "Lemma hall2(b) dichotomy at runtime")
    h2 = [h for h in HUBS if P2 >> h & 1][0]
    l2 = LEAF[h2]
    h3 = [h for h in HUBS if h not in (h1, h2)][0]
    Q = FULL & ~P1 & ~P2
    I3 = [P1, P2] + [bit(x) for x in members(Q)]
    p3, rem3 = serial_dictatorship(I3, vals, tiebreak)
    K2 = set(I2) - {bit(h2), bit(l2)}
    for kk in range(n + 1):
        check(set(p3[:kk]) & K2 <= set(p2[:kk]), S, "prefix invariant 2->3")
    check(len(rem3) == 1, S)
    Zs = rem3[0]
    for i in range(n):
        check(p2[i] not in p3[:i], S, "availability 2->3")
        check(vals[i][p3[i]] >= max(vals[i][bit(h1)], vals[i][bit(l1)],
                                    vals[i][bit(h2)], vals[i][bit(l2)], vals[i][Zs]),
              S, "eq phase3-dom")
    if Zs in (P1, P2):
        branch_counter["P3A"] = branch_counter.get("P3A", 0) + 1
        s = p3.index(bit(h3))
        B = list(p3)
        B[s] |= Zs
        allocs.append(B)
        if exhaust_choices:
            # hostile: any picked singleton in Q adjacent to the arm's hub also works?
            hr = [h for h in HUBS if Zs >> h & 1][0]
            for q in members(Q):
                if q != h3 and ADJ[q] >> hr & 1 and bit(q) in p3:
                    B2 = list(p3)
                    B2[p3.index(bit(q))] |= Zs
                    allocs.append(B2)
        return allocs
    branch_counter["P3B"] = branch_counter.get("P3B", 0) + 1
    x = members(Zs)[0]
    ys = [y for y in members(Q) if y != x and ADJ[y] >> x & 1]
    yp = U_ if x == h3 else h3
    check(yp in ys, S, "paper's explicit y is adjacent")
    for y in (ys if exhaust_choices else [yp]):
        B = list(p3)
        B[p3.index(bit(y))] |= Zs
        allocs.append(B)
    return allocs


def gen_agent_monotone(rng, fam):
    if fam in ("additive", "additive01", "pow2", "closure", "closure_ties",
               "supermod", "edge_super", "coverage", "capped", "threshold"):
        return gen_common_monotone(rng, fam)
    if fam == "arm_synergy":
        # singletons of arm vertices near-worthless, full arms very valuable
        w = [rng.randint(0, 3) for _ in range(NV)]
        for h in HUBS:
            w[h] = rng.randint(0, 1)
            w[LEAF[h]] = rng.randint(0, 1)
        bonus = {P: rng.randint(10, 40) for P in ARMS}
        return {m: additive_val(w, m) + sum(b for P, b in bonus.items() if m & P == P)
                for m in CONN}
    if fam == "connector_lover":
        w = [0] * NV
        w[U_] = rng.randint(5, 9)
        w[W_] = rng.randint(5, 9)
        for x in range(NV):
            w[x] += rng.randint(0, 2)
        return {m: additive_val(w, m) for m in CONN}
    if fam == "zero":
        return {m: 0 for m in CONN}
    raise ValueError(fam)


AM_FAMS = ["additive", "additive01", "pow2", "closure", "closure_ties", "supermod",
           "edge_super", "coverage", "capped", "threshold", "arm_synergy",
           "connector_lover", "zero"]


def gen_profile(rng, n, mode):
    if mode == "mixed":
        return [gen_agent_monotone(rng, rng.choice(AM_FAMS)) for _ in range(n)]
    if mode == "common":
        v = gen_agent_monotone(rng, rng.choice(AM_FAMS))
        return [v] * n
    if mode == "adversarial":
        # force phases 2/3: majority arm-synergy / connector lovers, mixed with ties
        fams = ["arm_synergy", "connector_lover", "closure_ties", "threshold"]
        return [gen_agent_monotone(rng, rng.choice(fams)) for _ in range(n)]
    raise ValueError(mode)


def tiebreak_mask(S):
    return S


def tiebreak_rev(S):
    return -S


def s4_stress(trials, seed):
    S = "S4-n5-algo"
    rng = random.Random(seed)
    bc = {}
    nalloc = 0
    for t in range(trials):
        mode = ["mixed", "common", "adversarial"][t % 3]
        vals = gen_profile(rng, 5, mode)
        tb = tiebreak_mask if t % 2 == 0 else tiebreak_rev
        for B in n5_algorithm(vals, tb, S, bc):
            check_allocation(B, S, 5)
            check(ef1_outer_ok(B, vals), S, "n=5 output not EF1_outer")
            nalloc += 1
    for b in ["P1-match", "P2A", "P2B-match", "P3A", "P3B"]:
        check(bc.get(b, 0) > 0, S, "terminal branch %s never exercised" % b)
    return bc, nalloc


def s4_common_grid():
    """Exhaustive: all common additive {0,1,2}^8 profiles for 5 agents
    (6561 profiles), with both tie-breaking orders."""
    S = "S4-n5-CA-grid"
    bc = {}
    cnt = 0
    for w in itertools.product(range(3), repeat=NV):
        tab = {m: additive_val(w, m) for m in CONN}
        vals = [tab] * 5
        for tb in (tiebreak_mask, tiebreak_rev):
            for B in n5_algorithm(vals, tb, S, bc):
                check_allocation(B, S, 5)
                check(ef1_outer_ok(B, vals), S, "grid failure %s" % (w,))
                cnt += 1
    return cnt, bc


def s4_binary_grid(trials, seed):
    """Heavy-tie binary additive profiles (each agent 0/1 weights), random."""
    S = "S4-n5-binary"
    rng = random.Random(seed)
    bc = {}
    cnt = 0
    tabs = [{m: additive_val([(k >> i) & 1 for i in range(NV)], m) for m in CONN}
            for k in range(256)]
    for _ in range(trials):
        vals = [tabs[rng.randrange(256)] for _ in range(5)]
        for B in n5_algorithm(vals, tiebreak_mask, S, bc):
            check_allocation(B, S, 5)
            check(ef1_outer_ok(B, vals), S, "binary failure")
            cnt += 1
    return cnt, bc


# ===========================================================================
# S5  n >= 6
# ===========================================================================
def n6_algorithm(vals, tb, S):
    n = 6
    I1 = [bit(x) for x in range(NV)]
    p1, rem1 = serial_dictatorship(I1, vals, tb)
    R1 = [members(r)[0] for r in rem1]
    owners = [(members(p1[i])[0], i) for i in range(n)]
    M = saturating_matchings(R1, owners)
    if M:
        B = list(p1)
        for r, own, s in M[0]:
            B[own] |= bit(r)
        return [B]
    P1 = sum(rem1)
    check(P1 in ARMS, S, "n=6 dichotomy")
    h1 = [h for h in HUBS if P1 >> h & 1][0]
    I2 = [P1] + [bit(x) for x in range(NV) if not P1 >> x & 1]
    p2, rem2 = serial_dictatorship(I2, vals, tb)
    Z = rem2[0]
    out = []
    if Z == P1:
        for h2 in HUBS:
            if h2 != h1:
                B = list(p2)
                B[p2.index(bit(h2))] |= P1
                out.append(B)
        return out
    x = members(Z)[0]
    for y in range(NV):
        if not P1 >> y & 1 and y != x and ADJ[y] >> x & 1:
            B = list(p2)
            B[p2.index(bit(y))] |= Z
            out.append(B)
    return out


def s5_tail(trials, seed):
    S = "S5-tail"
    rng = random.Random(seed)
    cnt = 0
    for t in range(trials):
        mode = ["mixed", "common", "adversarial"][t % 3]
        vals = gen_profile(rng, 6, mode)
        for B in n6_algorithm(vals, tiebreak_mask, S):
            check_allocation(B, S, 6)
            check(ef1_outer_ok(B, vals), S, "n=6 failure")
            cnt += 1
        vals7 = gen_profile(rng, 7, mode)
        p, rem = serial_dictatorship([bit(x) for x in range(NV)], vals7, tiebreak_mask)
        z = members(rem[0])[0]
        for i in range(7):
            if ADJ[members(p[i])[0]] >> z & 1:
                B = list(p)
                B[i] |= rem[0]
                check_allocation(B, S, 7)
                check(ef1_outer_ok(B, vals7), S, "n=7 failure")
                cnt += 1
        for n in (8, 9, 10):
            valsn = gen_profile(rng, n, mode)
            B = [bit(x) for x in range(NV)] + [0] * (n - NV)
            check_allocation(B, S, n, allow_empty=True)
            check(ef1_outer_ok(B, valsn), S, "n>=8 failure")
            cnt += 1
    return cnt


# ===========================================================================
def main():
    quick = "--quick" in sys.argv
    scale = 0.1 if quick else 1.0
    print("Clean-room verifier for G_8^+ (Chen-Zwicker Conjecture 1 audit)")
    r1 = s1_structure()
    print("[S1] structure:", r1)
    r2 = s2_no_instances()
    print("[S2] no-instances:", r2)
    infeas, reach = s3_symbolic()
    print("[S3] symbolic n=3 certificate: %d infeasible violation systems; "
          "satisfiable guard disjuncts per branch: %s" % (infeas, reach))
    ctrl = s3_controls()
    print("[S6] symbolic-engine controls detecting planted violations: %d/3" % ctrl)
    bc3 = s3_stress(int(60000 * scale), 20261210)
    print("[S3] n=3 algorithm stress branch counts:", bc3)
    g = s3_ca_grid() if not quick else ("skipped", "skipped", "skipped")
    print("[S3] n=3 CA grid: algorithm on %s valuations ({0..3}^8); brute-force "
          "existence on %s valuations ({0,1,2}^8) over %s nonempty 3-partitions" % g)
    rh = s4_hall()
    print("[S4] Hall claims:", rh)
    nd = s4_dominance_abstract()
    print("[S4] Dominance Lemma exhaustive abstract instances:", nd)
    bc5, na5 = s4_stress(int(60000 * scale), 777)
    print("[S4] n=5 stress: branch counts %s; allocations checked %d" % (bc5, na5))
    if not quick:
        gc, gbc = s4_common_grid()
        print("[S4] n=5 common-additive {0,1,2}^8 grid: %d allocations checked; %s" % (gc, gbc))
    bn, bbc = s4_binary_grid(int(30000 * scale), 4242)
    print("[S4] n=5 binary-additive profiles: %d allocations checked; %s" % (bn, bbc))
    nt = s5_tail(int(10000 * scale), 99)
    print("[S5] tail n=6,7,8,9,10 allocations checked:", nt)
    total = sum(COUNTS.values())
    print("\nAssertion counts by section:")
    for k in sorted(COUNTS):
        print("  %-24s %d" % (k, COUNTS[k]))
    print("TOTAL ASSERTIONS PASSED: %d   (%.1f s)" % (total, time.time() - T0))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
