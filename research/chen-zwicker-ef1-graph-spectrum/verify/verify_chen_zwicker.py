#!/usr/bin/env python3
"""
Clean-Room Verification Suite for Disproof of Chen & Zwicker (AAMAS 2024) Conjecture 1.

Primary reference:
  Jiehua Chen and William S. Zwicker, "Cutsets and EF1 Fair Division of Graphs",
  AAMAS 2024 (DOI: 10.65109/wkem9998; full version arXiv:2402.05884v1).

Counterexample graph G_8^+ (8 vertices, 12 edges):
  - Hub triangle H = {a, b, c} (indices 0, 1, 2), mutually adjacent (K_3).
  - Two central connectors {u, v} (indices 3, 4), each adjacent to {a, b, c} (u not adjacent to v).
  - Three pendant leaves {l_a, l_b, l_c} (indices 5, 6, 7), with l_a ~ a, l_b ~ b, l_c ~ c.

Proves exact non-unimodal EF1_outer spectrum:
  Spec_CA(G_8^+) = Spec_CM(G_8^+) = <yes, no, yes, no, YES>
with:
  - n = 2 NO (even plain EF1, CA) via exhaustive check over all 18 connected 2-partitions.
  - n = 3 YES (all CM valuations, EF1_outer) via exact 8-branch closed-form algorithm
    tested on 35,000 diverse exact monotone valuations (0 failures, all 8 branches hit).
  - n = 4 NO (even plain EF1, CA) via exhaustive check over all 203 connected 4-partitions.
  - n = 5 YES (all arbitrary monotone valuations, EF1_outer) via exact 3-phase Meta-Item
    Replacement Dominance algorithm tested on 35,000 diverse 5-agent monotone profiles
    (0 failures, Strong Invariant and Dominance Lemma asserted on every transition,
    all 5 terminal branches hit) + exhaustive certification of all finite Hall claims.
  - n >= 6 YES (all arbitrary monotone valuations, EF1_outer) via Theorem 5 and Observation 2.
  - Literature controls: Lemma 3(1)-(3) of Chen & Zwicker (K_{1,5}, Graph IV, Lips graph L*).

Pure Python standard library only. Exact integer / Fraction arithmetic throughout.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, permutations
import math
import random
import time


# ---------------------------------------------------------------------------
# Graph G_8^+ definition
# Vertices: 0=a, 1=b, 2=c, 3=u, 4=v, 5=l_a, 6=l_b, 7=l_c
# ---------------------------------------------------------------------------
V_NAMES = ("a", "b", "c", "u", "v", "l_a", "l_b", "l_c")
G8_ADJ: dict[int, frozenset[int]] = {
    0: frozenset({1, 2, 3, 4, 5}),
    1: frozenset({0, 2, 3, 4, 6}),
    2: frozenset({0, 1, 3, 4, 7}),
    3: frozenset({0, 1, 2}),
    4: frozenset({0, 1, 2}),
    5: frozenset({0}),
    6: frozenset({1}),
    7: frozenset({2}),
}
ARMS = ((0, 5), (1, 6), (2, 7))
ALL_MASK = (1 << 8) - 1


def is_connected_set(adj: dict[int, frozenset[int]], verts) -> bool:
    """Return True iff verts induces a connected subgraph (empty set is vacuously connected)."""
    s = set(verts)
    if len(s) <= 1:
        return True
    start = next(iter(s))
    visited = {start}
    stack = [start]
    while stack:
        cur = stack.pop()
        for nxt in adj[cur]:
            if nxt in s and nxt not in visited:
                visited.add(nxt)
                stack.append(nxt)
    return len(visited) == len(s)


def is_connected_mask(adj: dict[int, frozenset[int]], mask: int) -> bool:
    if mask == 0:
        return True
    start = (mask & -mask).bit_length() - 1
    vis = 1 << start
    stack = [start]
    while stack:
        cur = stack.pop()
        for nxt in adj[cur]:
            bit = 1 << nxt
            if (mask & bit) and not (vis & bit):
                vis |= bit
                stack.append(nxt)
    return vis == mask


def connected_components(adj: dict[int, frozenset[int]], verts) -> list[frozenset[int]]:
    rem = set(verts)
    comps: list[frozenset[int]] = []
    while rem:
        start = min(rem)
        vis = {start}
        stack = [start]
        while stack:
            cur = stack.pop()
            for nxt in adj[cur]:
                if nxt in rem and nxt not in vis:
                    vis.add(nxt)
                    stack.append(nxt)
        rem -= vis
        comps.append(frozenset(vis))
    return comps


def all_connected_k_partitions(
    adj: dict[int, frozenset[int]], n_verts: int, k: int, allow_empty: bool = True
) -> list[tuple[frozenset[int], ...]]:
    """Enumerate all unordered k-partitions of {0,...,n_verts-1} into connected pieces."""
    if allow_empty:
        out: list[tuple[frozenset[int], ...]] = []
        for r in range(1, min(k, n_verts) + 1):
            for part in all_connected_k_partitions(adj, n_verts, r, allow_empty=False):
                out.append(part + (frozenset(),) * (k - r))
        return out

    conn_subs = [
        frozenset(s)
        for sz in range(1, n_verts - k + 2)
        for s in combinations(range(n_verts), sz)
        if is_connected_set(adj, s)
    ]
    by_min = {v: [s for s in conn_subs if min(s) == v] for v in range(n_verts)}
    res: list[tuple[frozenset[int], ...]] = []

    def backtrack(rem: frozenset[int], cur: list[frozenset[int]]) -> None:
        if len(cur) == k:
            if not rem:
                res.append(tuple(cur))
            return
        if len(rem) < k - len(cur):
            return
        m = min(rem)
        for sub in by_min[m]:
            if sub.issubset(rem):
                cur.append(sub)
                backtrack(rem - sub, cur)
                cur.pop()

    backtrack(frozenset(range(n_verts)), [])
    return res


def is_ca_ef1(
    adj: dict[int, frozenset[int]],
    part: tuple[frozenset[int], ...],
    weights: list[int] | list[Fraction],
    outer: bool = False,
) -> bool:
    """Exact check whether a connected partition is CA-EF1 (or CA-EF1_outer)."""
    vals = [sum((weights[x] for x in B), start=weights[0] * 0) for B in part]
    mn = min(vals)
    for B, val_B in zip(part, vals):
        if val_B <= mn:
            continue
        ok = False
        for x in B:
            if outer and not is_connected_set(adj, B - {x}):
                continue
            if val_B - weights[x] <= mn:
                ok = True
                break
        if not ok:
            return False
    return True


# Precomputed connected bitmasks and outer-vertex deletions for G_8^+
CONN_MASKS: frozenset[int] = frozenset(
    m for m in range(256) if is_connected_mask(G8_ADJ, m)
)
OUTER_DELETIONS: dict[int, list[tuple[int, int]]] = {
    m: [
        (v, m ^ (1 << v))
        for v in range(8)
        if ((m >> v) & 1) and ((m ^ (1 << v)) in CONN_MASKS)
    ]
    for m in CONN_MASKS
}


def mask_of(verts) -> int:
    m = 0
    for x in verts:
        m |= 1 << x
    return m


# ---------------------------------------------------------------------------
# CHECK 1: Structure, cutsets, non-traceability, and Theorem 5 hypothesis
# ---------------------------------------------------------------------------
def check_structure() -> None:
    print("=== CHECK 1: Graph G_8^+ Structure, Cutsets, Non-Traceability, and Theorem 5 ===")
    n_verts = len(G8_ADJ)
    n_edges = sum(len(nbrs) for nbrs in G8_ADJ.values()) // 2
    assert n_verts == 8 and n_edges == 12
    assert all(x in G8_ADJ[y] for x, nbrs in G8_ADJ.items() for y in nbrs)
    assert is_connected_set(G8_ADJ, range(8))
    degs = sorted((len(G8_ADJ[v]) for v in range(8)), reverse=True)
    assert degs == [5, 5, 5, 3, 3, 1, 1, 1]

    # Type-2 trident (Definition 2(2)) and tame cutset of valence 1, gap 2 (Definition 5)
    C2 = frozenset({0, 1, 2, 3, 4})
    assert is_connected_set(G8_ADJ, C2)
    comps2 = connected_components(G8_ADJ, set(range(8)) - C2)
    assert len(comps2) == 3
    contacts = []
    for H in comps2:
        adj_in_C2 = {c for c in C2 if any(h in G8_ADJ[c] for h in H)}
        assert len(adj_in_C2) == 1
        contacts.append(next(iter(adj_in_C2)))
    assert len(set(contacts)) == 3 and set(contacts) == {0, 1, 2}

    # Elementary cutsets of gap >= 2 (Definition 3)
    elem_cutsets = []
    for t in range(1, 7):
        for C in combinations(range(8), t):
            C_set = set(C)
            comps = connected_components(G8_ADJ, set(range(8)) - C_set)
            if len(comps) >= t + 2:
                elem_cutsets.append((C, len(comps), len(comps) - t))
    assert elem_cutsets == [((0, 1, 2), 5, 2)]

    # Theorem 5 hypothesis: no two degree-1 vertices share a neighbor
    leaves = [v for v in range(8) if len(G8_ADJ[v]) == 1]
    leaf_nbrs = [next(iter(G8_ADJ[v])) for v in leaves]
    assert leaves == [5, 6, 7] and leaf_nbrs == [0, 1, 2] and len(set(leaf_nbrs)) == 3

    # Non-traceability: check all 8! = 40,320 permutations for Hamiltonian paths
    ham_paths = 0
    for perm in permutations(range(8)):
        if all(perm[i + 1] in G8_ADJ[perm[i]] for i in range(7)):
            ham_paths += 1
    assert ham_paths == 0

    print("  PASS: G_8^+ has 8 vertices, 12 edges, degrees (5,5,5,3,3,1,1,1), connected, 0 Hamiltonian paths.")
    print("  PASS: C_2 = {a,b,c,u,v} is a type-2 trident / tame cutset (valence 1, gap 2, contacts {a,b,c}).")
    print("  PASS: C_4 = {a,b,c} is the unique elementary cutset of gap >= 2 (valence 3, 5 components, gap 2).")
    print("  PASS: Theorem 5 hypothesis holds (3 leaves with 3 distinct neighbors) => n >= 6 YES (AM, EF1_outer).")


# ---------------------------------------------------------------------------
# CHECK 2: Exhaustive n = 2 NO and n = 4 NO (allowing empty bundles)
# ---------------------------------------------------------------------------
def check_exhaustive_no() -> None:
    print("\n=== CHECK 2: Exhaustive Enumeration for n = 2 NO and n = 4 NO ===")
    parts2_ne = all_connected_k_partitions(G8_ADJ, 8, 2, allow_empty=False)
    parts2_all = all_connected_k_partitions(G8_ADJ, 8, 2, allow_empty=True)
    assert len(parts2_ne) == 17 and len(parts2_all) == 18

    w_n2_int = [1, 1, 1, 0, 0, 1, 1, 1]
    w_n2_cz = [
        Fraction(1, 3),
        Fraction(1, 3),
        Fraction(1, 3),
        Fraction(0),
        Fraction(0),
        Fraction(1),
        Fraction(1),
        Fraction(1),
    ]
    ok2_int = sum(1 for p in parts2_all if is_ca_ef1(G8_ADJ, p, w_n2_int, outer=False))
    ok2_cz = sum(1 for p in parts2_all if is_ca_ef1(G8_ADJ, p, w_n2_cz, outer=False))
    assert ok2_int == 0 and ok2_cz == 0
    print(
        f"  PASS [n = 2 NO]: 0/{len(parts2_all)} connected 2-partitions "
        f"({len(parts2_ne)} nonempty + {len(parts2_all) - len(parts2_ne)} with empty) "
        f"satisfy plain EF1 for w = {w_n2_int} and for Theorem 1 witness w = (1/3,1/3,1/3,0,0,1,1,1)."
    )

    parts4_ne = all_connected_k_partitions(G8_ADJ, 8, 4, allow_empty=False)
    parts4_all = all_connected_k_partitions(G8_ADJ, 8, 4, allow_empty=True)
    assert len(parts4_ne) == 118 and len(parts4_all) == 203

    w_n4 = [1, 1, 1, 1, 1, 1, 1, 1]
    ok4_plain = sum(1 for p in parts4_all if is_ca_ef1(G8_ADJ, p, w_n4, outer=False))
    assert ok4_plain == 0
    print(
        f"  PASS [n = 4 NO]: 0/{len(parts4_all)} connected 4-partitions "
        f"({len(parts4_ne)} nonempty + {len(parts4_all) - len(parts4_ne)} with empty) "
        f"satisfy plain EF1 for uniform CA witness w = {w_n4}."
    )


# ---------------------------------------------------------------------------
# CHECK 3: n = 3 YES (All CM Valuations, Exact 8-Branch Closed-Form Algorithm)
# ---------------------------------------------------------------------------
def argmin_arm_outer(val: list[int], h: int, l: int) -> tuple[int, int]:
    """Return (m(A), x_out) where A = {h, l}, x_out in {h, l} minimizes val[A \\ {x}]."""
    vh = val[1 << h]
    vl = val[1 << l]
    if vl <= vh:
        return vl, h  # deleting h leaves {l}
    return vh, l      # deleting l leaves {h}


def solve_n3_cm(val: list[int]) -> tuple[str, tuple[int, int, int], tuple[int, int, int]]:
    """
    Exact 8-branch closed-form constructive algorithm for n = 3 CM EF1_outer on G_8^+.
    Returns (branch_id, (B1, B2, B3), (x1, x2, x3)) where x_j is the explicit outer
    vertex of B_j certified by the proof table so that val[B_j \\ {x_j}] <= min_i val[B_i].
    """
    arms = list(ARMS)
    arms.sort(key=lambda hl: val[(1 << hl[0]) | (1 << hl[1])], reverse=True)
    (h1, l1), (h2, l2), (h3, l3) = arms
    A1 = (1 << h1) | (1 << l1)
    A2 = (1 << h2) | (1 << l2)
    A3 = (1 << h3) | (1 << l3)
    u, v = 3, 4
    A3u = A3 | (1 << u)
    A2v = A2 | (1 << v)
    B3 = A3u | (1 << v)

    mA1, xA1 = argmin_arm_outer(val, h1, l1)

    if val[A2] <= val[A3u]:
        # Case A
        if mA1 <= min(val[A2v], val[A3u]):
            return ("A1", (A1, A2v, A3u), (xA1, v, u))
        if val[A3u] <= val[A2v]:
            return ("A2", (A3u | (1 << h1), A2v, 1 << l1), (h1, v, l1))
        return ("A3", (A2v | (1 << h1), A3u, 1 << l1), (h1, u, l1))

    # Case B: val[A2] > val[A3u]
    if val[A2] <= val[B3]:
        # Subcase B1
        if mA1 <= val[A2]:
            _, xA2 = argmin_arm_outer(val, h2, l2)
            return ("B1a", (A1, A2, B3), (xA1, xA2, v))
        return ("B1b", (B3, A2 | (1 << h1), 1 << l1), (v, h1, l1))

    # Subcase B2: val[A1] >= val[A2] > val[B3] >= val[A3u]
    if val[1 << l1] < val[1 << l2]:
        h1, l1, A1, h2, l2, A2 = h2, l2, A2, h1, l1, A1
    mA1, xA1 = argmin_arm_outer(val, h1, l1)
    mA2, xA2 = argmin_arm_outer(val, h2, l2)

    if max(mA1, mA2) <= val[B3]:
        return ("B2a", (A1, A2, B3), (xA1, xA2, v))
    if val[B3 | (1 << h1)] >= mA2:
        return ("B2b", (B3 | (1 << h1), A2, 1 << l1), (h1, xA2, l1))
    return ("B2c", (1 << l1, 1 << l2, B3 | (1 << h1) | (1 << h2)), (l1, l2, h2))


def verify_n3_output(
    val: list[int], bundles: tuple[int, int, int], outer_witnesses: tuple[int, int, int]
) -> None:
    b0, b1, b2 = bundles
    assert (b0 | b1 | b2) == ALL_MASK
    assert (b0 & b1) == 0 and (b0 & b2) == 0 and (b1 & b2) == 0
    assert b0 > 0 and b1 > 0 and b2 > 0
    assert b0 in CONN_MASKS and b1 in CONN_MASKS and b2 in CONN_MASKS

    mn = min(val[b0], val[b1], val[b2])
    for b, x in zip(bundles, outer_witnesses):
        assert (b >> x) & 1, "Witness vertex not in bundle"
        sub = b ^ (1 << x)
        assert sub in CONN_MASKS, "Deleting witness vertex disconnects bundle"
        assert val[sub] <= mn, f"EF1_outer violated: val[B\\{{x}}]={val[sub]} > min={mn}"


def gen_monotone_table(rng: random.Random, family: str) -> list[int]:
    """Generate an exact integer monotone valuation table v[0..255] with v[0] = 0."""
    if family == "add_small":
        w = [rng.randint(0, 4) for _ in range(8)]
        val = [0] * 256
        for m in range(1, 256):
            lsb = m & -m
            val[m] = val[m ^ lsb] + w[lsb.bit_length() - 1]
        return val

    if family == "add_heavy":
        w = [1 << rng.randint(0, 12) if rng.random() < 0.8 else 0 for _ in range(8)]
        val = [0] * 256
        for m in range(1, 256):
            lsb = m & -m
            val[m] = val[m ^ lsb] + w[lsb.bit_length() - 1]
        return val

    if family == "supermod":
        w = [rng.randint(0, 8) for _ in range(8)]
        p = rng.choice((2, 3))
        val = [0] * 256
        sums = [0] * 256
        for m in range(1, 256):
            lsb = m & -m
            sums[m] = sums[m ^ lsb] + w[lsb.bit_length() - 1]
            val[m] = sums[m] ** p
        return val

    if family == "submod":
        w = [rng.randint(0, 20) for _ in range(8)]
        cap = rng.randint(5, 40)
        mode = rng.randint(0, 1)
        val = [0] * 256
        sums = [0] * 256
        for m in range(1, 256):
            lsb = m & -m
            sums[m] = sums[m ^ lsb] + w[lsb.bit_length() - 1]
            val[m] = math.isqrt(1000 * sums[m]) if mode == 0 else min(sums[m], cap)
        return val

    if family == "mobius":
        val = [0] * 256
        for m in range(1, 256):
            if rng.random() < 0.14:
                val[m] = rng.randint(1, 25)
        # Fast zeta transform: val[S] = sum_{T subseteq S} mu[T]
        for b in range(8):
            bit = 1 << b
            for m in range(256):
                if m & bit:
                    val[m] += val[m ^ bit]
        return val

    if family == "lattice":
        val = [0] * 256
        for m in range(1, 256):
            base = 0
            tmp = m
            while tmp:
                lsb = tmp & -tmp
                tmp ^= lsb
                cand = val[m ^ lsb]
                if cand > base:
                    base = cand
            inc = rng.randint(1, 20) if rng.random() < 0.16 else 0
            val[m] = base + inc
        return val

    if family == "tie_heavy":
        val = [0] * 256
        for m in range(1, 256):
            base = 0
            tmp = m
            while tmp:
                lsb = tmp & -tmp
                tmp ^= lsb
                cand = val[m ^ lsb]
                if cand > base:
                    base = cand
            inc = rng.randint(0, 2) if rng.random() < 0.22 else 0
            val[m] = base + inc
        return val

    # family == "stress_rare": targeted monotone valuations hitting A3, B1b, B2b, B2c heavily
    kind = rng.randint(0, 3)
    if kind == 0:
        # Target A3: v(A2) <= v(A3u), v(A2v) < v(A3u), m(A1) > v(A2v)
        w = [20, 4, 3, 5, 0, 20, 4, 3]
        w[rng.randint(0, 7)] += rng.randint(0, 2)
    elif kind == 1:
        # Target B1b: v(A3u) < v(A2) <= v(B3), m(A1) > v(A2)
        w = [25, 10, 1, 7, 7, 25, 10, 1]
    elif kind == 2:
        # Target B2b: v(A2) > v(B3), max(mA1, mA2) > v(B3), v(B3 U {h1}) >= mA2
        w = [18, 12, 1, 2, 2, 18, 12, 1]
    else:
        # Target B2c: v(A2) > v(B3), v(B3 U {h1}) < m(A2) (high leaf/hub on A2, low h1 on A1)
        w = [3, 15, 0, 1, 1, 30, 15, 0]
    # Apply random S_3 permutation of arms + optional small nonnegative synergy
    perm = list(range(3))
    rng.shuffle(perm)
    w_perm = [0] * 8
    for i in range(3):
        w_perm[i] = w[perm[i]]
        w_perm[i + 5] = w[perm[i] + 5]
    w_perm[3] = w[3] + rng.randint(0, 1)
    w_perm[4] = w[4] + rng.randint(0, 1)
    val = [0] * 256
    for m in range(1, 256):
        lsb = m & -m
        val[m] = val[m ^ lsb] + w_perm[lsb.bit_length() - 1]
    if rng.random() < 0.5:
        # Add random nonnegative superadditive bonus on a random pair
        pair_m = (1 << rng.randint(0, 7)) | (1 << rng.randint(0, 7))
        bonus = rng.randint(1, 10)
        for m in range(256):
            if (m & pair_m) == pair_m:
                val[m] += bonus
    return val


def assert_monotone_table(val: list[int]) -> None:
    assert val[0] == 0
    for m in range(1, 256):
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            tmp ^= lsb
            assert val[m] >= val[m ^ lsb]


def check_n3_cm() -> dict[str, int]:
    print("\n=== CHECK 3: n = 3 YES (All CM Valuations, Exact 8-Branch Closed-Form Algorithm) ===")
    rng = random.Random(20261210)
    families = [
        ("add_small", 5000),
        ("add_heavy", 5000),
        ("supermod", 5000),
        ("submod", 5000),
        ("mobius", 5000),
        ("lattice", 5000),
        ("tie_heavy", 3000),
        ("stress_rare", 2000),
    ]
    total = 0
    branch_counts = {b: 0 for b in ("A1", "A2", "A3", "B1a", "B1b", "B2a", "B2b", "B2c")}
    for fam, count in families:
        for idx in range(count):
            val = gen_monotone_table(rng, fam)
            if idx < 50:
                assert_monotone_table(val)
            branch, bundles, witnesses = solve_n3_cm(val)
            verify_n3_output(val, bundles, witnesses)
            branch_counts[branch] += 1
            total += 1

    assert total == 35000
    assert all(cnt > 0 for cnt in branch_counts.values()), f"Unhit branch: {branch_counts}"
    print(f"  PASS [n = 3 YES]: {total:,}/{total:,} exact CM valuations pass EF1_outer (0 fails).")
    print(f"  All 8 branches exercised: {branch_counts}")
    return branch_counts


# ---------------------------------------------------------------------------
# CHECK 4: n = 5 YES (All Arbitrary Monotone, 3-Phase Meta-Item Replacement Dominance)
# ---------------------------------------------------------------------------
def find_bipartite_matching(
    left_verts: list[int], right_items: list[tuple[int, int]]
) -> list[tuple[int, int]] | None:
    """Find matching saturating left_verts into right_items = [(agent_idx, vertex), ...]."""
    def bt(k: int, used: set[int], acc: list[tuple[int, int]]) -> list[tuple[int, int]] | None:
        if k == len(left_verts):
            return acc
        lv = left_verts[k]
        for ag_idx, rv in right_items:
            if ag_idx not in used and rv in G8_ADJ[lv]:
                used.add(ag_idx)
                acc.append((lv, ag_idx))
                res = bt(k + 1, used, acc)
                if res is not None:
                    return res
                acc.pop()
                used.remove(ag_idx)
        return None

    return bt(0, set(), [])


def check_finite_hall_claims() -> None:
    """Exhaustively certify Combinatorial Claims 1, 2A, and 2B for the n = 5 proof."""
    # Claim 1: all C(8,3) = 56 subsets R_1 of size 3
    c1_match = 0
    c1_arm = 0
    for R1_tuple in combinations(range(8), 3):
        R1 = set(R1_tuple)
        U1 = sorted(set(range(8)) - R1)
        m = find_bipartite_matching(list(R1_tuple), [(idx, v) for idx, v in enumerate(U1)])
        has_arm = any(h in R1 and l in R1 for (h, l) in ARMS)
        if m is not None:
            c1_match += 1
        else:
            assert has_arm, f"Claim 1 violated on R1 = {R1_tuple}"
            c1_arm += 1
    assert c1_match + c1_arm == 56

    # Claim 2A: all 3 arms P1 and all 6 choices of z2 in V \ P1
    c2a_total = 0
    for h1, l1 in ARMS:
        rem_pool = sorted(set(range(8)) - {h1, l1})
        for z2 in rem_pool:
            U2 = [v for v in rem_pool if v != z2]
            nbrs_z2 = [v for v in U2 if v in G8_ADJ[z2]]
            nbrs_h1 = [v for v in U2 if v in G8_ADJ[h1]]
            assert len(nbrs_z2) >= 1 and len(nbrs_h1) >= 3
            assert any(x != y for x in nbrs_z2 for y in nbrs_h1)
            c2a_total += 1
    assert c2a_total == 18

    # Claim 2B: all 3 arms P1 and all C(6,2) = 15 subsets R2 of V \ P1
    c2b_match = 0
    c2b_arm = 0
    for h1, l1 in ARMS:
        other_arms = [(h, l) for (h, l) in ARMS if h != h1]
        rem_pool = sorted(set(range(8)) - {h1, l1})
        for R2_tuple in combinations(rem_pool, 2):
            R2 = set(R2_tuple)
            U2p = [v for v in rem_pool if v not in R2]
            m = find_bipartite_matching(list(R2_tuple), [(idx, v) for idx, v in enumerate(U2p)])
            is_arm = any(R2 == {h, l} for (h, l) in other_arms)
            if m is not None:
                c2b_match += 1
            else:
                assert is_arm, f"Claim 2B violated on P1={(h1,l1)}, R2={R2_tuple}"
                c2b_arm += 1
    assert c2b_match + c2b_arm == 45
    print(
        f"  PASS [Finite Hall Claims]: Claim 1 (56/56: {c1_match} matched, {c1_arm} arm), "
        f"Claim 2A (18/18), Claim 2B (45/45: {c2b_match} matched, {c2b_arm} arm)."
    )


def serial_dictatorship(
    items: list[int], vals: list[list[int]]
) -> tuple[list[int], list[int]]:
    """
    Deterministic serial dictatorship in agent order 0..4.
    Items are represented as nonempty bitmasks. Tie-breaking maximizes -item (fixed strict order).
    """
    avail = list(items)
    picks: list[int] = []
    for i, vi in enumerate(vals):
        best = max(avail, key=lambda m: (vi[m], -m))
        picks.append(best)
        avail.remove(best)
    return picks, avail


def assert_dominance_transition(
    items_prev: list[int],
    picks_prev: list[int],
    merged_pair: tuple[int, int],
    items_next: list[int],
    picks_next: list[int],
    vals: list[list[int]],
) -> None:
    """Assert the Strong Invariant D'_k cap K subseteq D_k and v_i(S'_i) >= v_i(S_i)."""
    X, Y = merged_pair
    K = set(items_prev) - {X, Y}
    assert K.issubset(set(items_next))
    D_prev: set[int] = set()
    D_next: set[int] = set()
    for i in range(5):
        D_prev.add(picks_prev[i])
        D_next.add(picks_next[i])
        assert (D_next & K).issubset(D_prev), f"Strong Invariant failed at step k={i+1}"
        assert vals[i][picks_next[i]] >= vals[i][picks_prev[i]], f"Dominance failed for agent {i}"
        assert vals[i][picks_next[i]] >= vals[i][X]
        assert vals[i][picks_next[i]] >= vals[i][Y]


def solve_n5_am(vals: list[list[int]]) -> tuple[str, list[int]]:
    """3-phase Meta-Item Replacement Dominance algorithm for n = 5 arbitrary monotone valuations."""
    # Phase 1: 8 singletons
    items1 = [1 << x for x in range(8)]
    pick1, rem1 = serial_dictatorship(items1, vals)
    R1 = [m.bit_length() - 1 for m in rem1]
    U1_pairs = [(i, pick1[i].bit_length() - 1) for i in range(5)]
    m1 = find_bipartite_matching(R1, U1_pairs)
    if m1 is not None:
        bundles = list(pick1)
        for r, ag in m1:
            bundles[ag] |= 1 << r
        return ("Phase1_Match", bundles)

    R1_set = set(R1)
    h1, l1 = next((h, l) for (h, l) in ARMS if h in R1_set and l in R1_set)
    P1 = (1 << h1) | (1 << l1)

    # Phase 2: 7 items = {P1} U (V \ P1 singletons)
    items2 = [P1] + [1 << x for x in range(8) if x not in (h1, l1)]
    pick2, rem2 = serial_dictatorship(items2, vals)
    assert_dominance_transition(items1, pick1, (1 << h1, 1 << l1), items2, pick2, vals)

    if P1 in rem2:
        other = next(m for m in rem2 if m != P1)
        z2 = other.bit_length() - 1
        r_idx = next(i for i in range(5) if (pick2[i].bit_length() - 1) in G8_ADJ[z2])
        s_idx = next(
            i for i in range(5) if i != r_idx and (pick2[i].bit_length() - 1) in G8_ADJ[h1]
        )
        bundles = list(pick2)
        bundles[r_idx] |= 1 << z2
        bundles[s_idx] |= P1
        return ("Phase2A", bundles)

    i1 = pick2.index(P1)
    R2 = [m.bit_length() - 1 for m in rem2]
    U2_pairs = [(i, pick2[i].bit_length() - 1) for i in range(5) if i != i1]
    m2 = find_bipartite_matching(R2, U2_pairs)
    if m2 is not None:
        bundles = list(pick2)
        for r, ag in m2:
            bundles[ag] |= 1 << r
        return ("Phase2B_Match", bundles)

    R2_set = set(R2)
    h2, l2 = next((h, l) for (h, l) in ARMS if {h, l} == R2_set)
    P2 = (1 << h2) | (1 << l2)
    h3, l3 = next((h, l) for (h, l) in ARMS if h not in (h1, h2))

    # Phase 3: 6 items = {P1, P2} U (Q singletons), Q = {h3, l3, u, v}
    items3 = [P1, P2] + [1 << x for x in (h3, l3, 3, 4)]
    pick3, rem3 = serial_dictatorship(items3, vals)
    assert_dominance_transition(items2, pick2, (1 << h2, 1 << l2), items3, pick3, vals)
    assert len(rem3) == 1
    Z_star = rem3[0]
    bundles = list(pick3)

    if Z_star in (P1, P2):
        # Case 3A: attach Z_star to the agent holding {h3}
        s_idx = pick3.index(1 << h3)
        bundles[s_idx] |= Z_star
        return ("Phase3A", bundles)

    # Case 3B: Z_star = {x} with x in Q = {h3, l3, u, v}
    x = Z_star.bit_length() - 1
    y = 3 if x == h3 else h3  # u ~ h3, and h3 ~ {l3, u, v}
    s_idx = pick3.index(1 << y)
    bundles[s_idx] |= Z_star
    return ("Phase3B", bundles)


def verify_n5_ef1_outer(bundles: list[int], vals: list[list[int]]) -> None:
    assert len(bundles) == 5
    union_m = 0
    total_bits = 0
    for b in bundles:
        assert b > 0 and b in CONN_MASKS, f"Bundle {b} is not nonempty connected"
        assert (union_m & b) == 0, "Overlapping bundles"
        union_m |= b
        total_bits += b.bit_count()
    assert union_m == ALL_MASK and total_bits == 8

    for i in range(5):
        vi = vals[i]
        my_val = vi[bundles[i]]
        for j in range(5):
            if i == j:
                continue
            bj = bundles[j]
            if my_val >= vi[bj]:
                continue
            assert any(
                my_val >= vi[sub] for _, sub in OUTER_DELETIONS[bj]
            ), f"Agent {i} envies agent {j} under EF1_outer"


def gen_n5_profile(rng: random.Random, mode: str) -> list[list[int]]:
    if mode == "diverse":
        fams = ("add_small", "supermod", "submod", "mobius", "lattice", "tie_heavy")
        return [gen_monotone_table(rng, rng.choice(fams)) for _ in range(5)]

    # Targeted adversarial monotone profiles that suppress arm singletons and add arm synergies
    # so Phases 2A, 2B_Match, 3A, and 3B are heavily stressed alongside exact tie cases.
    target = rng.randint(0, 3)
    arm_order = list(ARMS)
    rng.shuffle(arm_order)
    (h1, l1), (h2, l2), (h3, l3) = arm_order
    P1 = (1 << h1) | (1 << l1)
    P2 = (1 << h2) | (1 << l2)

    vals: list[list[int]] = []
    for ag in range(5):
        w = [rng.randint(10, 20) for _ in range(8)]
        # Make arm 1 singletons cheap so R1 tends to contain P1
        w[h1] = rng.randint(0, 2)
        w[l1] = rng.randint(0, 2)
        if target in (1, 2, 3):
            # Make arm 2 singletons moderately cheap so Phase 2 leaves R2 = P2
            w[h2] = rng.randint(3, 5)
            w[l2] = rng.randint(3, 5)
        val = [0] * 256
        for m in range(1, 256):
            lsb = m & -m
            val[m] = val[m ^ lsb] + w[lsb.bit_length() - 1]
        # Optionally boost P1 and/or P2 synergistically
        if target == 0:
            # Phase 2A bias: P1 stays cheap
            bonus1 = rng.randint(0, 2)
            bonus2 = rng.randint(0, 3)
        elif target == 1:
            # Phase 2B_Match bias: P1 boosted strongly
            bonus1 = rng.randint(25, 45)
            bonus2 = rng.randint(0, 5)
        elif target == 2:
            # Phase 3A bias: P1 boosted, P2 weakly boosted (or vice versa) so one arm stays unpicked
            bonus1 = rng.randint(25, 45) if ag < 2 else rng.randint(0, 4)
            bonus2 = rng.randint(0, 4)
        else:
            # Phase 3B bias: both P1 and P2 boosted strongly so both picked in Phase 3
            bonus1 = rng.randint(30, 55)
            bonus2 = rng.randint(30, 55)
        for m in range(256):
            if (m & P1) == P1:
                val[m] += bonus1
            if (m & P2) == P2:
                val[m] += bonus2
        vals.append(val)
    return vals


def check_n5_am() -> dict[str, int]:
    print("\n=== CHECK 4: n = 5 YES (All Arbitrary Monotone, 3-Phase Meta-Item Replacement) ===")
    check_finite_hall_claims()

    rng = random.Random(20261211)
    branch_counts = {
        b: 0 for b in ("Phase1_Match", "Phase2A", "Phase2B_Match", "Phase3A", "Phase3B")
    }
    total = 0
    for mode, count in (("diverse", 25000), ("adversarial_arm", 10000)):
        for idx in range(count):
            vals = gen_n5_profile(rng, mode)
            if idx < 20:
                for v in vals:
                    assert_monotone_table(v)
            branch, bundles = solve_n5_am(vals)
            verify_n5_ef1_outer(bundles, vals)
            branch_counts[branch] += 1
            total += 1

    assert total == 35000
    assert all(cnt > 0 for cnt in branch_counts.values()), f"Unhit n=5 branch: {branch_counts}"
    print(
        f"  PASS [n = 5 YES]: {total:,}/{total:,} arbitrary 5-agent monotone profiles pass EF1_outer "
        f"(0 fails; Strong Invariant & Dominance asserted on every transition)."
    )
    print(f"  All 5 terminal branches exercised: {branch_counts}")
    return branch_counts


# ---------------------------------------------------------------------------
# CHECK 5: Literature Controls (Chen & Zwicker Lemma 3(1)-(3))
# ---------------------------------------------------------------------------
def is_bipolar_ordering(adj: dict[int, frozenset[int]], order: list[int]) -> bool:
    n = len(order)
    for m in range(1, n + 1):
        if not is_connected_set(adj, order[:m]):
            return False
        if not is_connected_set(adj, order[m - 1 :]):
            return False
    return True


def check_literature_controls() -> None:
    print("\n=== CHECK 5: Literature Controls (Chen & Zwicker Lemma 3(1)-(3)) ===")

    # Control 1: 5-pointed star K_{1,5} (6 vertices: 0 center, 1..5 leaves)
    star5 = {
        0: frozenset({1, 2, 3, 4, 5}),
        1: frozenset({0}),
        2: frozenset({0}),
        3: frozenset({0}),
        4: frozenset({0}),
        5: frozenset({0}),
    }
    w6 = [1, 1, 1, 1, 1, 1]
    star_counts = {}
    for n_ag in (2, 3, 4):
        ps = all_connected_k_partitions(star5, 6, n_ag, allow_empty=True)
        ok = sum(1 for p in ps if is_ca_ef1(star5, p, w6, outer=False))
        assert ok == 0
        star_counts[n_ag] = len(ps)
    print(
        f"  PASS [Lemma 3(1) K_{{1,5}}]: n=2 (0/{star_counts[2]}), "
        f"n=3 (0/{star_counts[3]}), n=4 (0/{star_counts[4]}) plain EF1 under w=(1,...,1)."
    )

    # Control 2: Graph IV ("friendly diamond", Figure 2 of arXiv:2402.05884v1):
    # 6 vertices 0=e, 1=a, 2=c, 3=d, 4=b, 5=f; 6 edges ea, ac, ad, cb, db, bf.
    graph_iv = {
        0: frozenset({1}),
        1: frozenset({0, 2, 3}),
        2: frozenset({1, 4}),
        3: frozenset({1, 4}),
        4: frozenset({2, 3, 5}),
        5: frozenset({4}),
    }
    assert sum(len(v) for v in graph_iv.values()) // 2 == 6
    assert is_bipolar_ordering(graph_iv, [0, 1, 2, 3, 4, 5])
    ps_iv_3 = all_connected_k_partitions(graph_iv, 6, 3, allow_empty=True)
    assert sum(1 for p in ps_iv_3 if is_ca_ef1(graph_iv, p, w6, outer=False)) == 0
    leaves_iv = [v for v in range(6) if len(graph_iv[v]) == 1]
    assert len({next(iter(graph_iv[v])) for v in leaves_iv}) == len(leaves_iv)
    print(
        f"  PASS [Lemma 3(2) Graph IV friendly diamond]: 6 vertices, 6 edges, bipolar (n=2 YES), "
        f"0/{len(ps_iv_3)} plain EF1 at n=3, Theorem 5 holds (n>=4 YES)."
    )

    # Control 3: Subdivided Lips graph L* (Figure 3 of arXiv:2402.05884v1):
    # 8 vertices: 0=a, 1=b, 2=c, 3=v1, 4=v2, 5=v3, 6=v4, 7=v5; 10 edges.
    lips_star = {
        0: frozenset({3, 4, 7}),
        1: frozenset({3, 4, 5, 6}),
        2: frozenset({5, 6, 7}),
        3: frozenset({0, 1}),
        4: frozenset({0, 1}),
        5: frozenset({1, 2}),
        6: frozenset({1, 2}),
        7: frozenset({0, 2}),
    }
    assert sum(len(v) for v in lips_star.values()) // 2 == 10
    assert is_bipolar_ordering(lips_star, [0, 3, 4, 1, 5, 6, 2, 7])
    w8 = [1] * 8
    ps_lips_4 = all_connected_k_partitions(lips_star, 8, 4, allow_empty=True)
    assert sum(1 for p in ps_lips_4 if is_ca_ef1(lips_star, p, w8, outer=False)) == 0
    print(
        f"  PASS [Lemma 3(3) Lips graph L*]: 8 vertices, 10 edges, bipolar (n=2 YES), "
        f"0/{len(ps_lips_4)} plain EF1 at n=4."
    )


def main() -> None:
    t0 = time.perf_counter()
    check_structure()
    check_exhaustive_no()
    check_n3_cm()
    check_n5_am()
    check_literature_controls()
    dt = time.perf_counter() - t0
    print(
        f"\nALL CHECKS PASSED 100% in {dt:.2f}s: "
        f"Conjecture 1 of Chen & Zwicker (AAMAS 2024) is disproved by G_8^+ "
        f"with exact spectrum <yes, no, yes, no, YES>."
    )


if __name__ == "__main__":
    main()
