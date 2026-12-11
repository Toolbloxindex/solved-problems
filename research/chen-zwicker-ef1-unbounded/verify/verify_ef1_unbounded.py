#!/usr/bin/env python3
"""Clean-room exact integer verifier for Unbounded EF1_outer Alternations & Exact Minimum Order 8.

Zero floating-point arithmetic is used in any certificate, partition check, or monotone valuation.
Verifies:
  - Theorem 1: Split-graph family G_k (k = 1..6), exact edge counts, G_1 ~ K_{1,3}, G_2 ~ G_8^+,
    exhaustive plain-EF1 impossibility on G_1..G_3 even n (allowing empty bundles), and
    invariant-checked CM greedy algorithms on G_1..G_6.
  - Theorem 2: Strengthened plain-EF1 Universal Cherry Obstruction (Regime 1 binary, Regime 2 {2,3})
    exhaustively across all 72 cherry graphs (268 pairs) on 4..7 vertices.
  - Theorem 3: Cherry-free n = m - 2 CM algorithm across 6,000 exact monotone valuations.
  - Theorem 4: Exhaustive 996-graph census on 1..7 vertices, exact spectral class distribution,
    40,000 CM algorithm tests (3-sun n=3, G_7^- n=4 and n=3, S(2,2,2) n=4) with full branch coverage,
    exact spanning-subgraph embeddings, exact plain-EF1 integer CA certification of ALL 419/419
    no-pairs (allowing empty bundles), and exhaustive {0..4}^7 weight-bound audit on gi=116 and gi=117.
"""

from __future__ import annotations

import itertools
import random
import time
from collections import Counter, defaultdict, deque


# =============================================================================
# Core exact graph utilities (bitmask representation)
# =============================================================================

def adj_masks(m: int, edges: list[tuple[int, int]]) -> list[int]:
    adj = [0] * m
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def is_connected_mask(adj: list[int], mask: int) -> bool:
    if mask == 0:
        return True
    lsb = mask & -mask
    seen = lsb
    frontier = lsb
    while frontier:
        v_bit = frontier & -frontier
        frontier ^= v_bit
        v = v_bit.bit_length() - 1
        nxt = adj[v] & mask & ~seen
        seen |= nxt
        frontier |= nxt
    return seen == mask


def all_connected_subsets(m: int, adj: list[int]) -> list[int]:
    """Return list of all connected subset bitmasks, including 0 (empty set)."""
    conn = [0]
    for mask in range(1, 1 << m):
        if is_connected_mask(adj, mask):
            conn.append(mask)
    return conn


def outer_vertices_mask(adj: list[int], mask: int) -> list[int]:
    out = []
    tmp = mask
    while tmp:
        bit = tmp & -tmp
        tmp ^= bit
        if is_connected_mask(adj, mask ^ bit):
            out.append(bit.bit_length() - 1)
    return out


def connected_partitions_allow_empty(
    m: int, conn_nonempty: list[int], n: int
) -> list[tuple[int, ...]]:
    """Enumerate all unordered connected n-partitions (as sorted tuples of bitmasks, 0 allowed)."""
    full = (1 << m) - 1
    by_lsb: list[list[int]] = [[] for _ in range(m)]
    for s in conn_nonempty:
        lsb = (s & -s).bit_length() - 1
        by_lsb[lsb].append(s)

    results: list[tuple[int, ...]] = []
    cur: list[int] = []

    def dfs(rem: int, k_left: int) -> None:
        if rem == 0:
            results.append(tuple(sorted(cur + [0] * k_left)))
            return
        if k_left == 0:
            return
        if k_left == 1:
            if rem in conn_set:
                results.append(tuple(sorted(cur + [rem])))
            return
        lsb = (rem & -rem).bit_length() - 1
        for s in by_lsb[lsb]:
            if (s & rem) == s:
                cur.append(s)
                dfs(rem ^ s, k_left - 1)
                cur.pop()

    conn_set = set(conn_nonempty)
    dfs(full, n)
    return results


def ca_check_partition_plain_ef1(weights: list[int], part: tuple[int, ...]) -> bool:
    """Return True iff connected partition satisfies plain EF1 under CA weights."""
    min_val = None
    max_red = 0
    for mask in part:
        s_val = 0
        max_item = 0
        tmp = mask
        while tmp:
            bit = tmp & -tmp
            tmp ^= bit
            w = weights[bit.bit_length() - 1]
            s_val += w
            if w > max_item:
                max_item = w
        if min_val is None or s_val < min_val:
            min_val = s_val
        if mask != 0:
            red = s_val - max_item
            if red > max_red:
                max_red = red
    assert min_val is not None
    return min_val >= max_red


def ca_check_partition_ef1_outer(
    weights: list[int], outer_map: dict[int, list[int]], part: tuple[int, ...]
) -> bool:
    """Return True iff connected partition satisfies EF1_outer under CA weights."""
    min_val = None
    max_red = 0
    for mask in part:
        s_val = 0
        tmp = mask
        while tmp:
            bit = tmp & -tmp
            tmp ^= bit
            s_val += weights[bit.bit_length() - 1]
        if min_val is None or s_val < min_val:
            min_val = s_val
        if mask != 0:
            max_outer = 0
            for u in outer_map[mask]:
                w = weights[u]
                if w > max_outer:
                    max_outer = w
            red = s_val - max_outer
            if red > max_red:
                max_red = red
    assert min_val is not None
    return min_val >= max_red


def has_ca_plain_ef1(weights: list[int], parts: list[tuple[int, ...]]) -> bool:
    for p in parts:
        if ca_check_partition_plain_ef1(weights, p):
            return True
    return False


def has_ca_ef1_outer(
    weights: list[int], outer_map: dict[int, list[int]], parts: list[tuple[int, ...]]
) -> bool:
    for p in parts:
        if ca_check_partition_ef1_outer(weights, outer_map, p):
            return True
    return False


def check_cm_ef1_outer(m: int, adj: list[int], v_fn, bundles: list[int], require_nonempty: bool = True) -> bool:
    full = (1 << m) - 1
    seen = 0
    vals = []
    reds = []
    for b in bundles:
        if require_nonempty and b == 0:
            return False
        if seen & b:
            return False
        seen |= b
        if not is_connected_mask(adj, b):
            return False
        vals.append(v_fn(b))
        if b != 0:
            outs = outer_vertices_mask(adj, b)
            assert outs, "Every nonempty connected set has an outer vertex"
            reds.append(min(v_fn(b ^ (1 << x)) for x in outs))
    if seen != full:
        return False
    min_v = min(vals)
    max_r = max(reds) if reds else 0
    return min_v >= max_r


# =============================================================================
# Graph isomorphism, canonical labeling, traceability, bipolarity, cherries
# =============================================================================

def canonical_key(m: int, adj: list[int]) -> int:
    """Exact canonical upper-triangular adjacency bitstring via degree/2-hop refinement."""
    # Partition vertices by (deg, sorted neighbor degs) to speed up permutation search
    degs = [adj[v].bit_count() for v in range(m)]
    sigs = [
        (degs[v], tuple(sorted(degs[u] for u in range(m) if (adj[v] >> u) & 1)))
        for v in range(m)
    ]
    groups_map: dict[tuple, list[int]] = defaultdict(list)
    for v, sig in enumerate(sigs):
        groups_map[sig].append(v)
    ordered_groups = [groups_map[k] for k in sorted(groups_map)]

    # Generate permutations within each refined color class
    group_perms = [list(itertools.permutations(g)) for g in ordered_groups]
    best = None
    for prod in itertools.product(*group_perms):
        perm = [v for grp in prod for v in grp]
        code = 0
        for i in range(m):
            ai = adj[perm[i]]
            for j in range(i + 1, m):
                code = (code << 1) | ((ai >> perm[j]) & 1)
        if best is None or code < best:
            best = code
    assert best is not None
    return best


def generate_connected_graphs(max_m: int) -> dict[int, list[list[int]]]:
    """Inductively generate all non-isomorphic connected graphs for 1 <= m <= max_m."""
    by_m: dict[int, list[list[int]]] = {1: [[0]]}
    for m in range(2, max_m + 1):
        seen: dict[int, list[int]] = {}
        for prev_adj in by_m[m - 1]:
            # Attach vertex m-1 to every nonempty subset of {0, ..., m-2}
            for nbr_mask in range(1, 1 << (m - 1)):
                new_adj = list(prev_adj) + [nbr_mask]
                tmp = nbr_mask
                bit_new = 1 << (m - 1)
                while tmp:
                    b = tmp & -tmp
                    tmp ^= b
                    new_adj[b.bit_length() - 1] |= bit_new
                key = canonical_key(m, new_adj)
                if key not in seen:
                    seen[key] = new_adj
        # Sort deterministically by canonical key
        by_m[m] = [seen[k] for k in sorted(seen)]
    return by_m


def is_traceable(m: int, adj: list[int]) -> bool:
    """Exact Held-Karp DP for Hamiltonian path."""
    if m <= 1:
        return True
    full = (1 << m) - 1
    # dp[mask] = bitmask of valid endpoints of a Hamiltonian path on mask
    dp = [0] * (1 << m)
    for v in range(m):
        dp[1 << v] = 1 << v
    for mask in range(1, 1 << m):
        ends = dp[mask]
        if not ends:
            continue
        rem = full ^ mask
        # For each endpoint u in ends, extend to neighbors w in rem
        tmp = ends
        while tmp:
            b = tmp & -tmp
            tmp ^= b
            u = b.bit_length() - 1
            nxt = adj[u] & rem
            while nxt:
                wb = nxt & -nxt
                nxt ^= wb
                dp[mask | wb] |= wb
    return dp[full] != 0


def has_bipolar_ordering(m: int, adj: list[int]) -> bool:
    """Exact subset-lattice BFS deciding if G admits a bipolar ordering (st-numbering)."""
    if m <= 2:
        return True
    full = (1 << m) - 1
    conn = [is_connected_mask(adj, mask) for mask in range(1 << m)]
    # A bipolar ordering exists iff there is a chain 0 -> {v1} -> {v1,v2} -> ... -> full
    # where every prefix P and complement full ^ P are connected.
    visited = [False] * (1 << m)
    q = deque()
    for v in range(m):
        p = 1 << v
        if conn[p] and conn[full ^ p]:
            visited[p] = True
            q.append(p)
    while q:
        p = q.popleft()
        if p == full:
            return True
        rem = full ^ p
        tmp = rem
        while tmp:
            b = tmp & -tmp
            tmp ^= b
            np = p | b
            if not visited[np] and conn[np] and conn[full ^ np]:
                visited[np] = True
                q.append(np)
    return False


def find_cherry(m: int, adj: list[int]) -> tuple[int, int, int] | None:
    """Return (u, a, b) with N(a) = N(b) = {u} if G has a cherry, else None."""
    by_nbr: dict[int, list[int]] = defaultdict(list)
    for v in range(m):
        if adj[v].bit_count() == 1:
            u = adj[v].bit_length() - 1
            by_nbr[u].append(v)
    for u, leaves in sorted(by_nbr.items()):
        if len(leaves) >= 2:
            return (u, leaves[0], leaves[1])
    return None


def find_spanning_embedding(m: int, sub_adj: list[int], sup_adj: list[int]) -> tuple[int, ...] | None:
    """Return bijection perm: V(sub) -> V(sup) with E(sub) <= E(sup), or None."""
    sub_degs = [sub_adj[v].bit_count() for v in range(m)]
    sup_degs = [sup_adj[v].bit_count() for v in range(m)]
    order = sorted(range(m), key=lambda v: -sub_degs[v])
    used = [False] * m
    mapping = [-1] * m

    def bt(idx: int) -> bool:
        if idx == m:
            return True
        u = order[idx]
        du = sub_degs[u]
        # Already mapped neighbors of u in sub
        mapped_nbrs = [mapping[w] for w in range(m) if ((sub_adj[u] >> w) & 1) and mapping[w] != -1]
        for cand in range(m):
            if used[cand] or sup_degs[cand] < du:
                continue
            ok = True
            for mn in mapped_nbrs:
                if not ((sup_adj[cand] >> mn) & 1):
                    ok = False
                    break
            if not ok:
                continue
            mapping[u] = cand
            used[cand] = True
            if bt(idx + 1):
                return True
            used[cand] = False
            mapping[u] = -1
        return False

    if bt(0):
        return tuple(mapping)
    return None


def are_isomorphic(m: int, adj1: list[int], adj2: list[int]) -> bool:
    return canonical_key(m, adj1) == canonical_key(m, adj2)


# =============================================================================
# Exact integer CM valuation generators (zero floating point)
# =============================================================================

def make_cm_oracle(m: int, family: str, rng: random.Random):
    """Return an exact integer CM valuation function v(mask) -> int on subsets of {0..m-1}."""
    if family == "small_ca":
        w = [rng.randint(0, 12) for _ in range(m)]
        return lambda mask: sum(w[i] for i in range(m) if (mask >> i) & 1)
    elif family == "heavy_ca":
        w = [rng.choice([0, 1, 2, 5, 13, 37, 100, 300, 1000]) for _ in range(m)]
        return lambda mask: sum(w[i] for i in range(m) if (mask >> i) & 1)
    elif family == "supermod_sq":
        w = [rng.randint(0, 8) for _ in range(m)]
        return lambda mask: (sum(w[i] for i in range(m) if (mask >> i) & 1)) ** 2
    elif family == "submod_cap":
        w = [rng.randint(1, 15) for _ in range(m)]
        cap = rng.randint(5, max(6, sum(w) // 2))
        return lambda mask: min(cap, sum(w[i] for i in range(m) if (mask >> i) & 1))
    elif family == "max_ca":
        k_terms = rng.randint(2, 4)
        ws = [[rng.randint(0, 10) for _ in range(m)] for _ in range(k_terms)]
        return lambda mask: max(sum(w[i] for i in range(m) if (mask >> i) & 1) for w in ws)
    elif family == "min_ca":
        k_terms = rng.randint(2, 4)
        ws = [[rng.randint(0, 10) for _ in range(m)] for _ in range(k_terms)]
        return lambda mask: min(sum(w[i] for i in range(m) if (mask >> i) & 1) for w in ws)
    elif family == "synergy":
        w = [rng.randint(0, 10) for _ in range(m)]
        # Non-submodular, non-supermodular: additive + positive bonuses on random subsets
        bonuses = [(rng.randint(1, (1 << m) - 1), rng.randint(1, 25)) for _ in range(rng.randint(3, 8))]
        def val(mask: int) -> int:
            base = sum(w[i] for i in range(m) if (mask >> i) & 1)
            for req, b in bonuses:
                if (mask & req) == req:
                    base += b
            return base
        return val
    elif family == "tie_cliff":
        w = [rng.choice([0, 1, 1, 2, 2, 5]) for _ in range(m)]
        thresh = rng.randint(1, max(2, sum(w) // 2))
        bump = rng.choice([0, 3, 10, 50])
        def val(mask: int) -> int:
            s = sum(w[i] for i in range(m) if (mask >> i) & 1)
            return s + (bump if s >= thresh else 0)
        return val
    elif family == "monotone_lattice":
        assert m <= 8, "Full lattice only for m <= 8"
        table = [0] * (1 << m)
        for mask in range(1, 1 << m):
            # Lower bound is max over removing 1 bit
            lb = 0
            tmp = mask
            while tmp:
                b = tmp & -tmp
                tmp ^= b
                if table[mask ^ b] > lb:
                    lb = table[mask ^ b]
            inc = rng.choice([0, 0, 0, 1, 2, 5, 11])
            table[mask] = lb + inc
        return lambda mask: table[mask]
    else:
        raise ValueError(f"Unknown family: {family}")


# =============================================================================
# Part A: Split-Graph Family G_k (Definition 2.6 & Theorem 1)
# =============================================================================

def build_Gk(k: int) -> tuple[int, list[tuple[int, int]], list[int]]:
    """Construct G_k per Definition 2.6: |V| = 4k, |E| = 4k^2 - 3k + 2."""
    m = 4 * k
    K = list(range(2 * k - 1))
    z = 2 * k - 2
    hz = 2 * k - 1
    edges: set[tuple[int, int]] = set()

    def add_e(u: int, v: int) -> None:
        edges.add((min(u, v), max(u, v)))

    # (i) Clique K
    for i in range(len(K)):
        for j in range(i + 1, len(K)):
            add_e(K[i], K[j])
    # (ii) Pendant edge {h_z, z}
    add_e(hz, z)
    # (iii) For 0 <= r <= k-2: y_{r,1} to S_r u {x_{r,1}}, y_{r,2} to S_r u {x_{r,2}}
    for r in range(k - 1):
        xr1, xr2 = 2 * r, 2 * r + 1
        yr1, yr2 = 2 * k + 2 * r, 2 * k + 2 * r + 1
        for s in range(2 * r):
            add_e(yr1, s)
            add_e(yr2, s)
        add_e(yr1, xr1)
        add_e(yr2, xr2)
    # (iv) For r = k-1: both y_{k-1,1}, y_{k-1,2} to every vertex of K
    y_u1, y_u2 = 2 * k + 2 * (k - 1), 2 * k + 2 * (k - 1) + 1
    for x in K:
        add_e(y_u1, x)
        add_e(y_u2, x)

    edge_list = sorted(edges)
    adj = adj_masks(m, edge_list)
    return m, edge_list, adj


def gk_witness_weight(k: int, j: int) -> list[int]:
    """Return w^{(k, j)} from Theorem 1 Part 1 (0 <= j <= k-1, n = 2j + 2)."""
    m = 4 * k
    if j == k - 1:
        return [1] * m
    w = [0] * m
    # S_j = {0, ..., 2j-1}
    for v in range(2 * j):
        w[v] = 3
    # H_j = {h_z} u U_0 u ... u U_j
    w[2 * k - 1] = 3
    for t in range(j + 1):
        w[2 * k + 2 * t] = 3
        w[2 * k + 2 * t + 1] = 3
    # Q_j = {x_{j,1}, x_{j,2}, z}
    w[2 * j] = 1
    w[2 * j + 1] = 1
    w[2 * k - 2] = 1
    return w


def exact_bnb_plain_ef1_gk(m: int, adj: list[int], weights: list[int], n: int) -> tuple[bool, int]:
    """Exact branch-and-bound over ALL connected n-partitions (allowing empty bundles).

    Returns (exists_plain_ef1, search_nodes).
    Uses exact sound pruning: if a partial assignment already has an assigned bundle A_a
    with w(A_a) < red(A_b) for another assigned bundle A_b, no extension can be plain EF1.
    """
    conn = [s for s in range(1, 1 << m) if is_connected_mask(adj, s)]
    conn_set = set(conn)
    w_sum = [0] * (1 << m)
    w_red = [0] * (1 << m)
    for s in conn:
        sv = 0
        mx = 0
        tmp = s
        while tmp:
            b = tmp & -tmp
            tmp ^= b
            wv = weights[b.bit_length() - 1]
            sv += wv
            if wv > mx:
                mx = wv
        w_sum[s] = sv
        w_red[s] = sv - mx

    by_lsb: list[list[int]] = [[] for _ in range(m)]
    for s in conn:
        by_lsb[(s & -s).bit_length() - 1].append(s)

    full = (1 << m) - 1
    nodes = 0

    def dfs(rem: int, k_left: int, cur_min: int, cur_max_red: int) -> bool:
        nonlocal nodes
        nodes += 1
        if cur_min < cur_max_red:
            return False
        if rem == 0:
            # Remaining k_left bundles are empty (value 0)
            final_min = 0 if k_left > 0 else cur_min
            return final_min >= cur_max_red
        if k_left == 0:
            return False
        if k_left == 1:
            if rem not in conn_set:
                return False
            fmin = min(cur_min, w_sum[rem])
            fmax = max(cur_max_red, w_red[rem])
            return fmin >= fmax
        lsb = (rem & -rem).bit_length() - 1
        for s in by_lsb[lsb]:
            if (s & rem) == s:
                nmin = min(cur_min, w_sum[s])
                nmax = max(cur_max_red, w_red[s])
                if nmin >= nmax:
                    if dfs(rem ^ s, k_left - 1, nmin, nmax):
                        return True
        return False

    found = dfs(full, n, 10**18, 0)
    return found, nodes


def gk_cm_odd_algo(k: int, r: int, adj: list[int], v_fn) -> list[int]:
    """Exact constructive CM algorithm from Theorem 1 Part 2 (n = 2r+1, 1 <= r <= k-1).

    Explicitly asserts invariants (I1)-(I4) at EVERY step.
    """
    m = 4 * k
    n = 2 * r + 1
    z = 2 * k - 2
    hz = 2 * k - 1
    K_set = set(range(2 * k - 1))

    # Build pairs (w, p(w))
    pairs: list[tuple[int, int]] = [(hz, z)]
    for t in range(r):
        pairs.append((2 * k + 2 * t, 2 * t))
        pairs.append((2 * k + 2 * t + 1, 2 * t + 1))
    # Sort by v({w}) nondecreasing
    pairs.sort(key=lambda wp: (v_fn(1 << wp[0]), wp[0]))

    ws = [wp[0] for wp in pairs]
    ps = [wp[1] for wp in pairs]
    iz = ws.index(hz)

    B = [1 << ws[i] for i in range(n)]
    U = set(range(m)) - set(ws)
    F_set = set(range(2 * r, 2 * k - 2))
    W0_set = set(range(2 * k + 2 * r, 4 * k))

    def check_invariants() -> None:
        I_avail = {i for i in range(n) if ps[i] in U}
        W_cur = W0_set & U
        F_cur = F_set & U
        orphaned = {i for i in range(n) if B[i].bit_count() == 1 and ps[i] not in U}
        # (I1)
        for i in range(n):
            has_p = bool((B[i] >> ps[i]) & 1)
            assert (B[i].bit_count() >= 2) == has_p, "I1 failed (size>=2 iff p_i in B_i)"
            if B[i].bit_count() >= 2:
                assert any((B[i] >> x) & 1 for x in K_set), "I1 failed (K intersection)"
        # (I2)
        if W_cur or F_cur:
            assert not orphaned, "I2 failed (orphaned while W u F nonempty)"
        if W_cur:
            for x in F_set - F_cur:
                assert (B[iz] >> x) & 1, "I2 failed (F \\ F_cur not in B_{i_z})"
        # (I3)
        for i in orphaned:
            for j in I_avail:
                assert j < i, "I3 failed (j < i)"
        # (I4)
        for i in range(n):
            assert is_connected_mask(adj, B[i]), "I4 failed (disconnected bundle)"

    check_invariants()

    while U:
        I_avail = {i for i in range(n) if ps[i] in U}
        W_cur = W0_set & U
        F_cur = F_set & U
        orphaned = {i for i in range(n) if B[i].bit_count() == 1 and ps[i] not in U}

        min_val = min(v_fn(B[i]) for i in range(n))
        non_orphaned_mins = [i for i in range(n) if i not in orphaned and v_fn(B[i]) == min_val]
        assert non_orphaned_mins, "No non-orphaned global minimizer found!"
        c = non_orphaned_mins[0]

        if B[c].bit_count() == 1:
            # Rule 1
            u_s = ps[c]
            assert u_s in U
        else:
            # Rule 2a: neighbor in W_cur
            nbr_mask = 0
            tmp = B[c]
            while tmp:
                b = tmp & -tmp
                tmp ^= b
                nbr_mask |= adj[b.bit_length() - 1]
            w_nbrs = [y for y in sorted(W_cur) if (nbr_mask >> y) & 1]
            if w_nbrs:
                u_s = w_nbrs[0]
            elif W_cur:
                # Rule 2b
                y = min(W_cur)
                t = (y - 2 * k) // 2
                sigma = (y - 2 * k) % 2
                assert r <= t <= k - 2
                u_s = 2 * t + sigma
                assert u_s in F_cur
            elif F_cur:
                # Rule 2c
                u_s = min(F_cur)
            else:
                # Rule 2d
                i_max = max(I_avail)
                u_s = ps[i_max]
                assert u_s in U

        B[c] |= 1 << u_s
        U.remove(u_s)
        check_invariants()

    return B


def gk_cm_tail_algo(k: int, n: int, adj: list[int], v_fn) -> list[int]:
    """Exact constructive CM algorithm from Theorem 1 Part 3 (n >= 2k + 1)."""
    m = 4 * k
    if n >= m:
        return [1 << i for i in range(m)] + [0] * (n - m)

    d = n - (2 * k + 1)
    assert 0 <= d <= 2 * k - 1
    z = 2 * k - 2
    hz = 2 * k - 1

    # Pair 2k-1 non-universal vertices with private hubs exhausting K
    pairs: list[tuple[int, int]] = [(hz, z)]
    for t in range(k - 1):
        pairs.append((2 * k + 2 * t, 2 * t))
        pairs.append((2 * k + 2 * t + 1, 2 * t + 1))
    pairs.sort(key=lambda wp: (v_fn(1 << wp[0]), wp[0]))

    ws = [wp[0] for wp in pairs]
    ps = [wp[1] for wp in pairs]
    y_u1, y_u2 = 4 * k - 2, 4 * k - 1

    B: list[int] = [1 << ws[i] for i in range(2 * k - 1)]
    B.append(1 << y_u1)
    B.append(1 << y_u2)
    for idx_m in range(1, d + 1):
        B.append(1 << ps[2 * k - 1 - idx_m])
    assert len(B) == n

    U = set(ps[: 2 * k - 1 - d])
    while U:
        I_avail = {i for i in range(2 * k - 1) if ps[i] in U}
        orphaned = {i for i in range(2 * k - 1) if B[i].bit_count() == 1 and ps[i] not in U}
        for i in orphaned:
            for j in I_avail:
                assert j < i, "Part 3 index-order invariant failed"
        min_val = min(v_fn(B[i]) for i in range(n))
        non_orphaned_mins = [i for i in range(n) if i not in orphaned and v_fn(B[i]) == min_val]
        assert non_orphaned_mins
        c = non_orphaned_mins[0]
        if c in I_avail:
            u_s = ps[c]
        else:
            i_max = max(I_avail)
            assert i_max != c
            u_s = ps[i_max]
        B[c] |= 1 << u_s
        U.remove(u_s)
        assert is_connected_mask(adj, B[c])

    return B


# =============================================================================
# Part B: Theorem 3 (Cherry-free n = m - 2 CM algorithm)
# =============================================================================

def cherry_free_nm2_algo(m: int, adj: list[int], v_fn) -> list[int]:
    """Constructive CM EF1_outer allocation for cherry-free connected G at n = m - 2."""
    verts = sorted(range(m), key=lambda u: (v_fn(1 << u), u))
    v1, v2, v3 = verts[0], verts[1], verts[2]

    # Case 1: look for vertex-disjoint edges {v1, y1} and {v2, y2}
    disjoint_pair = None
    for y1 in range(m):
        if y1 != v2 and ((adj[v1] >> y1) & 1):
            for y2 in range(m):
                if y2 not in (v1, y1) and ((adj[v2] >> y2) & 1):
                    disjoint_pair = (y1, y2)
                    break
            if disjoint_pair is not None:
                break

    if disjoint_pair is not None:
        y1, y2 = disjoint_pair
        b1 = (1 << v1) | (1 << y1)
        if v_fn(b1) >= v_fn(1 << v2):
            b2 = (1 << v2) | (1 << y2)
            used = {v1, y1, v2, y2}
            return [b1, b2] + [1 << u for u in range(m) if u not in used]
        else:
            # Find neighbor z outside {v1, y1}
            nbrs = (adj[v1] | adj[y1]) & ~b1
            assert nbrs != 0
            z = (nbrs & -nbrs).bit_length() - 1
            t_mask = b1 | (1 << z)
            used = {v1, y1, z}
            return [t_mask] + [1 << u for u in range(m) if u not in used]

    # Case 2: no disjoint edges; v1 ~ v2 guaranteed
    assert (adj[v1] >> v2) & 1
    b12 = (1 << v1) | (1 << v2)
    if v_fn(b12) <= v_fn(1 << v3):
        nbrs = (adj[v1] | adj[v2]) & ~b12
        assert nbrs != 0
        z = (nbrs & -nbrs).bit_length() - 1
        t_mask = b12 | (1 << z)
        used = {v1, v2, z}
        return [t_mask] + [1 << u for u in range(m) if u not in used]
    else:
        nbr3 = adj[v3] & ~b12
        assert nbr3 != 0
        y3 = (nbr3 & -nbr3).bit_length() - 1
        b3 = (1 << v3) | (1 << y3)
        used = {v1, v2, v3, y3}
        return [b12, b3] + [1 << u for u in range(m) if u not in used]


# =============================================================================
# Part C: Constructive CM Algorithms for Theorem 4
# =============================================================================

def lemma34_realloc(
    P: int, q: int, a1: int, b1: int, a2: int, b2: int, v_fn
) -> tuple[list[int], str]:
    """Lemma 3.4: 4-bundle reallocation helper."""
    X = P | (1 << q)
    beta = v_fn(P)
    va1 = v_fn(1 << a1)
    va2 = v_fn(1 << a2)
    vb1 = v_fn(1 << b1)
    vb2 = v_fn(1 << b2)
    vq = v_fn(1 << q)
    assert beta < vb1 and beta < vb2
    assert max(va1, va2) > beta or vq >= beta

    if va1 <= beta and va2 <= beta:
        return [P, 1 << q, (1 << a1) | (1 << b1), (1 << a2) | (1 << b2)], "L34_c1"
    if va1 <= beta < va2:
        return [X, (1 << a1) | (1 << b1), 1 << a2, 1 << b2], "L34_c2"
    if va2 <= beta < va1:
        return [X, 1 << a1, 1 << b1, (1 << a2) | (1 << b2)], "L34_c3"
    # va1 > beta and va2 > beta
    M = min(va1, vb1, va2, vb2)
    if v_fn(X) < M:
        return [X | (1 << a1), 1 << b1, 1 << a2, 1 << b2], "L34_c4a"
    if min(va1, vb1) == M:
        return [X, (1 << a1) | (1 << b1), 1 << a2, 1 << b2], "L34_c4b1"
    return [X, 1 << a1, 1 << b1, (1 << a2) | (1 << b2)], "L34_c4b2"


def three_sun_n3_algo(v_fn) -> list[int]:
    """Constructive CM algorithm for 3-sun at n = 3 (vertices 0,1,2=hubs K3, 3,4,5=leaves)."""
    pairs = [(3, 0), (4, 1), (5, 2)]
    pairs.sort(key=lambda wp: (v_fn(1 << wp[0]), wp[0]))
    ws = [p[0] for p in pairs]
    ps = [p[1] for p in pairs]
    B = [1 << ws[i] for i in range(3)]
    U = set(ps)
    for _ in range(3):
        I_avail = {i for i in range(3) if ps[i] in U}
        orphaned = {i for i in range(3) if B[i].bit_count() == 1 and ps[i] not in U}
        min_v = min(v_fn(B[i]) for i in range(3))
        c = next(i for i in range(3) if i not in orphaned and v_fn(B[i]) == min_v)
        if B[c].bit_count() == 1:
            u_s = ps[c]
        else:
            u_s = ps[max(I_avail)]
        B[c] |= 1 << u_s
        U.remove(u_s)
    return B


def g7_minus_n4_algo(v_fn) -> tuple[list[int], str]:
    """Constructive CM Proof (I): G_7^- at n = 4.

    Vertex labeling: 0=a, 1=b, 2=c, 3=l_a, 4=l_b, 5=l_c, 6=u.
    Edges: (0,1),(0,2),(0,3),(0,6),(1,4),(1,6),(2,5),(2,6).
    """
    a, b, c, la, lb, lc, u = 0, 1, 2, 3, 4, 5, 6
    if v_fn(1 << lb) > v_fn(1 << lc):
        b, c = c, b
        lb, lc = lc, lb

    B = [1 << la, 1 << lb, 1 << lc, 1 << u]
    ps = [a, b, c]
    ls = [la, lb, lc]
    U = {a, b, c}

    for _ in range(3):
        I_avail = [i for i in range(3) if ps[i] in U]
        m_max = max(v_fn(1 << ls[i]) for i in I_avail)
        min_v = min(v_fn(B[k]) for k in range(4))

        chosen = None
        for k in range(4):
            if v_fn(B[k]) != min_v:
                continue
            if k in I_avail:
                chosen = (k, ps[k])
                break
            elif k == 3 or ((B[k] >> a) & 1):
                i_star = max(I_avail, key=lambda i: (v_fn(1 << ls[i]), i))
                chosen = (k, ps[i_star])
                break
            elif B[k] in ((1 << lb) | (1 << b), (1 << lc) | (1 << c)) and (a in U) and v_fn(1 << la) >= m_max:
                chosen = (k, a)
                break

        if chosen is None:
            # Must be one of Stuck Cases X, Y1, Y2
            vb = v_fn((1 << lb) | (1 << b))
            if U == {a, c}:
                alloc, sub = lemma34_realloc((1 << lb) | (1 << b), u, a, la, c, lc, v_fn)
                return alloc, f"StuckX_{sub}"
            elif U == {c} and ((B[0] >> a) & 1):
                if v_fn(1 << c) <= vb:
                    return [(1 << la) | (1 << a), (1 << lb) | (1 << b), 1 << lc, (1 << u) | (1 << c)], "StuckY1a"
                else:
                    return [(1 << la) | (1 << a), (1 << lb) | (1 << b) | (1 << u), 1 << lc, 1 << c], "StuckY1b"
            elif U == {c} and ((B[3] >> a) & 1):
                if v_fn((1 << u) | (1 << c)) <= vb:
                    return [1 << la, (1 << lb) | (1 << b), 1 << lc, (1 << a) | (1 << u) | (1 << c)], "StuckY2a"
                elif v_fn(1 << a) <= vb:
                    return [(1 << la) | (1 << a), (1 << lb) | (1 << b), 1 << lc, (1 << u) | (1 << c)], "StuckY2b"
                else:
                    alloc, sub = lemma34_realloc((1 << lb) | (1 << b), u, a, la, c, lc, v_fn)
                    return alloc, f"StuckY2c_{sub}"
            else:
                raise AssertionError(f"Unexpected stuck state: B={B}, U={U}")
        k, vtx = chosen
        B[k] |= 1 << vtx
        U.remove(vtx)

    return B, "Greedy"


def g7_minus_n3_algo(v_fn) -> tuple[list[int], str]:
    """Constructive CM Proof (II): G_7^- at n = 3."""
    a, b, c, la, lb, lc, u = 0, 1, 2, 3, 4, 5, 6
    if v_fn(1 << lb) > v_fn(1 << lc):
        b, c = c, b
        lb, lc = lc, lb

    B = [1 << la, 1 << lb, 1 << lc]
    ps = [a, b, c]
    ls = [la, lb, lc]
    U = {a, b, c, u}

    for _ in range(4):
        I_avail = [i for i in range(3) if ps[i] in U]
        m_max = max(v_fn(1 << ls[i]) for i in I_avail) if I_avail else -1
        min_v = min(v_fn(B[k]) for k in range(3))

        chosen = None
        for k in range(3):
            if v_fn(B[k]) != min_v:
                continue
            if k in I_avail:
                chosen = (k, ps[k])
                break
            elif B[k].bit_count() >= 2 and (u in U):
                chosen = (k, u)
                break
            elif (u not in U) and (((B[k] >> u) & 1) or ((B[k] >> a) & 1)):
                i_star = max(I_avail, key=lambda i: (v_fn(1 << ls[i]), i))
                chosen = (k, ps[i_star])
                break
            elif (
                (u not in U)
                and B[k] in ((1 << lb) | (1 << b), (1 << lc) | (1 << c))
                and (a in U)
                and v_fn(1 << la) >= m_max
            ):
                chosen = (k, a)
                break

        if chosen is None:
            assert U == {c} and B[0] == ((1 << la) | (1 << a) | (1 << u)) and B[1] == ((1 << lb) | (1 << b))
            if v_fn((1 << la) | (1 << a) | (1 << c)) >= v_fn((1 << lb) | (1 << b)):
                return [(1 << la) | (1 << a) | (1 << c), (1 << lb) | (1 << b) | (1 << u), 1 << lc], "StuckA"
            else:
                return [(1 << la) | (1 << a) | (1 << c) | (1 << u), (1 << lb) | (1 << b), 1 << lc], "StuckB"
        k, vtx = chosen
        B[k] |= 1 << vtx
        U.remove(vtx)

    return B, "Greedy"


def s222_n4_algo(v_fn) -> tuple[list[int], str]:
    """Constructive CM Proof (III): S(2,2,2) at n = 4.

    Vertices: 0=c, 1=m1, 2=m2, 3=m3, 4=l1, 5=l2, 6=l3 with edges (0,1),(0,2),(0,3),(1,4),(2,5),(3,6).
    """
    c = 0
    legs = [(1, 4), (2, 5), (3, 6)]
    legs.sort(key=lambda ml: (v_fn(1 << ml[1]), ml[1]))
    (m1, l1), (m2, l2), (m3, l3) = legs

    def finish_branch_a_tail(tag_prefix: str) -> tuple[list[int], str]:
        # State: {c, m3}, {l1, m1}, {l2}, {l3} with U = {m2}
        b_cm3 = (1 << c) | (1 << m3)
        b_l1m1 = (1 << l1) | (1 << m1)
        v_cm3, v_l1m1, v_l2 = v_fn(b_cm3), v_fn(b_l1m1), v_fn(1 << l2)
        mn = min(v_cm3, v_l1m1, v_l2)
        if v_cm3 == mn:
            return [b_cm3 | (1 << m2), b_l1m1, 1 << l2, 1 << l3], f"{tag_prefix}_cm3"
        if v_l2 == mn:
            return [b_cm3, b_l1m1, (1 << l2) | (1 << m2), 1 << l3], f"{tag_prefix}_l2"
        # beta = v({l1, m1}) < v({c, m3}), v({l2}), v({l3})
        beta = v_l1m1
        if v_fn(1 << m2) <= beta:
            return [b_cm3, b_l1m1, (1 << l2) | (1 << m2), 1 << l3], f"{tag_prefix}_m2le"
        alloc, sub = lemma34_realloc(b_l1m1, c, m2, l2, m3, l3, v_fn)
        return alloc, f"{tag_prefix}_m2gt_{sub}"

    if v_fn(1 << c) <= v_fn(1 << l1):
        # Branch A
        b_cm3 = (1 << c) | (1 << m3)
        if v_fn(b_cm3) <= v_fn(1 << l1):
            b_cm32 = b_cm3 | (1 << m2)
            if v_fn(b_cm32) <= v_fn(1 << l1):
                return [b_cm32 | (1 << m1), 1 << l1, 1 << l2, 1 << l3], "A_c3"
            else:
                return [b_cm32, (1 << l1) | (1 << m1), 1 << l2, 1 << l3], "A_c2l1"
        else:
            return finish_branch_a_tail("A_tail")
    else:
        # Branch B: {l1} takes m1
        b_l1m1 = (1 << l1) | (1 << m1)
        v_l1m1, v_c, v_l2 = v_fn(b_l1m1), v_fn(1 << c), v_fn(1 << l2)
        mu2 = min(v_l1m1, v_c, v_l2)
        if v_c == mu2:
            # Subcase B1
            return finish_branch_a_tail("B1")
        elif v_l2 == mu2:
            # Subcase B2: {l2} takes m2, U = {m3}
            b_l2m2 = (1 << l2) | (1 << m2)
            v_l2m2 = v_fn(b_l2m2)
            v_l3 = v_fn(1 << l3)
            gmin = min(v_l1m1, v_l2m2, v_c, v_l3)
            if v_c == gmin:
                return [b_l1m1, b_l2m2, (1 << c) | (1 << m3), 1 << l3], "B2_c"
            if v_l3 == gmin:
                return [b_l1m1, b_l2m2, 1 << c, (1 << l3) | (1 << m3)], "B2_l3"
            if v_l1m1 <= v_l2m2:
                alpha = v_l1m1
                a_leg, b_leg = b_l1m1, b_l2m2
            else:
                alpha = v_l2m2
                a_leg, b_leg = b_l2m2, b_l1m1
            if v_fn(1 << m3) <= alpha:
                return [a_leg, b_leg, (1 << c) | (1 << m3), 1 << l3], "B2_m3le"
            else:
                return [a_leg | (1 << c), b_leg, 1 << m3, 1 << l3], "B2_m3gt"
        else:
            # Subcase B3: v({l1, m1}) = mu2 < v({c}), v({l2})
            alloc, sub = lemma34_realloc(b_l1m1, c, m2, l2, m3, l3, v_fn)
            return alloc, f"B3_{sub}"


# =============================================================================
# Part D: Deterministic Plain-EF1 CA witness finder for cherry-free no-pairs
# =============================================================================

def cherry_plain_ef1_witness(m: int, cherry: tuple[int, int, int], n: int) -> list[int]:
    """Exact closed-form plain-EF1 CA witness from strengthened Theorem 2."""
    u, a, b = cherry
    if n <= m // 2:
        # Regime 1: binary weight vector of total weight 2n
        w = [0] * m
        w[u] = w[a] = w[b] = 1
        need = 2 * n - 3
        for v in range(m):
            if v not in (u, a, b) and need > 0:
                w[v] = 1
                need -= 1
        assert sum(w) == 2 * n
        return w
    else:
        # Strengthened Regime 2: w(a)=w(b)=2, w(rest)=3
        w = [3] * m
        w[a] = 2
        w[b] = 2
        return w


def find_plain_ef1_ca_witness(
    m: int, adj: list[int], parts: list[tuple[int, ...]], n: int, rng: random.Random
) -> list[int]:
    """Find an exact integer CA weight vector blocking plain connected EF1 on all parts."""
    # 1. Try all binary vectors {0, 1}^m (at most 128 for m <= 7)
    for mask in range(1, 1 << m):
        w = [(mask >> i) & 1 for i in range(m)]
        if not has_ca_plain_ef1(w, parts):
            return w

    # 2. Try {0, 1, 2}^m for m <= 6 or structured small weights for m = 7
    if m <= 6:
        for w_t in itertools.product((0, 1, 2), repeat=m):
            if any(w_t):
                w = list(w_t)
                if not has_ca_plain_ef1(w, parts):
                    return w

    # 3. Try degree-based and small ternary/quaternary random pools (deterministic rng)
    degs = [adj[i].bit_count() for i in range(m)]
    candidates = [
        degs,
        [1 if d == 1 else 2 for d in degs],
        [2 if d == 1 else 3 for d in degs],
        [3 if d == 1 else 1 for d in degs],
        [3 if d == 1 else (1 if d >= 3 else 0) for d in degs],
        [3, 5, 11, 5, 4, 13, 5][:m],
    ]
    for w in candidates:
        if len(w) == m and not has_ca_plain_ef1(w, parts):
            return w

    # 4. All {0, 1, 2}^7 (only 2187 vectors, very fast!)
    for w_t in itertools.product((0, 1, 2), repeat=m):
        if any(w_t):
            w = list(w_t)
            if not has_ca_plain_ef1(w, parts):
                return w

    # 5. Deterministic coordinate/random integer search on {0..15}^m
    for scale in (4, 8, 16, 30):
        for _ in range(4000):
            w = [rng.randint(0, scale) for _ in range(m)]
            if any(w) and not has_ca_plain_ef1(w, parts):
                return w

    # 6. Targeted hard-pair exponential integer draws (matching gi=116/117 geometry)
    for _ in range(25000):
        # Pure integer powers + jitter (zero floats!)
        w = [rng.choice([0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 18, 24]) for _ in range(m)]
        if any(w) and not has_ca_plain_ef1(w, parts):
            return w

    raise RuntimeError(f"Failed to find plain-EF1 CA witness for m={m}, n={n}")


# =============================================================================
# Main verification driver
# =============================================================================

def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(20261211)
    total_assertions = 0

    print("=" * 78)
    print("CLEAN-ROOM EXACT INTEGER VERIFIER: UNBOUNDED EF1_OUTER ALTERNATIONS & ORDER 8")
    print("Zero floating-point arithmetic in all certificates and valuations.")
    print("=" * 78)

    # -------------------------------------------------------------------------
    # SECTION 1: Theorem 1 & Split-Graph Family G_k (k = 1..6)
    # -------------------------------------------------------------------------
    print("\n[1] Theorem 1: Split-Graph Family G_k (k = 1..6)")
    # Build G_8^+ from earlier paper directly to check isomorphism with G_2
    # Vertices of G_8^+: 0=a, 1=b, 2=c, 3=la, 4=lb, 5=lc, 6=u, 7=v
    g8_plus_edges = [
        (0, 1), (1, 2), (0, 2),
        (0, 3), (1, 4), (2, 5),
        (6, 0), (6, 1), (6, 2),
        (7, 0), (7, 1), (7, 2),
    ]
    g8_plus_adj = adj_masks(8, g8_plus_edges)
    k13_adj = adj_masks(4, [(0, 1), (0, 2), (0, 3)])

    for k in range(1, 7):
        m, edges, adj = build_Gk(k)
        assert m == 4 * k
        assert len(edges) == 4 * k * k - 3 * k + 2
        assert is_connected_mask(adj, (1 << m) - 1)
        # Verify K is clique and I is independent set
        K = list(range(2 * k - 1))
        I = list(range(2 * k - 1, 4 * k))
        for i in range(len(K)):
            for j in range(i + 1, len(K)):
                assert (adj[K[i]] >> K[j]) & 1
        for i in range(len(I)):
            for j in range(i + 1, len(I)):
                assert not ((adj[I[i]] >> I[j]) & 1)
        # Verify exact 3-edge matching between H_j and D_j for all 0 <= j <= k-2
        for j in range(k - 1):
            S_j = set(range(2 * j))
            H_j = {2 * k - 1} | {2 * k + 2 * t + s for t in range(j + 1) for s in (0, 1)}
            D_j = set(range(m)) - S_j - H_j
            Q_j = {2 * j, 2 * j + 1, 2 * k - 2}
            assert Q_j <= D_j and len(Q_j) == 3
            cross_edges = sorted(
                (u, v) for u in H_j for v in D_j if (adj[u] >> v) & 1
            )
            expected_matching = sorted([
                (2 * k - 1, 2 * k - 2),
                (2 * k + 2 * j, 2 * j),
                (2 * k + 2 * j + 1, 2 * j + 1),
            ])
            assert cross_edges == expected_matching
            total_assertions += 1

        if k == 1:
            assert are_isomorphic(4, adj, k13_adj)
        if k == 2:
            assert are_isomorphic(8, adj, g8_plus_adj)
        total_assertions += 4
        print(f"  G_{k}: |V|={m:2d}, |E|={len(edges):3d} (=4k^2-3k+2), connected split graph OK")

    # Verify G_2 partition counts and binary witnesses
    m2, _, adj2 = build_Gk(2)
    conn2 = all_connected_subsets(m2, adj2)
    assert len(conn2) == 110
    conn2_ne = conn2[1:]
    outer2 = {s: outer_vertices_mask(adj2, s) for s in conn2_ne}
    expected_g2_counts = {
        1: (1, 1), 2: (18, 17), 3: (85, 67), 4: (203, 118),
        5: (311, 108), 6: (363, 52), 7: (375, 12), 8: (376, 1),
    }
    for n_val, (exp_all, exp_ne) in expected_g2_counts.items():
        parts = connected_partitions_allow_empty(m2, conn2_ne, n_val)
        ne_count = sum(1 for p in parts if 0 not in p)
        assert len(parts) == exp_all and ne_count == exp_ne
        total_assertions += 2
    print("  G_2 ~ G_8^+: |Conn|=110, all n=1..8 partition counts (allow-empty/non-empty) EXACT MATCH")

    # Binary witnesses on G_2 at n=2
    parts_g2_n2 = connected_partitions_allow_empty(m2, conn2_ne, 2)
    w_g2_outer_only = [1, 1, 1, 0, 0, 0, 0, 0]
    assert not has_ca_ef1_outer(w_g2_outer_only, outer2, parts_g2_n2)
    assert has_ca_plain_ef1(w_g2_outer_only, parts_g2_n2)
    w_g2_plain_bin = [1, 1, 1, 1, 1, 1, 0, 0]  # K={0,1,2}, leaves={3,4,5}, univ={6,7}
    assert not has_ca_plain_ef1(w_g2_plain_bin, parts_g2_n2)
    total_assertions += 3
    print("  G_2 n=2 binary checks: [1,1,1,0,0,0,0,0] blocks EF1_outer (not plain EF1); [1,1,1,1,1,1,0,0] blocks plain EF1")

    # Exhaustive exact branch-and-bound for Theorem 1 Part 1 on G_1, G_2, G_3
    print("  Theorem 1 Part 1 exhaustive zero-float plain-EF1 checks (allowing empty bundles):")
    for k in (1, 2, 3):
        mk, _, adjk = build_Gk(k)
        for j in range(k):
            n_val = 2 * j + 2
            wk = gk_witness_weight(k, j)
            found, nodes = exact_bnb_plain_ef1_gk(mk, adjk, wk, n_val)
            assert not found, f"Unexpected plain-EF1 allocation on G_{k} at n={n_val}"
            total_assertions += 1
            print(f"    G_{k} n={n_val}: w={wk} -> 0 plain-EF1 partitions ({nodes} BnB nodes)")

    # Print G_4 witnesses for verification against paper table
    for j in range(4):
        w4 = gk_witness_weight(4, j)
        assert len(w4) == 16 and set(w4) <= {0, 1, 3}
        total_assertions += 1

    # Stress-test Theorem 1 Parts 2 and 3 across G_1..G_6
    cm_families = [
        "small_ca", "heavy_ca", "supermod_sq", "submod_cap",
        "max_ca", "min_ca", "synergy", "tie_cliff",
    ]
    gk_cm_tests = 0
    for k in range(1, 7):
        mk, _, adjk = build_Gk(k)
        odd_ns = [2 * r + 1 for r in range(1, k)]
        tail_ns = sorted(set([2 * k + 1, 2 * k + 2, min(4 * k, 2 * k + 3), 4 * k, 4 * k + 1]))
        reps = 10 if k <= 4 else 5
        for fam in cm_families:
            for _ in range(reps):
                v_fn = make_cm_oracle(mk, fam, rng)
                for n_val in odd_ns:
                    r = (n_val - 1) // 2
                    bundles = gk_cm_odd_algo(k, r, adjk, v_fn)
                    assert len(bundles) == n_val
                    assert check_cm_ef1_outer(mk, adjk, v_fn, bundles, require_nonempty=True)
                    gk_cm_tests += 1
                    total_assertions += 1
                for n_val in tail_ns:
                    bundles = gk_cm_tail_algo(k, n_val, adjk, v_fn)
                    assert len(bundles) == n_val
                    req_ne = n_val <= mk
                    assert check_cm_ef1_outer(mk, adjk, v_fn, bundles, require_nonempty=req_ne)
                    gk_cm_tests += 1
                    total_assertions += 1
    print(f"  Theorem 1 Parts 2 & 3 CM invariant-checked trials (G_1..G_6): {gk_cm_tests}/{gk_cm_tests} PASS (0 failures)")

    # -------------------------------------------------------------------------
    # SECTION 2: Exhaustive 996-Graph Generation (1 <= m <= 7)
    # -------------------------------------------------------------------------
    print("\n[2] Exhaustive Connected Graph Generation (1 <= |V| <= 7)")
    graphs_by_m = generate_connected_graphs(7)
    expected_oeis = {1: 1, 2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853}
    for m in range(1, 8):
        assert len(graphs_by_m[m]) == expected_oeis[m]
        total_assertions += 1
    total_graphs = sum(len(v) for v in graphs_by_m.values())
    assert total_graphs == 996
    print(f"  Generated exact OEIS A001349 counts: {[len(graphs_by_m[m]) for m in range(1, 8)]} (total {total_graphs})")

    # -------------------------------------------------------------------------
    # SECTION 3: Theorem 3 (Cherry-Free n = m - 2) Stress Test
    # -------------------------------------------------------------------------
    print("\n[3] Theorem 3: Cherry-Free n = m - 2 CM Algorithm Stress Test")
    cf_graphs: list[tuple[int, list[int]]] = []
    for m in range(4, 8):
        for adj in graphs_by_m[m]:
            if find_cherry(m, adj) is None:
                cf_graphs.append((m, adj))
    thm3_tests = 0
    for idx_t in range(6000):
        m_g, adj_g = cf_graphs[idx_t % len(cf_graphs)]
        fam = "monotone_lattice" if (idx_t % 3 == 0) else cm_families[idx_t % len(cm_families)]
        v_fn = make_cm_oracle(m_g, fam, rng)
        bundles = cherry_free_nm2_algo(m_g, adj_g, v_fn)
        assert len(bundles) == m_g - 2
        assert check_cm_ef1_outer(m_g, adj_g, v_fn, bundles, require_nonempty=True)
        thm3_tests += 1
        total_assertions += 1
    print(f"  Theorem 3 CM tests across cherry-free graphs (m=4..7): {thm3_tests}/{thm3_tests} PASS (0 failures)")

    # -------------------------------------------------------------------------
    # SECTION 4: Constructive CM Proofs for Theorem 4 (40,000 tests + coverage)
    # -------------------------------------------------------------------------
    print("\n[4] Theorem 4: Constructive CM Algorithms (40,000 exact monotone trials)")
    sun3_adj = adj_masks(6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)])
    g7m_adj = adj_masks(7, [(0, 1), (0, 2), (0, 3), (0, 6), (1, 4), (1, 6), (2, 5), (2, 6)])
    s222_adj = adj_masks(7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6)])

    all_fams_small = cm_families + ["monotone_lattice", "monotone_lattice", "monotone_lattice"]

    # 3-sun at n = 3 (10,000 tests)
    for idx_t in range(10000):
        v_fn = make_cm_oracle(6, all_fams_small[idx_t % len(all_fams_small)], rng)
        bundles = three_sun_n3_algo(v_fn)
        assert len(bundles) == 3
        assert check_cm_ef1_outer(6, sun3_adj, v_fn, bundles, require_nonempty=True)
        total_assertions += 1
    print("  3-sun (n=3): 10,000/10,000 PASS (0 failures)")

    # G_7^- at n = 4 (10,000 tests)
    cov_g7_n4: Counter[str] = Counter()
    for idx_t in range(10000):
        v_fn = make_cm_oracle(7, all_fams_small[idx_t % len(all_fams_small)], rng)
        bundles, branch = g7_minus_n4_algo(v_fn)
        assert len(bundles) == 4
        assert check_cm_ef1_outer(7, g7m_adj, v_fn, bundles, require_nonempty=True)
        cov_g7_n4[branch] += 1
        total_assertions += 1
    print(f"  G_7^- (n=4): 10,000/10,000 PASS | branches={dict(sorted(cov_g7_n4.items()))}")

    # G_7^- at n = 3 (10,000 tests)
    cov_g7_n3: Counter[str] = Counter()
    for idx_t in range(10000):
        v_fn = make_cm_oracle(7, all_fams_small[idx_t % len(all_fams_small)], rng)
        bundles, branch = g7_minus_n3_algo(v_fn)
        assert len(bundles) == 3
        assert check_cm_ef1_outer(7, g7m_adj, v_fn, bundles, require_nonempty=True)
        cov_g7_n3[branch] += 1
        total_assertions += 1
    print(f"  G_7^- (n=3): 10,000/10,000 PASS | branches={dict(sorted(cov_g7_n3.items()))}")

    # S(2,2,2) at n = 4 (10,000 tests)
    cov_s222: Counter[str] = Counter()
    for idx_t in range(10000):
        v_fn = make_cm_oracle(7, all_fams_small[idx_t % len(all_fams_small)], rng)
        bundles, branch = s222_n4_algo(v_fn)
        assert len(bundles) == 4
        assert check_cm_ef1_outer(7, s222_adj, v_fn, bundles, require_nonempty=True)
        cov_s222[branch] += 1
        total_assertions += 1
    print(f"  S(2,2,2) (n=4): 10,000/10,000 PASS | {len(cov_s222)} distinct branches exercised")

    # -------------------------------------------------------------------------
    # SECTION 5: Full 996-Graph Spectral Census + 419/419 Plain-EF1 Certification
    # -------------------------------------------------------------------------
    print("\n[5] Full 996-Graph Census (1 <= |V| <= 7) & Plain-EF1 Certification of ALL 419 no-Pairs")
    g7_plus_adj = adj_masks(7, [(0, 1), (0, 2), (0, 4), (0, 6), (1, 3), (1, 4), (1, 6), (4, 5), (4, 6)])
    gi86_adj = adj_masks(7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (0, 6)])
    gi90_adj = adj_masks(7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (0, 5), (0, 6)])
    gi109_adj = adj_masks(7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (0, 4), (0, 5), (0, 6)])
    gi116_adj = adj_masks(7, [(0, 1), (0, 2), (0, 4), (1, 3), (1, 4), (2, 5), (4, 6)])
    gi117_adj = adj_masks(7, [(0, 1), (0, 2), (0, 4), (1, 3), (1, 4), (2, 5), (4, 6), (0, 5)])

    # Verify spanning embeddings claimed in Theorem 4
    emb_g7 = find_spanning_embedding(7, g7m_adj, g7_plus_adj)
    assert emb_g7 is not None
    # Explicit embedding from proof: (0,1,2,3,4,5,6) -> (0,1,4,2,3,5,6)
    explicit_g7_map = (0, 1, 4, 2, 3, 5, 6)
    for u in range(7):
        for v in range(u + 1, 7):
            if (g7m_adj[u] >> v) & 1:
                assert (g7_plus_adj[explicit_g7_map[u]] >> explicit_g7_map[v]) & 1
    for name, sup in [("gi=86", gi86_adj), ("gi=90", gi90_adj), ("gi=109", gi109_adj), ("gi=116", gi116_adj), ("gi=117", gi117_adj)]:
        assert find_spanning_embedding(7, s222_adj, sup) is not None
        total_assertions += 1
    # Explicit swap 3 <-> 4 embeds S(2,2,2) into gi=116 and gi=117
    swap34 = (0, 1, 2, 4, 3, 5, 6)
    for sup in (gi116_adj, gi117_adj):
        for u in range(7):
            for v in range(u + 1, 7):
                if (s222_adj[u] >> v) & 1:
                    assert (sup[swap34[u]] >> swap34[v]) & 1
    total_assertions += 3
    print("  Spanning-subgraph embeddings G_7^- -> G_7^+ and S(2,2,2) -> {gi=86,90,109,116,117}: VERIFIED")

    # Classify all 996 graphs and certify every no-pair for plain connected EF1!
    total_traceable = 0
    total_cherry = 0
    total_cf_nt = 0
    total_no_pairs = 0
    cherry_reg1_pairs = 0
    cherry_reg2_pairs = 0
    cf_no_pairs = 0

    expected_class_dist = {
        1: {"YES": 1},
        2: {"YES": 1},
        3: {"YES": 2},
        4: {"YES": 5, "ynYES": 1},
        5: {"YES": 18, "ynnYES": 3},
        6: {"YES": 91, "ynnnYES": 11, "yynyYES": 6, "ynnyYES": 3, "ynyyYES": 1},
        7: {"YES": 734, "ynnnnYES": 57, "yynnyYES": 38, "ynnnyYES": 16, "ynnyyYES": 6, "ynyyyYES": 2},
    }

    critical_7_keys = {
        canonical_key(7, g7m_adj): "G_7^- (gi=84)",
        canonical_key(7, g7_plus_adj): "G_7^+ (gi=118)",
        canonical_key(7, s222_adj): "S(2,2,2) (gi=85)",
        canonical_key(7, gi86_adj): "gi=86",
        canonical_key(7, gi90_adj): "gi=90",
        canonical_key(7, gi109_adj): "3-windmill (gi=109)",
        canonical_key(7, gi116_adj): "gi=116",
        canonical_key(7, gi117_adj): "gi=117",
    }
    matched_critical_yn = set()
    matched_critical_ynn = set()

    for m in range(1, 8):
        dist: Counter[str] = Counter()
        m_no_pairs = 0
        for adj in graphs_by_m[m]:
            if is_traceable(m, adj):
                dist["YES"] += 1
                total_traceable += 1
                continue

            cherry = find_cherry(m, adj)
            conn_all = all_connected_subsets(m, adj)
            conn_ne = conn_all[1:]

            if cherry is not None:
                total_cherry += 1
                # Theorem 2 strengthened: plain EF1 fails for all 2 <= n <= m - 2
                for n_val in range(2, m - 1):
                    parts = connected_partitions_allow_empty(m, conn_ne, n_val)
                    w = cherry_plain_ef1_witness(m, cherry, n_val)
                    assert not has_ca_plain_ef1(w, parts), f"Cherry witness failed at m={m}, n={n_val}"
                    m_no_pairs += 1
                    total_no_pairs += 1
                    total_assertions += 1
                    if n_val <= m // 2:
                        cherry_reg1_pairs += 1
                    else:
                        cherry_reg2_pairs += 1
                spec = "y" + "n" * (m - 3) + "YES"
                dist[spec] += 1
                continue

            # Cherry-free non-traceable graph (m in {6, 7})
            total_cf_nt += 1
            bipolar = has_bipolar_ordering(m, adj)
            # Determine exact spectrum entries for n in 2..m-3 (since n=m-2 is yes by Thm 3)
            # We verify every 'no' entry by an exact integer CA plain-EF1 witness,
            # and every 'yes' entry by an analytical theorem (bipolarity, 3-sun, G_7^-, S(2,2,2)).
            entries = ["y"]  # n = 1
            if bipolar:
                entries.append("y")  # n = 2 (Bilo et al.)
            else:
                parts2 = connected_partitions_allow_empty(m, conn_ne, 2)
                w2 = find_plain_ef1_ca_witness(m, adj, parts2, 2, rng)
                assert not has_ca_plain_ef1(w2, parts2)
                entries.append("n")
                m_no_pairs += 1
                total_no_pairs += 1
                cf_no_pairs += 1
                total_assertions += 1

            if m == 6:
                # Only n = 3 lies between 2 and m-2=4
                if are_isomorphic(6, adj, sun3_adj):
                    entries.append("y")  # 3-sun n=3 CM yes
                else:
                    parts3 = connected_partitions_allow_empty(6, conn_ne, 3)
                    w3 = find_plain_ef1_ca_witness(6, adj, parts3, 3, rng)
                    assert not has_ca_plain_ef1(w3, parts3)
                    entries.append("n")
                    m_no_pairs += 1
                    total_no_pairs += 1
                    cf_no_pairs += 1
                    total_assertions += 1
                entries.append("y")  # n = 4 (Theorem 3)
                # Compress suffix
                if entries == ["y", "y", "n", "y"]:
                    spec = "yynyYES"
                elif entries == ["y", "n", "n", "y"]:
                    spec = "ynnyYES"
                elif entries == ["y", "n", "y", "y"]:
                    spec = "ynyyYES"
                else:
                    raise AssertionError(f"Unexpected m=6 entries: {entries}")
                dist[spec] += 1
            elif m == 7:
                # n = 3 and n = 4 lie between 2 and m-2=5
                is_g7_sup = find_spanning_embedding(7, g7m_adj, adj) is not None
                is_s222_sup = find_spanning_embedding(7, s222_adj, adj) is not None

                # n = 3
                if is_g7_sup:
                    entries.append("y")  # G_7^- n=3 CM yes + Lemma 3.2
                else:
                    parts3 = connected_partitions_allow_empty(7, conn_ne, 3)
                    w3 = find_plain_ef1_ca_witness(7, adj, parts3, 3, rng)
                    assert not has_ca_plain_ef1(w3, parts3)
                    entries.append("n")
                    m_no_pairs += 1
                    total_no_pairs += 1
                    cf_no_pairs += 1
                    total_assertions += 1

                # n = 4
                if is_g7_sup or is_s222_sup:
                    entries.append("y")  # G_7^- or S(2,2,2) n=4 CM yes + Lemma 3.2
                else:
                    parts4 = connected_partitions_allow_empty(7, conn_ne, 4)
                    w4 = find_plain_ef1_ca_witness(7, adj, parts4, 4, rng)
                    assert not has_ca_plain_ef1(w4, parts4)
                    entries.append("n")
                    m_no_pairs += 1
                    total_no_pairs += 1
                    cf_no_pairs += 1
                    total_assertions += 1

                ck = canonical_key(7, adj)
                if entries == ["y", "y", "n", "n"]:
                    spec = "yynnyYES"
                elif entries == ["y", "n", "n", "n"]:
                    spec = "ynnnyYES"
                elif entries == ["y", "n", "n", "y"]:
                    spec = "ynnyyYES"
                    assert ck in critical_7_keys
                    matched_critical_ynn.add(critical_7_keys[ck])
                elif entries == ["y", "n", "y", "y"]:
                    spec = "ynyyyYES"
                    assert ck in critical_7_keys
                    matched_critical_yn.add(critical_7_keys[ck])
                else:
                    raise AssertionError(f"Unexpected m=7 entries: {entries}")
                dist[spec] += 1

        assert dict(dist) == expected_class_dist[m], f"m={m} mismatch: {dict(dist)} vs {expected_class_dist[m]}"
        total_assertions += 1
        print(f"  m={m}: total={len(graphs_by_m[m]):3d}, no-pairs={m_no_pairs:3d}, classes={dict(dist)}")

    assert total_traceable == 852
    assert total_cherry == 72 and total_cf_nt == 72
    assert total_no_pairs == 419
    assert cherry_reg1_pairs == 140 and cherry_reg2_pairs == 128 and cf_no_pairs == 151
    assert len(matched_critical_yn) == 2 and len(matched_critical_ynn) == 6
    print(f"  TOTALS: 996 graphs (852 traceable, 72 cherry, 72 cherry-free non-traceable)")
    print(f"  PLAIN-EF1 CERTIFICATION: {total_no_pairs}/419 no-pairs certified (140 cherry-R1 + 128 cherry-R2 + 151 cherry-free)")
    print(f"  Critical 7-vertex classes exact match: 2 YNYYYY={sorted(matched_critical_yn)}, 6 YNNYYY={sorted(matched_critical_ynn)}")

    # -------------------------------------------------------------------------
    # SECTION 6: Explicit Table Verification + Hostile-Audit Patch on gi=116/117
    # -------------------------------------------------------------------------
    print("\n[6] Explicit Critical-Graph Table Verification & gi=116/117 Weight-Bound Audit")
    crit_specs = [
        ("G_7^- (gi=84)", g7m_adj, 53, {2: 10, 3: 36, 4: 71}, {2: [1, 1, 1, 1, 1, 1, 0]}),
        ("G_7^+ (gi=118)", g7_plus_adj, 57, {2: 11, 3: 41, 4: 82}, {2: [1, 1, 1, 1, 1, 1, 0]}),
        ("S(2,2,2) (gi=85)", s222_adj, 37, {2: 7, 3: 22, 4: 42}, {2: [0, 1, 1, 1, 1, 1, 1], 3: [1, 1, 1, 3, 1, 1, 4]}),
        ("gi=86", gi86_adj, 46, {2: 8, 3: 27, 4: 53}, {2: [0, 1, 1, 1, 1, 1, 1], 3: [1, 1, 1, 3, 1, 1, 4]}),
        ("gi=90", gi90_adj, 58, {2: 9, 3: 33, 4: 67}, {2: [0, 1, 1, 1, 1, 1, 1], 3: [1, 1, 1, 3, 1, 1, 4]}),
        ("3-windmill (gi=109)", gi109_adj, 74, {2: 10, 3: 40, 4: 85}, {2: [0, 1, 1, 1, 1, 1, 1], 3: [1, 1, 1, 3, 1, 1, 4]}),
        ("gi=116", gi116_adj, 41, {2: 8, 3: 27, 4: 53}, {2: [1, 1, 1, 1, 1, 0, 1], 3: [3, 5, 11, 5, 4, 13, 5]}),
        ("gi=117", gi117_adj, 50, {2: 9, 3: 33, 4: 67}, {2: [1, 1, 1, 1, 1, 0, 1], 3: [3, 5, 11, 5, 4, 13, 5]}),
    ]
    for label, adj, exp_conn, exp_parts, plain_wits in crit_specs:
        conn_all = all_connected_subsets(7, adj)
        assert len(conn_all) == exp_conn, f"{label}: |Conn|={len(conn_all)} != {exp_conn}"
        conn_ne = conn_all[1:]
        for n_val, exp_p in exp_parts.items():
            parts = connected_partitions_allow_empty(7, conn_ne, n_val)
            assert len(parts) == exp_p, f"{label} n={n_val}: parts={len(parts)} != {exp_p}"
            if n_val in plain_wits:
                w = plain_wits[n_val]
                assert not has_ca_plain_ef1(w, parts), f"{label} n={n_val}: witness {w} failed plain EF1"
            total_assertions += 2
        print(f"  {label:20s}: |Conn|={exp_conn:2d}, parts={exp_parts}, plain-EF1 witnesses={plain_wits} OK")

    # Exhaustive {0,1,2,3,4}^7 audit on gi=116 and gi=117 at n = 3 (78,125 vectors)
    for label, adj, exp_cnt in [("gi=116", gi116_adj, 28), ("gi=117", gi117_adj, 25)]:
        conn_ne = all_connected_subsets(7, adj)[1:]
        outer_m = {s: outer_vertices_mask(adj, s) for s in conn_ne}
        parts3 = connected_partitions_allow_empty(7, conn_ne, 3)
        cnt_outer = 0
        cnt_plain = 0
        # Fast precomputation of part-level outer-max-removed structure
        # For each part, store list of (bundle_verts, outer_verts)
        part_data = []
        for p in parts3:
            b_list = []
            for mask in p:
                vs = [i for i in range(7) if (mask >> i) & 1]
                ov = outer_m[mask] if mask != 0 else []
                b_list.append((vs, ov))
            part_data.append(b_list)

        shared_outer = [1, 2, 3, 0, 2, 3, 0]
        assert not has_ca_ef1_outer(shared_outer, outer_m, parts3)
        shared_plain = [3, 5, 11, 5, 4, 13, 5]
        assert not has_ca_plain_ef1(shared_plain, parts3)

        for w in itertools.product(range(5), repeat=7):
            # Check EF1_outer
            ok_outer = False
            ok_plain = False
            for b_list in part_data:
                if not ok_outer:
                    mn = 1000
                    mxr = 0
                    for vs, ov in b_list:
                        s = 0
                        for u in vs:
                            s += w[u]
                        if s < mn:
                            mn = s
                        if ov:
                            mo = 0
                            for u in ov:
                                if w[u] > mo:
                                    mo = w[u]
                            r = s - mo
                            if r > mxr:
                                mxr = r
                    if mn >= mxr:
                        ok_outer = True
                        ok_plain = True  # EF1_outer implies plain EF1
                        break
                if not ok_plain:
                    mn = 1000
                    mxr = 0
                    for vs, _ in b_list:
                        s = 0
                        mv = 0
                        for u in vs:
                            wu = w[u]
                            s += wu
                            if wu > mv:
                                mv = wu
                        if s < mn:
                            mn = s
                        if vs:
                            r = s - mv
                            if r > mxr:
                                mxr = r
                    if mn >= mxr:
                        ok_plain = True
            if not ok_outer:
                cnt_outer += 1
            if not ok_plain:
                cnt_plain += 1
        assert cnt_outer == exp_cnt, f"{label}: outer count {cnt_outer} != {exp_cnt}"
        total_assertions += 3
        print(f"  {label} n=3 exhaustive {{0..4}}^7 (78,125 vectors): EF1_outer witnesses={cnt_outer}, plain-EF1 witnesses={cnt_plain}")

    # Verify representative graphs for the remaining spectral classes on m=4..7 (for paper table)
    rep_specs = [
        ("m=4 K_{1,3} (ynYES)", 4, [(0,1),(0,2),(0,3)], {2: [1,1,1,1]}),
        ("m=5 K_{1,4} (ynnYES)", 5, [(0,1),(0,2),(0,3),(0,4)], {2: [1,1,1,1,0], 3: [3,2,2,3,3]}),
        ("m=6 3-sun (ynyyYES)", 6, [(0,1),(0,2),(0,4),(1,3),(1,4),(4,5)], {2: [1,1,1,1,1,1]}),
        ("m=6 ynnyYES rep", 6, [(0,1),(0,2),(0,3),(1,4),(2,5)], {2: [1,1,1,1,1,1], 3: [3,4,0,3,4,3]}),
        ("m=6 yynyYES rep", 6, [(0,1),(0,2),(0,3),(0,4),(1,5),(2,5),(3,5)], {3: [1,1,1,1,1,1]}),
        ("m=7 ynnnyYES rep", 7, [(0,1),(0,2),(0,3),(0,4),(1,5),(2,6),(3,6)], {2: [1,1,1,0,1,0,0], 3: [1,1,1,1,1,0,1], 4: [2,0,3,3,2,2,4]}),
        ("m=7 yynnyYES rep", 7, [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(2,6),(3,6),(4,6)], {3: [1,1,1,1,1,1,0], 4: [1,1,1,1,1,1,1]}),
    ]
    print("  Representative graphs for all remaining non-traceable classes on m=4..7:")
    for label, m_r, edges_r, wits_r in rep_specs:
        adj_r = adj_masks(m_r, edges_r)
        conn_ne = all_connected_subsets(m_r, adj_r)[1:]
        for n_val, w in wits_r.items():
            parts = connected_partitions_allow_empty(m_r, conn_ne, n_val)
            assert not has_ca_plain_ef1(w, parts), f"{label} n={n_val}: witness {w} failed plain EF1"
            total_assertions += 1
        print(f"    {label:24s}: plain-EF1 witnesses={wits_r} OK")

    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL CHECKS PASSED: {total_assertions:,} exact integer assertions, 0 failures ({elapsed:.2f}s)")
    print("=" * 78)


if __name__ == "__main__":
    main()
