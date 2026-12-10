#!/usr/bin/env python3
"""
Independent Exact Verification Suite for:
Disproof of Cranston & West (SIAM J. Discrete Math. 23(2), 2009, 872-881;
arXiv:0806.1348v1), Conjecture 9 (MED decompositions of 2-connected subcubic graphs).

Verifies with 100% exact graph combinatorics:
  1. Published controls verbatim:
     - Petersen graph (Figure 1, 10v): 3-connected, non-3-edge-colorable, explicit MED witness.
     - Example 10 (G*, 16v bridged cubic graph): 0 MED decompositions.
     - Positive dichotomy controls (K4, K3,3, Q3, and Tr(K4) on 12v: 0 double-stars, HAS MED).
  2. Exhaustive small cubic graph certification (n = 4, 6, 8, 10) proving Petersen is the
     unique bridgeless simple non-3-edge-colorable cubic graph of order <= 10, plus exact
     automorphism-orbit uniqueness of the 5 independent sets of size 4 in Petersen.
  3. Minimal 22-vertex 3-connected counterexample G_22 = Tr_S(Petersen) and 30-vertex
     full truncation Tr(Petersen): 3-connectivity across all vertex pairs, triangle-covering,
     0 valid double-stars, 0 proper 3-edge-colorings, and 0 MED decompositions by an
     independent exhaustive MED solver (NOT assuming the Triangle Exclusion Lemma).
  4. Complete sharpness audit over ALL 2^10 = 1,024 partial truncations Tr_S(Petersen)
     (0 <= |S| <= 10), certifying 76/76 vertex covers (0 MED) and 948/948 non-covers
     (including all 637 proper subsets with 1 <= |S| <= 5 and all 205 non-covers at |S| = 6).
  5. Complete inductive family of 3-connected simple cubic counterexamples covering EVERY even
     order n = 22, 24, ..., 60 (checking 3-connectivity, triangle-covering, 0 double-stars,
     and direct non-3-edge-colorability for every single order), plus auxiliary 28v, 30v, and
     32v (+4) constructions.
  6. Isaacs flower snark truncation family: J_5 (20v -> 42v, 50v, 60v), J_7 (28v -> 58v, 84v),
     and J_9 (36v -> 74v, 108v).
"""

from collections import deque
from itertools import combinations, permutations
from math import comb
import time


def adj_list(n: int, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid edge ({u}, {v})"
        assert v not in adj[u], f"Parallel edge ({u}, {v})"
        adj[u].add(v)
        adj[v].add(u)
    return adj


def is_cubic(n: int, edges) -> bool:
    adj = adj_list(n, edges)
    return all(len(adj[v]) == 3 for v in range(n))


def is_connected_after_removing(n: int, adj, banned) -> bool:
    start = next((v for v in range(n) if v not in banned), None)
    if start is None:
        return True
    vis = {start}
    q = deque([start])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in banned and w not in vis:
                vis.add(w)
                q.append(w)
    return len(vis) == n - len(banned)


def is_2_edge_connected(n: int, edges) -> bool:
    adj = adj_list(n, edges)
    if not is_connected_after_removing(n, adj, set()):
        return False
    for u, v in edges:
        adj[u].remove(v)
        adj[v].remove(u)
        ok = is_connected_after_removing(n, adj, set())
        adj[u].add(v)
        adj[v].add(u)
        if not ok:
            return False
    return True


def is_3_connected(n: int, edges) -> tuple[bool, int]:
    """Check 3-connectivity by testing every unordered vertex pair. Returns (ok, pairs_checked)."""
    if n < 4:
        return False, 0
    adj = adj_list(n, edges)
    if not is_connected_after_removing(n, adj, set()):
        return False, 0
    checked = 0
    for u, v in combinations(range(n), 2):
        checked += 1
        if not is_connected_after_removing(n, adj, {u, v}):
            return False, checked
    return True, checked


def petersen_graph():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, 5 + i))
    return 10, edges


def isaacs_flower_snark(k: int):
    """Isaacs flower snark J_k (odd k >= 5), order 4k, 3-connected, simple, cubic, Class 2."""
    assert k >= 5 and k % 2 == 1
    edges = []
    for i in range(k):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        edges.extend([(a, b), (a, c), (a, d)])
        b_next = 4 * ((i + 1) % k) + 1
        edges.append((b, b_next))
        if i < k - 1:
            edges.append((c, 4 * (i + 1) + 2))
            edges.append((d, 4 * (i + 1) + 3))
        else:
            edges.append((c, 3))
            edges.append((d, 2))
    return 4 * k, edges


def truncate_vertices(n: int, edges, S):
    """Replace each vertex v in S by a triangle T_v, keeping vertices outside S intact."""
    adj = adj_list(n, edges)
    S = set(S)
    vid = {}
    nxt = 0
    new_edges = []
    for v in range(n):
        if v in S:
            nbrs = sorted(adj[v])
            assert len(nbrs) == 3
            tri = [nxt, nxt + 1, nxt + 2]
            nxt += 3
            new_edges.extend([(tri[0], tri[1]), (tri[1], tri[2]), (tri[2], tri[0])])
            for idx, nb in enumerate(nbrs):
                vid[(v, nb)] = tri[idx]
        else:
            cur = nxt
            nxt += 1
            for nb in adj[v]:
                vid[(v, nb)] = cur
    for u, v in edges:
        a, b = vid[(u, v)], vid[(v, u)]
        new_edges.append((min(a, b), max(a, b)))
    return nxt, new_edges


def example10_graph():
    """Cranston & West Example 10 (p. 10): 3 copies of subdivided K4 attached to center v=15 (16v)."""
    edges = []
    center = 15
    for c in range(3):
        base = 5 * c
        for i in range(4):
            for j in range(i + 1, 4):
                if (i, j) == (0, 1):
                    continue
                edges.append((base + i, base + j))
        edges.append((base + 4, base + 0))
        edges.append((base + 4, base + 1))
        edges.append((base + 4, center))
    return 16, edges


def is_3_edge_colorable(n: int, edges) -> bool:
    """Exact backtracking 3-edge-coloring solver with MRV / unit propagation."""
    m = len(edges)
    adj_e = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj_e[u].append(ei)
        adj_e[v].append(ei)
    used = [0] * n
    col = [-1] * m

    for idx, ei in enumerate(adj_e[0]):
        u, v = edges[ei]
        col[ei] = idx
        used[u] |= (1 << idx)
        used[v] |= (1 << idx)

    def bt(colored_count):
        if colored_count == m:
            return True
        best_e = -1
        best_avail = 7
        best_cnt = 4
        for ei in range(m):
            if col[ei] != -1:
                continue
            u, v = edges[ei]
            avail = 7 & ~(used[u] | used[v])
            if avail == 0:
                return False
            c = avail.bit_count()
            if c < best_cnt:
                best_cnt = c
                best_avail = avail
                best_e = ei
                if c == 1:
                    break
        u, v = edges[best_e]
        av = best_avail
        while av:
            lsb = av & -av
            c = lsb.bit_length() - 1
            av ^= lsb
            col[best_e] = c
            used[u] |= lsb
            used[v] |= lsb
            if bt(colored_count + 1):
                return True
            col[best_e] = -1
            used[u] ^= lsb
            used[v] ^= lsb
        return False

    return bt(len(adj_e[0]))


def valid_double_star_centers(n: int, edges):
    """
    Enumerate all edges (u, v) that can legally serve as the center edge of a double-star
    component of G3 in a MED decomposition of a cubic graph (Definition 4):
      - u and v share no common neighbor (6 distinct vertices in the tree),
      - the 4 leaves form an independent set in G.
    """
    adj = adj_list(n, edges)
    valid = []
    for u, v in edges:
        nu = adj[u] - {v}
        nv = adj[v] - {u}
        if nu & nv:
            continue
        leaves = nu | nv
        assert len(leaves) == 4
        if any(b in adj[a] for a in leaves for b in leaves if a < b):
            continue
        valid.append((u, v, frozenset(leaves)))
    return valid


def verify_med_witness(n: int, edges, witness) -> bool:
    """Independently validate a MED decomposition witness (M_c, G1_edges, G2_cycles)."""
    M_c, G1_edges, G2_cycles = witness
    adj = adj_list(n, edges)
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}

    # Validate G3
    centers = set()
    leaves = set()
    g3_edges = set()
    for u, v in M_c:
        e = (min(u, v), max(u, v))
        if e not in edge_set:
            return False
        if u in centers or v in centers or u in leaves or v in leaves:
            return False
        nu = adj[u] - {v}
        nv = adj[v] - {u}
        if nu & nv:
            return False
        lvs = nu | nv
        if len(lvs) != 4 or (lvs & centers) or (lvs & leaves):
            return False
        centers.update([u, v])
        leaves.update(lvs)
        g3_edges.add(e)
        for w in nu:
            g3_edges.add((min(u, w), max(u, w)))
        for w in nv:
            g3_edges.add((min(v, w), max(v, w)))
    # Independent leaf set in G
    if any(b in adj[a] for a in leaves for b in leaves if a < b):
        return False

    # Validate G1 (matching)
    g1_edges = set()
    g1_verts = set()
    for u, v in G1_edges:
        e = (min(u, v), max(u, v))
        if e not in edge_set or u in g1_verts or v in g1_verts:
            return False
        g1_verts.update([u, v])
        g1_edges.add(e)

    # Validate G2 (vertex-disjoint even cycles)
    g2_edges = set()
    g2_verts = set()
    for cyc in G2_cycles:
        if len(cyc) < 4 or len(cyc) % 2 != 0:
            return False
        if len(set(cyc)) != len(cyc):
            return False
        for v in cyc:
            if v in g2_verts:
                return False
            g2_verts.add(v)
        for i in range(len(cyc)):
            u, v = cyc[i], cyc[(i + 1) % len(cyc)]
            e = (min(u, v), max(u, v))
            if e not in edge_set or e in g2_edges:
                return False
            g2_edges.add(e)

    # Partition of E(G)
    if (g1_edges & g2_edges) or (g1_edges & g3_edges) or (g2_edges & g3_edges):
        return False
    if (g1_edges | g2_edges | g3_edges) != edge_set:
        return False
    return True


def has_med_decomposition(n: int, edges):
    """
    Independent exhaustive MED decomposition solver for any 3-regular graph (Definition 4).
    Does NOT invoke the Triangle Exclusion Lemma.
    """
    adj = adj_list(n, edges)
    cand_ds = valid_double_star_centers(n, edges)

    def solve_remainder(centers, leaves):
        R = [v for v in range(n) if v not in centers and v not in leaves]
        if len(R) % 2 == 1:
            return None
        R_set = set(R)
        r_adj = {v: sorted(w for w in adj[v] if w in R_set) for v in R}
        matched = set()
        g1 = []

        def check_even_cycles():
            g1_set = {(min(a, b), max(a, b)) for a, b in g1}
            rem_adj = {}
            for v in range(n):
                if v in centers:
                    continue
                rem_adj[v] = [
                    w for w in adj[v]
                    if w not in centers and (min(v, w), max(v, w)) not in g1_set
                ]
                if len(rem_adj[v]) != 2:
                    return None
            vis = set()
            cycles = []
            for v in rem_adj:
                if v in vis:
                    continue
                cyc = [v]
                vis.add(v)
                prev, cur = v, rem_adj[v][0]
                while cur != v:
                    cyc.append(cur)
                    vis.add(cur)
                    nbs = rem_adj[cur]
                    nxt = nbs[0] if nbs[1] == prev else nbs[1]
                    prev, cur = cur, nxt
                if len(cyc) % 2 != 0:
                    return None
                cycles.append(cyc)
            return cycles

        def bt_match(idx):
            while idx < len(R) and R[idx] in matched:
                idx += 1
            if idx == len(R):
                cycs = check_even_cycles()
                if cycs is not None:
                    return list(g1), cycs
                return None
            u = R[idx]
            matched.add(u)
            for v in r_adj[u]:
                if v not in matched:
                    matched.add(v)
                    g1.append((u, v))
                    res = bt_match(idx + 1)
                    if res is not None:
                        return res
                    g1.pop()
                    matched.remove(v)
            matched.remove(u)
            return None

        return bt_match(0)

    chosen = []

    def bt_ds(idx, centers, leaves):
        res = solve_remainder(centers, leaves)
        if res is not None:
            return list(chosen), res[0], res[1]
        for j in range(idx, len(cand_ds)):
            u, v, lvs = cand_ds[j]
            if u in centers or v in centers or u in leaves or v in leaves:
                continue
            if (lvs & centers) or (lvs & leaves):
                continue
            if any(b in adj[a] for a in lvs for b in leaves):
                continue
            chosen.append((u, v))
            out = bt_ds(j + 1, centers | {u, v}, leaves | lvs)
            if out is not None:
                return out
            chosen.pop()
        return None

    return bt_ds(0, set(), set())


def vertices_in_triangles(n: int, edges):
    adj = adj_list(n, edges)
    in_tri = set()
    for u, v in edges:
        common = adj[u] & adj[v]
        if common:
            in_tri.add(u)
            in_tri.add(v)
            in_tri.update(common)
    return in_tri


def is_triangle_covering(n: int, edges) -> bool:
    in_tri = vertices_in_triangles(n, edges)
    return all(u in in_tri or v in in_tri for u, v in edges)


def find_disjoint_triangles(n: int, edges):
    adj = adj_list(n, edges)
    tris = []
    used = set()
    for u in range(n):
        if u in used:
            continue
        for v in sorted(adj[u]):
            if v <= u or v in used:
                continue
            comm = (adj[u] & adj[v]) - used
            if comm:
                w = min(comm)
                tris.append((u, v, w))
                used.update([u, v, w])
                break
    return tris


def are_isomorphic(n: int, edges1, edges2) -> bool:
    """Exact graph isomorphism test for small cubic graphs via BFS-guided backtracking."""
    if len(edges1) != len(edges2):
        return False
    adj1 = adj_list(n, edges1)
    adj2 = adj_list(n, edges2)

    # Vertex invariants: (number of triangles containing v, number of 4-cycles, number of 5-cycles)
    def tri_count(adj, v):
        cnt = 0
        nbrs = list(adj[v])
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                if nbrs[j] in adj[nbrs[i]]:
                    cnt += 1
        return cnt

    def inv(adj):
        tc = [tri_count(adj, v) for v in range(n)]
        # 2-step signature
        sig = []
        for v in range(n):
            nbr_tc = tuple(sorted(tc[w] for w in adj[v]))
            sig.append((tc[v], nbr_tc))
        return sig

    sig1 = inv(adj1)
    sig2 = inv(adj2)
    if sorted(sig1) != sorted(sig2):
        return False

    # Order vertices of G1 by BFS from vertex 0
    order = []
    seen = {0}
    q = deque([0])
    while len(order) < n:
        if not q:
            nxt = next(v for v in range(n) if v not in seen)
            seen.add(nxt)
            q.append(nxt)
        u = q.popleft()
        order.append(u)
        for w in sorted(adj1[u]):
            if w not in seen:
                seen.add(w)
                q.append(w)

    pos = {v: i for i, v in enumerate(order)}
    prev_nbrs = [[w for w in adj1[v] if pos[w] < pos[v]] for v in range(n)]

    mapping = [-1] * n
    used = [False] * n

    def bt(idx):
        if idx == n:
            return True
        u = order[idx]
        p_nbs = prev_nbrs[u]
        if p_nbs:
            cands = set(adj2[mapping[p_nbs[0]]])
            for w in p_nbs[1:]:
                cands &= adj2[mapping[w]]
        else:
            cands = range(n)
        for cand in cands:
            if used[cand] or sig2[cand] != sig1[u]:
                continue
            # Check non-adjacencies among already mapped vertices
            ok = True
            for prev_idx in range(idx):
                pu = order[prev_idx]
                if (pu in adj1[u]) != (mapping[pu] in adj2[cand]):
                    ok = False
                    break
            if not ok:
                continue
            mapping[u] = cand
            used[cand] = True
            if bt(idx + 1):
                return True
            mapping[u] = -1
            used[cand] = False
        return False

    return bt(0)


def enumerate_connected_cubic(n: int):
    """
    Enumerate all connected simple cubic graphs on n vertices (for small n <= 10)
    up to isomorphism, fixing vertex 0's neighborhood as {1, 2, 3}.
    """
    assert n >= 4 and n % 2 == 0
    deg = [0] * n
    adj = [set() for _ in range(n)]
    for w in (1, 2, 3):
        adj[0].add(w)
        adj[w].add(0)
        deg[0] += 1
        deg[w] += 1

    reps = []

    def canonical_signature(edges):
        # Fast invariant bucketing before exact isomorphism check
        ad = adj_list(n, edges)
        # Count triangles and distance distribution per vertex
        tris = []
        dists = []
        for v in range(n):
            nbrs = list(ad[v])
            tc = sum(1 for i in range(3) for j in range(i + 1, 3) if nbrs[j] in ad[nbrs[i]])
            tris.append(tc)
            # BFS distances
            dist = [-1] * n
            dist[v] = 0
            q = deque([v])
            while q:
                u = q.popleft()
                for w in ad[u]:
                    if dist[w] == -1:
                        dist[w] = dist[u] + 1
                        q.append(w)
            dists.append(tuple(sorted(dist)))
        return tuple(sorted((tris[v], dists[v]) for v in range(n)))

    buckets = {}

    def bt():
        # Pick lowest vertex with deg < 3
        u = -1
        for v in range(1, n):
            if deg[v] < 3:
                u = v
                break
        if u == -1:
            edges = [(a, b) for a in range(n) for b in adj[a] if a < b]
            if not is_connected_after_removing(n, adj, set()):
                return
            sig = canonical_signature(edges)
            bucket = buckets.setdefault(sig, [])
            for rep in bucket:
                if are_isomorphic(n, edges, rep):
                    return
            bucket.append(edges)
            reps.append(edges)
            return

        need = 3 - deg[u]
        cands = [v for v in range(u + 1, n) if deg[v] < 3 and v not in adj[u]]
        if len(cands) < need:
            return
        for comb_v in combinations(cands, need):
            for v in comb_v:
                adj[u].add(v)
                adj[v].add(u)
                deg[u] += 1
                deg[v] += 1
            bt()
            for v in comb_v:
                adj[u].remove(v)
                adj[v].remove(u)
                deg[u] -= 1
                deg[v] -= 1

    bt()
    return reps


def main():
    t0 = time.time()
    print("=== CRANSTON & WEST (SIDMA 2009) CONJECTURE 9: COMPLETE EXACT VERIFICATION ===")

    # ------------------------------------------------------------------
    # CHECK 1: Published Controls
    # ------------------------------------------------------------------
    n_pet, e_pet = petersen_graph()
    ok3, pairs = is_3_connected(n_pet, e_pet)
    assert is_cubic(n_pet, e_pet) and ok3 and pairs == 45
    assert not is_3_edge_colorable(n_pet, e_pet)
    med_pet = has_med_decomposition(n_pet, e_pet)
    assert med_pet is not None and verify_med_witness(n_pet, e_pet, med_pet)
    print(
        f"[PASS 1a] Petersen control (Figure 1, 10v): 3-connected ({pairs}/{pairs} pairs), "
        f"non-3-edge-colorable, verified MED witness (|M_c|={len(med_pet[0])}, "
        f"|G1|={len(med_pet[1])}, G2 cycles={[len(c) for c in med_pet[2]]})."
    )

    n_ex10, e_ex10 = example10_graph()
    assert is_cubic(n_ex10, e_ex10) and not is_2_edge_connected(n_ex10, e_ex10)
    assert has_med_decomposition(n_ex10, e_ex10) is None
    print("[PASS 1b] Example 10 control (G*, 16v bridged cubic graph): certified 0 MED decompositions.")

    # Positive dichotomy controls: K4, K3,3, Q3, Tr(K4)
    k4_edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    k33_edges = [(i, 3 + j) for i in range(3) for j in range(3)]
    q3_edges = [
        (0, 1), (1, 2), (2, 3), (3, 0),
        (4, 5), (5, 6), (6, 7), (7, 4),
        (0, 4), (1, 5), (2, 6), (3, 7),
    ]
    n_tk4, e_tk4 = truncate_vertices(4, k4_edges, range(4))
    for name, nn, ee in [("K4", 4, k4_edges), ("K3,3", 6, k33_edges), ("Q3", 8, q3_edges), ("Tr(K4)", n_tk4, e_tk4)]:
        assert is_cubic(nn, ee) and is_3_connected(nn, ee)[0] and is_3_edge_colorable(nn, ee)
        w = has_med_decomposition(nn, ee)
        assert w is not None and verify_med_witness(nn, ee, w)
    assert is_triangle_covering(n_tk4, e_tk4) and len(valid_double_star_centers(n_tk4, e_tk4)) == 0
    print(
        "[PASS 1c] Positive controls (K4, K3,3, Q3, Tr(K4)): all 3-connected, 3-edge-colorable, "
        "and have verified MED decompositions; Tr(K4) (12v) is triangle-covering with 0 double-stars."
    )

    # ------------------------------------------------------------------
    # CHECK 2: Exhaustive Small Cubic Base Certification (n <= 10) & Uniqueness
    # ------------------------------------------------------------------
    expected_counts = {4: (1, 1, 0), 6: (2, 2, 0), 8: (5, 5, 0), 10: (19, 18, 1)}
    for nn in (4, 6, 8, 10):
        reps = enumerate_connected_cubic(nn)
        bridgeless = [g for g in reps if is_2_edge_connected(nn, g)]
        class2 = [g for g in bridgeless if not is_3_edge_colorable(nn, g)]
        assert (len(reps), len(bridgeless), len(class2)) == expected_counts[nn], (
            f"Unexpected cubic counts at n={nn}: {(len(reps), len(bridgeless), len(class2))}"
        )
        if nn == 10:
            assert are_isomorphic(10, class2[0], e_pet)
    print(
        "[PASS 2a] Exhaustive enumeration of all connected simple cubic graphs for n in {4, 6, 8, 10}: "
        "total=(1, 2, 5, 19), bridgeless=(1, 2, 5, 18), bridgeless non-3-edge-colorable=(0, 0, 0, 1 = Petersen)."
    )

    # Maximum independent sets of Petersen & isomorphism uniqueness of G_22
    adj_pet = adj_list(n_pet, e_pet)
    max_indep = []
    for k in range(10, 0, -1):
        found = [
            frozenset(S)
            for S in combinations(range(10), k)
            if all(v not in adj_pet[u] for u in S for v in S if u < v)
        ]
        if found:
            max_indep = found
            alpha_pet = k
            break
    assert alpha_pet == 4 and len(max_indep) == 5
    g22_list = [truncate_vertices(n_pet, e_pet, set(range(10)) - I) for I in max_indep]
    for idx in range(1, len(g22_list)):
        assert are_isomorphic(22, g22_list[0][1], g22_list[idx][1])
    print(
        f"[PASS 2b] Petersen independence number alpha(Pet)={alpha_pet}, with exactly {len(max_indep)} "
        f"maximum independent sets; all 5 vertex-cover truncations Tr_S(Pet) are mutually isomorphic to G_22."
    )

    # ------------------------------------------------------------------
    # CHECK 3: Minimal 22-Vertex Counterexample G_22 & Full Truncation Tr(Pet)
    # ------------------------------------------------------------------
    indep4 = {0, 2, 8, 9}
    assert frozenset(indep4) in max_indep
    vc6 = set(range(10)) - indep4
    n_22, e_22 = truncate_vertices(n_pet, e_pet, vc6)
    ok22, pairs22 = is_3_connected(n_22, e_22)
    assert n_22 == 22 and len(e_22) == 33
    assert is_cubic(n_22, e_22) and ok22 and pairs22 == 231
    assert is_triangle_covering(n_22, e_22)
    assert len(find_disjoint_triangles(n_22, e_22)) == 6
    assert len(valid_double_star_centers(n_22, e_22)) == 0
    assert not is_3_edge_colorable(n_22, e_22)
    assert has_med_decomposition(n_22, e_22) is None
    print(
        f"[PASS 3a] Minimal counterexample G_22 = Tr_S(Pet): 22v, 33e, 3-connected ({pairs22}/{pairs22} pairs), "
        f"6 disjoint triangles covering all edges, 0 valid double-stars, 0 3-edge-colorings, 0 MED (independent solver)."
    )

    n_30, e_30 = truncate_vertices(n_pet, e_pet, range(10))
    ok30, pairs30 = is_3_connected(n_30, e_30)
    assert n_30 == 30 and len(e_30) == 45
    assert is_cubic(n_30, e_30) and ok30 and pairs30 == 435
    assert is_triangle_covering(n_30, e_30)
    assert len(vertices_in_triangles(n_30, e_30)) == 30
    assert len(valid_double_star_centers(n_30, e_30)) == 0
    assert not is_3_edge_colorable(n_30, e_30)
    assert has_med_decomposition(n_30, e_30) is None
    print(
        f"[PASS 3b] Full truncation Tr(Pet) (30v): 3-connected ({pairs30}/{pairs30} pairs), "
        f"all 30 vertices in 10 disjoint triangles, 0 double-stars, 0 3-edge-colorings, 0 MED (independent solver)."
    )

    # ------------------------------------------------------------------
    # CHECK 4: Complete Audit over ALL 2^10 = 1,024 Partial Truncations of Petersen
    # ------------------------------------------------------------------
    total_subsets = 0
    total_vc = 0
    total_nonvc = 0
    partial_1_to_5 = 0
    for sz in range(0, 11):
        vc_cnt = 0
        nonvc_cnt = 0
        for S in combinations(range(10), sz):
            ns, es = truncate_vertices(n_pet, e_pet, S)
            S_set = set(S)
            is_vc = all(u in S_set or v in S_set for u, v in e_pet)
            w = has_med_decomposition(ns, es)
            total_subsets += 1
            if 1 <= sz <= 5:
                partial_1_to_5 += 1
            if is_vc:
                assert w is None, f"Unexpected MED on vertex cover S={S}"
                vc_cnt += 1
                total_vc += 1
            else:
                assert w is not None and verify_med_witness(ns, es, w), f"Missing MED on non-VC S={S}"
                nonvc_cnt += 1
                total_nonvc += 1
        print(
            f"  |S|={sz:2d} (n={10 + 2 * sz:2d}): "
            f"{vc_cnt:3d} vertex covers (0 MED) | {nonvc_cnt:3d} non-vertex-covers (all MED verified)"
        )
    assert total_subsets == 1024 and partial_1_to_5 == 637
    assert total_vc == 76 and total_nonvc == 948
    print(
        f"[PASS 4] Complete 2^10 = {total_subsets} Petersen partial-truncation audit certified: "
        f"ALL {total_vc}/{total_vc} vertex covers have 0 MED, ALL {total_nonvc}/{total_nonvc} "
        f"non-vertex-covers (including all {partial_1_to_5}/{partial_1_to_5} with 1 <= |S| <= 5) admit verified MED!"
    )

    # ------------------------------------------------------------------
    # CHECK 5: Complete Infinite Family for ALL Even Orders n = 22, 24, ..., 60
    # ------------------------------------------------------------------
    # Base cases n = 22, 24, 26 from Petersen vertex covers S_6, S_7, S_8;
    # Inductive step (+6): truncate all 3 vertices of a single triangle T!
    extra = sorted(indep4)
    fam = {}
    for k_add in range(3):  # n = 22, 24, 26
        vc = vc6 | set(extra[:k_add])
        nn, ee = truncate_vertices(n_pet, e_pet, vc)
        fam[nn] = (nn, ee)
    for target_n in range(28, 62, 2):
        prev_n, prev_e = fam[target_n - 6]
        tris = find_disjoint_triangles(prev_n, prev_e)
        assert len(tris) >= 6
        nn, ee = truncate_vertices(prev_n, prev_e, set(tris[0]))
        assert nn == target_n
        fam[target_n] = (nn, ee)

    verified_orders = []
    total_pairs_checked = 0
    for target_n in range(22, 62, 2):
        nn, ee = fam[target_n]
        assert nn == target_n and is_cubic(nn, ee)
        ok, pairs = is_3_connected(nn, ee)
        assert ok and pairs == comb(nn, 2)
        total_pairs_checked += pairs
        assert is_triangle_covering(nn, ee)
        assert len(valid_double_star_centers(nn, ee)) == 0
        assert not is_3_edge_colorable(nn, ee)
        verified_orders.append(nn)
    assert len(verified_orders) == 20
    print(
        f"[PASS 5a] Inductive +6 family certified across ALL 20 even orders n = 22, 24, ..., 60: "
        f"all 3-connected ({total_pairs_checked} vertex pairs checked), all triangle-covering, "
        f"0 valid double-stars, 0 3-edge-colorings => 0 MED decompositions!"
    )

    # Also certify direct Petersen vertex covers of sizes 9 (28v) and 10 (30v) plus +4 operation on externally-covered triangle
    n28_vc, e28_vc = truncate_vertices(n_pet, e_pet, vc6 | set(extra[:3]))
    assert n28_vc == 28 and is_cubic(n28_vc, e28_vc) and is_3_connected(n28_vc, e28_vc)[0]
    assert is_triangle_covering(n28_vc, e28_vc) and not is_3_edge_colorable(n28_vc, e28_vc)
    # Operation B (+4): pick triangle in n28_vc whose 3rd vertex's external neighbor lies in another triangle
    tri28 = vertices_in_triangles(n28_vc, e28_vc)
    adj28 = adj_list(n28_vc, e28_vc)
    good_t = next(
        t for t in find_disjoint_triangles(n28_vc, e28_vc)
        if all(nb in tri28 for nb in adj28[t[2]] if nb not in t)
    )
    n32_opB, e32_opB = truncate_vertices(n28_vc, e28_vc, {good_t[0], good_t[1]})
    assert n32_opB == 32 and is_cubic(n32_opB, e32_opB) and is_3_connected(n32_opB, e32_opB)[0]
    assert is_triangle_covering(n32_opB, e32_opB) and len(valid_double_star_centers(n32_opB, e32_opB)) == 0
    assert not is_3_edge_colorable(n32_opB, e32_opB)
    print(
        "[PASS 5b] Auxiliary vertex-cover (28v, 30v) and +4 externally-covered-triangle truncation (32v) "
        "certified 3-connected, triangle-covering, and non-3-edge-colorable."
    )

    # ------------------------------------------------------------------
    # CHECK 6: Infinite Isaacs Flower Snark Truncation Family J_5, J_7, J_9
    # ------------------------------------------------------------------
    for k in (5, 7, 9):
        nj, ej = isaacs_flower_snark(k)
        ok_j, pairs_j = is_3_connected(nj, ej)
        assert nj == 4 * k and is_cubic(nj, ej) and ok_j and pairs_j == comb(nj, 2)
        assert not is_3_edge_colorable(nj, ej)

        # Minimum vertex cover of J_k: complement of independent set of size 2k-1
        indep_jk = set()
        for i in range(k):
            if i % 2 == 0 and i <= k - 3:
                indep_jk.update([4 * i + 1, 4 * i + 2, 4 * i + 3])  # b_i, c_i, d_i
            else:
                indep_jk.add(4 * i)  # a_i
        assert len(indep_jk) == 2 * k - 1
        adj_j = adj_list(nj, ej)
        assert all(v not in adj_j[u] for u in indep_jk for v in indep_jk if u < v)
        vc_min = set(range(nj)) - indep_jk
        n_min, e_min = truncate_vertices(nj, ej, vc_min)
        ok_min, pairs_min = is_3_connected(n_min, e_min)
        assert n_min == 8 * k + 2 and is_cubic(n_min, e_min) and ok_min and pairs_min == comb(n_min, 2)
        assert is_triangle_covering(n_min, e_min) and len(valid_double_star_centers(n_min, e_min)) == 0
        if k == 5:
            assert not is_3_edge_colorable(n_min, e_min)
            # Also check the 50-vertex truncation S = V \ {a_0, ..., a_4}
            vc50 = set(range(nj)) - {4 * i for i in range(k)}
            n_50, e_50 = truncate_vertices(nj, ej, vc50)
            ok_50, pairs_50 = is_3_connected(n_50, e_50)
            assert n_50 == 50 and is_cubic(n_50, e_50) and ok_50 and pairs_50 == comb(50, 2)
            assert is_triangle_covering(n_50, e_50) and len(valid_double_star_centers(n_50, e_50)) == 0
            assert not is_3_edge_colorable(n_50, e_50)

        # Full truncation Tr(J_k) of order 12k
        nt, et = truncate_vertices(nj, ej, range(nj))
        ok_t, pairs_t = is_3_connected(nt, et)
        assert nt == 12 * k and is_cubic(nt, et) and ok_t and pairs_t == comb(nt, 2)
        assert is_triangle_covering(nt, et) and len(vertices_in_triangles(nt, et)) == nt
        assert len(valid_double_star_centers(nt, et)) == 0
        if k == 5:
            assert not is_3_edge_colorable(nt, et)

        print(
            f"  Isaacs J_{k} ({nj}v, 3-conn, Class 2) -> "
            f"Tr_{{S_min}}(J_{k}) ({n_min}v, {pairs_min} pairs 3-conn, 0 DS) & "
            f"Tr(J_{k}) ({nt}v, {pairs_t} pairs 3-conn, 0 DS) CERTIFIED."
        )
    print(f"[PASS 6] Isaacs flower snark truncation family J_5, J_7, J_9 certified (elapsed {time.time() - t0:.2f}s).")
    print("ALL VERIFICATION CHECKS PASSED 100%.")


if __name__ == "__main__":
    main()
