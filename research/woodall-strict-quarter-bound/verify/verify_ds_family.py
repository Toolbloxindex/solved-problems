"""Zero-float exact verification of the mixed independent-set family D_s (Theorem 2(c))."""
from collections import deque


def build_ds(s):
    """Build D_s on n = 3s + 1 vertices with m = 5s + 1 arcs."""
    n_core = 2 * s + 1  # vertices 0 .. 2s
    n = 3 * s + 1       # I = {2s+1 .. 3s}
    t1 = []
    for i in range(s):
        v = n_core + i
        t1.append((2 * i, v))
        t1.append((2 * i + 1, v))
        t1.append((v, 2 * i + 2))
    s_arcs = [(j, j + 1) for j in range(2 * s)] + [(0, 2 * s)]
    return n, set(range(n_core, n)), t1, s_arcs


def is_connected(verts, edges):
    if not verts:
        return True
    adj = {v: [] for v in verts}
    for u, v in edges:
        if u in adj and v in adj:
            adj[u].append(v)
            adj[v].append(u)
    start = next(iter(verts))
    seen = {start}
    q = deque([start])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                q.append(w)
    return len(seen) == len(verts)


def dinic_max_flow(n, edges_cap, src, snk):
    adj = [[] for _ in range(n)]

    def add_edge(u, v, cap):
        adj[u].append([v, cap, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    for u, v, cap in edges_cap:
        add_edge(u, v, cap)

    flow = 0
    while True:
        level = [-1] * n
        level[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[snk] < 0:
            break
        it = [0] * n

        def dfs(u, pushed):
            if u == snk:
                return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, cap, rev = e
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(src, 10**9)
            if pushed == 0:
                break
            flow += pushed
    return flow


def min_undirected_cut(n, arcs):
    edges = []
    for u, v in arcs:
        edges.append((u, v, 1))
        edges.append((v, u, 1))
    best = 10**9
    for t in range(1, n):
        c = dinic_max_flow(n, edges, 0, t)
        if c < best:
            best = c
    return best


def min_dicut(n, arcs):
    # Reverse arc with capacity INF ensures cut with u in U, v not in U never reverses an arc.
    inf = len(arcs) + 5
    edges = []
    for u, v in arcs:
        edges.append((u, v, 1))
        edges.append((v, u, inf))
    best = inf
    for s in range(n):
        for t in range(n):
            if s != t:
                c = dinic_max_flow(n, edges, s, t)
                if c < best:
                    best = c
    return best


def is_dijoin(n, all_arcs, subset):
    # J is a dijoin iff reversing all arcs of J makes the digraph strongly connected
    # (equivalently adding reverse of every arc in J makes it strongly connected).
    adj = [[] for _ in range(n)]
    rev = [[] for _ in range(n)]
    for u, v in all_arcs:
        adj[u].append(v)
        rev[v].append(u)
    for u, v in subset:
        adj[v].append(u)
        rev[u].append(v)

    def reach(g):
        seen = {0}
        q = deque([0])
        while q:
            u = q.popleft()
            for w in g[u]:
                if w not in seen:
                    seen.add(w)
                    q.append(w)
        return len(seen) == n

    return reach(adj) and reach(rev)


def verify_all():
    for s in range(2, 11):
        n, ind_set, t1, s_arcs = build_ds(s)
        all_arcs = t1 + s_arcs
        if n != 3 * s + 1 or len(all_arcs) != 5 * s + 1:
            raise RuntimeError("Count mismatch")
        if len(all_arcs) >= 2 * n - 2:
            raise RuntimeError("Not below 2n - 2")
        if len(t1) != n - 1 or not is_connected(set(range(n)), t1):
            raise RuntimeError("T1 not spanning tree")
        core = set(range(n)) - ind_set
        if not is_connected(core, s_arcs):
            raise RuntimeError("S not connected on V \\ I")
        for u, v in all_arcs:
            if u in ind_set and v in ind_set:
                raise RuntimeError("I not independent")
        for u, v in s_arcs:
            if u in ind_set or v in ind_set:
                raise RuntimeError("S touches I")
        for v in ind_set:
            din = sum(1 for _, w in all_arcs if w == v)
            dout = sum(1 for u, _ in all_arcs if u == v)
            if din != 2 or dout != 1:
                raise RuntimeError("I vertex not mixed (2, 1)")
        lam = min_undirected_cut(n, all_arcs)
        tau = min_dicut(n, all_arcs)
        if lam != 3 or tau != 3:
            raise RuntimeError(f"Expected lam=tau=3, got {lam}, {tau}")
        # Every ideal contains the unique source x_0 and omits the unique sink x_{2s},
        # so {(x_0, x_{2s})}, the directed path x_0 -> ... -> x_{2s}, and T_1 are 3 disjoint dijoins.
        j1 = [(0, 2 * s)]
        j2 = [(j, j + 1) for j in range(2 * s)]
        j3 = list(t1)
        if len(set(j1) & set(j2)) or len(set(j1) & set(j3)) or len(set(j2) & set(j3)):
            raise RuntimeError("Dijoins not disjoint")
        if not (is_dijoin(n, all_arcs, j1) and is_dijoin(n, all_arcs, j2) and is_dijoin(n, all_arcs, j3)):
            raise RuntimeError("Not valid dijoins")
    print("Theorem 2(c) D_s family verified for s = 2..10 (n = 7..31, m = 11..51 < 2n-2, lam = tau = nu = 3): PASS")


if __name__ == "__main__":
    verify_all()
