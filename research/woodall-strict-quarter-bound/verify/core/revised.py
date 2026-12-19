"""Finite integer checks of the asymmetric local extension and its proof."""
from collections import Counter
from itertools import product
from random import Random

from local import member, inspect

counts = Counter()


def mask(vertices):
    return sum(1 << v for v in set(vertices))


def roots(G, k):
    n, E, h, x, y = G
    return ([1 << x, mask([h, y])] + [1 << h] * (k-2),
            [1 << x, 1 << y] + [mask([h, x, y])] * (k-2))


def need(I, G, k):
    H, X, Y = (member(I, v) for v in G[2:])
    if not H or X and Y:
        return (1 << k)-1
    return 3 if Y else 1


def table(H, X, Y, k):
    if H:
        return (0, k) if X and Y else (1-X, X+Y)
    return k-X-Y, X+Y


def rows(G, D, k):
    A, B = roots(G, k)
    full = (1 << G[0])-1
    for I, C in D:
        F = full ^ I
        r = sum(not (S & I) for S in A)
        b = sum(not (S & F) for S in B)
        assert (r, b) == table(*(member(I, v) for v in G[2:]), k)
        assert r+b <= len(C) and r+b == need(I, G, k).bit_count()
        if r:
            yield C, 1, r, I
        if b:
            yield C, -1, b, F


def truth_tables():
    # A missing class on a split shore must witness the filled shore.
    # If both exit tails are out, it must witness the emptied shore too.
    # Colors 0 and 1 belong to exits y and x respectively when distinct.
    for k in (2, 3, 4, 5, 6, 9):
        for a, b, c in product(range(k), repeat=3):
            # a on x, b on y, c on the entrance. Interchange x and y if needed.
            if a != b and c == a:
                continue
            perm = [b] + ([a] if a != b else [])
            perm += [i for i in range(k) if i not in perm]
            for X, Y, u, v in product(range(2), repeat=4):
                if u > X or v > Y or X*Y:
                    continue
                choices = {color for color, head in [(a, u), (b, v)] if not head}
                if X and not u:
                    choices.discard(a)
                if Y and not v:
                    choices.discard(b)
                if not X and not Y:
                    assert not u and not v
                    choices &= {c}
                assert choices <= set(perm[:1+Y])
                counts["interface"] += 1
        for H, X, Y in product(range(2), repeat=3):
            I = H + 2*X + 4*Y
            G = (3, [], 0, 1, 2)
            A, B = roots(G, k)
            out = {i for i, S in enumerate(A) if not I & S}
            inc = {i for i, S in enumerate(B) if not (7 ^ I) & S}
            assert not (out & inc)
            assert mask(out | inc) == need(I, G, k)
            assert table(H, X, Y, k) == (len(out), len(inc))
        # Also test the original pairs, collapsed terminal labels,
        # missing rows, empty intersections and full unions.
        for h, x, y in product(range(3), repeat=3):
            G = (3, [], h, x, y)
            families = list(roots(G, k))
            for a, b in ((x, y), (h, x), (h, y)):
                for S in (1 << h, mask([h, x, y])):
                    families.append([1 << a, 1 << b] + [S] * (k-2))
            for sets in families:
                d = [sum(not (s & U) for s in sets) for U in range(8)]
                f = [max(0, j-1) for j in d]
                for U, V in product(range(8), repeat=2):
                    for z in (d, f):
                        assert z[U & V] >= max(z[U], z[V])
                        assert z[U]+z[V] <= z[U & V]+z[U | V]
                    counts["supermodular"] += 1
    # General truncation under both scalar hypotheses, beyond root tables.
    for p, q, i, u in product(range(17), repeat=4):
        if i >= max(p, q) and u <= min(p, q) and p+q <= i+u:
            f = lambda a: max(0, a-1)
            assert f(p)+f(q) <= f(i)+f(u)
            counts["truncation"] += 1


def lower_solution(m, tasks):
    # Assign distinct resources to indices, meeting every lower bound.
    # Each task (index, edge mask, bound) counts edges of that index.
    chosen = [0] * (1+max((i for i, _, _ in tasks), default=0))

    def search(free, todo):
        key = None
        keep = []
        for i, C, d in todo:
            gap = d-(C & chosen[i]).bit_count()
            if gap <= 0:
                continue
            avail = free & C
            room = avail.bit_count()-gap
            if room < 0:
                return False
            keep.append((i, C, d))
            if key is None or room < key:
                key, who, pool = room, i, avail
        if key is None:
            return True
        while pool:
            bit = pool & -pool
            chosen[who] |= bit
            if search(free ^ bit, keep):
                return True
            chosen[who] ^= bit
            pool ^= bit
        return False

    assert search((1 << m)-1, tasks)
    assert sum(c.bit_count() for c in chosen) == sum(chosen).bit_count()
    assert all((chosen[i] & C).bit_count() >= d for i, C, d in tasks)
    return chosen


def pack(G, D, k):
    n, E, h, x, y = G
    R = list(rows(G, D, k))
    split = lower_solution(len(E), [(int(z < 0), mask(C), j) for C, z, j, U in R])
    pools = [split[0], ((1 << len(E))-1) ^ split[0]]
    color = [0] * len(E)
    for side, sets in enumerate(roots(G, k)):
        tasks = []
        for C, z, j, U in R:
            if (z < 0) == side:
                c = mask(C) & pools[side]
                assert c.bit_count() >= j
                tasks.extend((i, c, 1) for i, S in enumerate(sets) if not S & U)
        taken = lower_solution(len(E), tasks)
        taken += [0] * (k-len(taken))
        for i, S in enumerate(sets):
            assert not taken[i] & ~pools[side]
            # Grow a spanning forest from its root set by path closure.
            for e in range(len(E)):
                if member(taken[i], e):
                    assert color[e] == 0
                    color[e] = 1 << i
            for _ in range(n):
                for e, (a, b) in enumerate(E):
                    if side:
                        a, b = b, a
                    if member(S, a):
                        S |= 1 << b
                    if member(S, b) and member(taken[i], e):
                        S |= 1 << a
            assert S == (1 << n)-1
            counts["forests"] += 1
    return [c or 1 for c in color]


def verify_colors(G, D, k, color):
    assert len(color) == len(G[1])
    assert all(0 < c < 1 << k and c.bit_count() == 1 for c in color)
    for I, C in D:
        seen = 0
        for e in C:
            seen |= color[e]
        assert seen & need(I, G, k) == need(I, G, k)
        counts["coverage"] += 1


def shrink(G, D, k):
    n, E, h, x, y = G
    for v in range(n):
        inc = [i for i, e in enumerate(E) if v in e]
        if len(inc) != 2 or sum(E[i][0] == v for i in inc) != 1:
            continue
        e, f = sorted(inc, key=lambda i: (E[i][0] == v) != (v == h))
        U = (1 << v) ^ (((1 << n)-1) if v == h else 0)
        assert not member(U, h) and member(U, E[e][1]) and member(U, E[f][0])
        b = sum(E[e])-v

        def q(i):
            a = b if i == v else i
            return a-int(a > v)

        keep = [i for i, (a, b0) in enumerate(E) if q(a) != q(b0)]
        K = (n-1, [(q(E[i][0]), q(E[i][1])) for i in keep], q(h), q(x), q(y))
        for I, C in D:
            z = [member(I, u)+int(e in C)*member(U, u) for u in range(n)]
            assert z[v] == z[b]
            mult = Counter(C)
            mult[f] += mult[e]
            mult[e] = 0
            assert all(z[a]-z[d] == mult[i] for i, (a, d) in enumerate(E))
            present = 0
            for t in range(min(z)+1, max(z)+1):
                level = mask(q(u) for u in range(n) if z[u] >= t)
                assert 0 < level < (1 << (n-1))-1
                assert all(member(level, a) >= member(level, d) for a, d in K[1])
                present |= need(level, K, k)
            assert need(I, G, k) & ~present == 0
            counts["mixed levels"] += 1
        counts["contractions"] += 1
        return K, keep, e, f
    return None


def boundary(E, U):
    return tuple(i for i, (a, b) in enumerate(E) if member(U, a) != member(U, b))


def charge(G, P, global_root=None):
    if not P:
        return
    n, E, h, x, y = G
    terms = {h, x, y} if global_root is None else set()
    inc = [[i for i, e in enumerate(E) if v in e] for v in range(n)]
    r, s = [[sum(m for C, z, j, U, m in P if z == sign and i in C)
             for i in range(len(E))] for sign in (1, -1)]
    w = list(map(max, r, s))
    W, M = sum(w), max(w)
    D0 = sum(abs(a-b) for a, b in zip(r, s))
    assert 2*W == sum(r)+sum(s)+D0 and M > 0
    cost = sum((j-1)*m for C, z, j, U, m in P)
    paid = [0]*n
    for C, z, j, U, m in P:
        assert j >= 2
        V = U
        for v in set(range(n)).difference(terms):
            if (len(inc[v]) == 3 and member(U, v)
                and sum(E[i][z < 0] == v for i in inc[v]) == 2
                and sum(i in C for i in inc[v]) == 2):
                V ^= 1 << v
                paid[v] += m
        assert V and all(z*(member(V, a)-member(V, b)) >= 0 for a, b in E)
        d = len(boundary(E, V))
        assert d == len(C)-(V ^ U).bit_count()
        assert d >= 4*(j-1)
    assert 4*cost+sum(paid) <= sum(r)+sum(s)
    H = private = free = 0
    debits = [0]*len(E)
    for v in set(range(n)).difference(terms):
        if len(inc[v]) != 3:
            continue
        h0 = min(w[i] for i in inc[v])
        H += h0
        outward = sum(E[i][0] == v for i in inc[v])
        assert outward in (1, 2)
        L = r if outward == 2 else s
        pair = [i for i in inc[v] if E[i][outward == 1] == v]
        e = min(pair, key=L.__getitem__)
        assert paid[v] == L[e]
        delta = max(0, h0-L[e])
        assert delta <= w[e]-L[e]
        debits[e] += delta
        private += delta
    for v in terms:
        if len(inc[v]) == 2:
            assert all(E[i][0] == v for i in inc[v]) or all(E[i][1] == v for i in inc[v])
            for i in inc[v]:
                assert (r if E[i][0] == v else s)[i] == 0
                debits[i] += w[i]
                free += w[i]
    assert all(d <= abs(a-b) for d, a, b in zip(debits, r, s))
    assert H <= sum(paid)+private and private+free <= D0
    B = defect = isolated = many = single = 0
    for lev in range(1, M+1):
        parent = list(range(n))
        for (u, v), a in zip(E, w):
            if a < lev:
                p, q = parent[u], parent[v]
                parent = [p if z == q else z for z in parent]
        N = len(set(parent))
        mh = sum(a >= lev for a in w)
        B += mh-N+1
        if N == 1:
            single += 1
            continue
        many += 1
        tt = hh = aa = 0
        for p in set(parent):
            Z = mask(i for i, a in enumerate(parent) if a == p)
            d = len(boundary(E, Z))
            if d >= 4:
                continue
            if Z & mask(terms):
                tt += 4-d
                if d == 2 and Z.bit_count() == 1:
                    aa += 1
            elif Z.bit_count() == 1:
                assert d == 3
                hh += 1
            else:
                assert global_root is not None and d == 3 and Z.bit_count() == n-1
                tt += 1
        assert tt <= (3 if terms else 1)+aa
        assert 2*mh >= 4*N-hh-tt
        defect += tt
        isolated += aa
    assert 2*isolated <= free
    assert defect <= 3*many+isolated
    assert 4*B >= 2*W-H-defect+4*many+2*single
    # Independent minimum tree with one new vertex per step.
    S, mst = {0}, 0
    while len(S) < n:
        a, u, v = min((a, u, v) for a, (u, v) in zip(w, E) if (u in S) != (v in S))
        S.update((u, v))
        mst += a
    assert B == W-mst and 4*(B-cost) >= M > 0
    counts["laminar"] += 1
    counts["levels"] += M
    counts["cubic payments"] += sum(paid)
    counts["private"] += private
    counts["terminal occurrences"] += isolated


def system(R, rng):
    P = []
    items = list(R)
    rng.shuffle(items)
    for C, z, j, U in items:
        if j >= 2 and all(z != zz or not (U & V and U & ~V and V & ~U)
                          for _, zz, _, V, _ in P):
            P.append((C, z, j, U, rng.randrange(1, 6)))
    return P


def run_local(G, t, rng, rounds=1):
    k = t//4+1
    D, tags = inspect(G, t)
    if k == 2:
        # The base case uses a strong orientation. The local size
        # estimate for blue demand two assumes t at least eight.
        n, E = G[:2]
        assert n <= 3
        def strong(bits):
            for U in range(1, (1 << n)-1):
                if not any(member(U, a) != member(U, b) and member(U, a) == member(bits, i)
                           for i, (a, b) in enumerate(E)):
                    return False
            return True
        bits = next(b for b in range(1 << len(E)) if strong(b))
        color = [1+member(bits, i) for i in range(len(E))]
        assert all({color[i] for i in C} == {1, 2} for I, C in D)
        counts["base orientations"] += 1
        verify_colors(G, D, k, color)
        return color
    step = shrink(G, D, k)
    if step:
        K, keep, e, f = step
        small = run_local(K, t, rng, rounds) if K[0] > 1 else []
        color = [1]*len(G[1])
        for i, c in zip(keep, small):
            color[i] = c
        color[e] = color[f]
    else:
        R = list(rows(G, D, k))
        for _ in range(rounds):
            charge(G, system(R, rng))
        color = pack(G, D, k)
        counts["local cores"] += 1
    verify_colors(G, D, k, color)
    return color
