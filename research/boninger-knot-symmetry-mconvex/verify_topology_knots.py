#!/usr/bin/env python3
"""Exact checks for the alternating link paper. Standard library, no input files."""
import resource

# Decimal bytes. Honor any tighter incoming address-space limit.
_limit = min([220_000_000] + [v for v in resource.getrlimit(resource.RLIMIT_AS)
                             if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (_limit, _limit))

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt

checks = Counter()
zero = (0, 0, 0, 0)
units = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))


def check(ok, name, data=None):
    if not ok:
        raise AssertionError((name, data))
    checks[name] += 1


def shift(t, i, amount):
    return t[:i] + (t[i]+amount,) + t[i+1:]


def clean(poly):
    return {k: v for k, v in poly.items() if v}


def determinant(mat):
    """Leibniz by column-subset DP. Entries are affine linear forms.
    Keys 0..3 mean X,Y,Z,W. Key 4 is the constant monomial.
    """
    dp = {0: {zero: 1}}
    for row in mat:
        layer = {}
        for j, entry in enumerate(row):
            if not entry:
                continue
            for mask, coeffs in dp.items():
                if mask & (1 << j):
                    continue
                sign = (-1)**((mask >> (j+1)).bit_count())
                dst = layer.setdefault(mask | (1 << j), {})
                for key, mul in entry.items():
                    for m, z in coeffs.items():
                        k = m if key == 4 else shift(m, key, 1)
                        dst[k] = dst.get(k, 0) + sign*mul*z
        dp = {i: clean(c) for i, c in layer.items() if any(c.values())}
    return dp.get((1 << len(mat))-1, {})


def partition(n, pairs):
    """Component labels including isolated vertices."""
    p = list(range(n))
    for u, v in pairs:
        if p[u] != p[v]:
            a, b = p[u], p[v]
            p = [a if k == b else k for k in p]
    return p


def kept(n, pairs):
    p = partition(n, pairs)
    return [i for i in range(n) if p.index(p[i]) != i]


def dimensions(g):
    v, f, edges = g
    a = kept(v, ((u, w) for u, w, l, r, pos in edges if pos))
    b = kept(f, ((l, r) for u, w, l, r, pos in edges if not pos))
    h = len(a) + len(kept(v, ((u, w) for u, w, l, r, pos in edges if not pos))) - v + 1
    return a, b, h


def tree_weights(n, arcs, root, factors=None):
    """Traverse the selected undirected edges, counting weighted children."""
    neighbors = [[] for _ in range(n)]
    for a, b, weighted in arcs:
        neighbors[a].append((b, weighted, 0))
        neighbors[b].append((a, weighted, 1))
    found = {root}
    queue, counts = [root], [0, 0]
    for u in queue:
        for v, weighted, i in neighbors[u]:
            if v not in found:
                found.add(v)
                queue.append(v)
                counts[i] += int(bool(weighted))
                if factors is not None and weighted:
                    factors.append((i, weighted))
    if len(found) == n:
        return tuple(counts)
    return None


def trees(g, root, face):
    v, f, edges = g
    poly = Counter()
    for js in combinations(range(len(edges)), v-1):
        chosen = set(js)
        a = tree_weights(v, [(edges[i][0], edges[i][1], edges[i][4]) for i in js], root)
        if a is None:
            continue
        b = tree_weights(f, [(l, r, not pos) for i, (_, _, l, r, pos)
                             in enumerate(edges) if i not in chosen], face)
        check(b is not None, "tree duality")
        poly[a+b] += 1
    return dict(poly)


def matrices(g, root, face, full=True):
    v, f, edges = g
    a, b, h = dimensions(g)
    labels = [(0, x) for x in range(v)] + [(1, x) for x in range(f)]
    reps = [(0, x) for x in a] + [(1, x) for x in b]
    red = [x for x in labels if x not in ((0, root), (1, face))]
    C = []
    H = [[Counter() for _ in reps] for _ in reps]
    for u, w, l, r, pos in edges:
        row = defaultdict(Counter)
        row[0, u][1 if pos else 4] -= 1
        row[0, w][0 if pos else 4] += 1
        row[1, l][4 if pos else 3] -= 1
        row[1, r][4 if pos else 2] += 1
        if full:
            C.append([clean(row[x]) for x in red])
        for i, (part, j) in enumerate(reps):
            if part == 0 and pos:
                x = int(j == w)-int(j == u)
            elif part == 1 and not pos:
                x = int(j == r)-int(j == l)
            else:
                continue
            if x:
                for k, col in enumerate(reps):
                    for key, z in row[col].items():
                        H[i][k][key] += z*x
    H = [[clean(x) for x in row] for row in H]
    for i, row in enumerate(H):
        for j, e in enumerate(row):
            if (i < len(a)) != (j < len(a)):
                check(e.get(4, 0) == -H[j][i].get(4, 0), "skew cross block")
            else:
                check(e == {k ^ 1: z for k, z in H[j][i].items()}, "transpose blocks")
    return C, H


def rectangle(p, q, h):
    return {(a, p-j-a, c, q-j-c) for j in range(h+1)
            for a in range(p-j+1) for c in range(q-j+1)}


def exchange(poly):
    S = {(-a, -b, c, d) for a, b, c, d in poly}
    for x, y in product(S, repeat=2):
        for i in range(4):
            if x[i] > y[i]:
                check(any(x[j] < y[j]
                          and shift(shift(x, i, -1), j, 1) in S
                          and shift(shift(y, i, 1), j, -1) in S
                          for j in range(4)), "simultaneous exchange", (x, y, i))


def log_lines(poly):
    for x, value in poly.items():
        for i, j in combinations(range(4), 2):
            s = (1, 1, -1, -1)
            lo = shift(shift(x, i, -s[i]), j, s[j])
            hi = shift(shift(x, i, s[i]), j, -s[j])
            if lo in poly and hi in poly:
                check(value**2 > poly[lo]*poly[hi], "strict four-variable inequalities")


def alexander(poly, d):
    ans = [0]*(d+1)
    for (a, b, c, e), coeff in poly.items():
        k = d+a-b-c+e
        check(k % 2 == 0 and 0 <= k <= 2*d, "Alexander parity")
        ans[k//2] += coeff
    check(ans == ans[::-1] and min(ans) > 0, "Alexander symmetry and support")
    return ans


def compare(g, all_roots=True):
    v, f, edges = g
    roots = sorted({(x, y) for u, w, l, r, _ in edges for x in (u, w) for y in (l, r)})
    if not roots:
        roots = [(0, 0)]
    a, b, h = dimensions(g)
    p, q = len(a), len(b)
    r, s = roots[0]
    C, H = matrices(g, r, s)
    target = determinant(H)
    check(set(target) == rectangle(p, q, h), "exact support", g)
    check(all(target.get((y, x, w, z)) == t for (x, y, z, w), t in target.items()),
          "simultaneous symmetry", g)
    exchange(target)
    alexander(target, p+q)
    for r, s in (roots if all_roots else roots[:1]):
        rec = trees(g, r, s)
        check(rec == target, "direct trees vs block determinant", (g, r, s, rec, target))
        if all_roots:
            C, _ = matrices(g, r, s)
        c = determinant(C)
        check(c == rec or {m: -z for m, z in c.items()} == rec, "incidence determinant", g)
    return target


def cycles(perm):
    lab = [-1]*len(perm)
    n = 0
    for i in range(len(perm)):
        if lab[i] >= 0:
            continue
        while lab[i] < 0:
            lab[i] = n
            i = perm[i]
        n += 1
    return n, lab


def map_data(rot):
    inv = [rot.index(i) for i in range(len(rot))]
    v, vertices = cycles(rot)
    f, faces = cycles([inv[d ^ 1] for d in range(len(rot))])
    return v, f, vertices, faces


def maps(n):
    """Connected oriented sphere maps, distinguished dart 0. Twins have labels d^1."""
    seen = set()
    for rot in permutations(range(2*n)):
        v, f, _, _ = map_data(rot)
        if v+f != n+2:
            continue
        ids = {0: 0}
        queue = [0]
        for x in queue:
            for y in (x ^ 1, rot[x]):
                if y not in ids:
                    ids[y] = len(ids)
                    queue.append(y)
        if len(queue) != 2*n:
            continue
        code = tuple((ids[x ^ 1], ids[rot[x]]) for x in queue)
        if code not in seen:
            seen.add(code)
            yield rot


def oriented(rot, colors):
    v, f, V, F = map_data(rot)
    edges = []
    delta = [0]*(v+f)
    flags = [0]*len(rot)
    for i, state in enumerate(colors):
        pos = state < 2
        t = 2*i + state % 2
        u, w, l, r = V[t], V[t ^ 1], F[t], F[t ^ 1]
        edges.append((u, w, l, r, pos))
        a, b = (u, w) if pos else (v+l, v+r)
        delta[a] -= 1
        delta[b] += 1
        flags[t], flags[t ^ 1] = -1, 1
    # Link-compatible iff outgoing/incoming signs at every arc cancel.
    link = all(flags[i] + flags[j]*(1 if colors[j//2] < 2 else -1) == 0
               for i, j in enumerate(rot))
    if link:
        check(not any(delta), "link balance")
    if not any(delta):
        return (v, f, edges), link
    return None


def census():
    compare((1, 1, []))
    for n in range(1, 5):
        count = bal = link = 0
        for rot in maps(n):
            count += 1
            for colors in product(range(4), repeat=n):
                result = oriented(rot, colors)
                if result is None:
                    continue
                g, genuine = result
                bal += 1
                link += int(genuine)
                compare(g)
        check(count == [0, 2, 9, 54, 378][n], "rooted map count")
        check((bal, link) == [(0, 0), (4, 4), (36, 20), (420, 132), (5600, 1008)][n],
              "orientation counts")
        print(f"n={n} maps={count} balanced={bal} link-compatible={link}", flush=True)


def wheel(n):
    # Edges 0..n-1 run counterclockwise. The n inward spokes are negative.
    rot = [0]*(4*n)
    for i in range(n):
        seq = [2*i, 2*(n+i), 2*((i-1) % n)+1]
        for j in range(3):
            rot[seq[j-1]] = seq[j]
        rot[2*(n+i)+1] = 2*(n+(i+1) % n)+1
    g, link = oriented(rot, [0]*n+[2]*n)
    check(link and g[0] == g[1] == n+1, "wheel embedding")
    inv = [rot.index(i) for i in range(len(rot))]
    step = [inv[rot[i] ^ 1] ^ 1 for i in range(len(rot))]
    check(cycles(step)[0] == 2*gcd(n, 3), "medial component trace")
    return g


def cycle(n):
    return n, 2, [(i, (i+1) % n, 0, 1, True) for i in range(n)]


def joined_example(p, q):
    a, b = p+1, q+1
    rot = [0]*(2*(a+b))
    # At vertex 0 insert the common heads of the dipole into the exterior gap.
    # At the other dipole vertex take the reverse rotation.
    rows = [[2*i, 2*((i-1) % a)+1] for i in range(a)]
    rows[0].extend(2*(a+j)+1 for j in range(b))
    rows.append([2*(a+j) for j in reversed(range(b))])
    for row in rows:
        for i, t in enumerate(row):
            rot[row[i-1]] = t
    g, link = oriented(rot, [0]*a+[2]*b)
    check(link and g[0]+g[1] == a+b+2, "joined embedding")
    return g


def expand(g, lengths):
    v, f, edges = g
    new = []
    for (u, w, l, r, pos), m in zip(edges, lengths, strict=True):
        check(m > 0 and m % 2, "odd bundle")
        if pos:
            chain = [l]+list(range(f, f+m-1))+[r]
            f += m-1
        else:
            chain = [u]+list(range(v, v+m-1))+[w]
            v += m-1
        for i in range(m):
            a, b = chain[i:i+2]
            x = (u, w, a, b) if pos else (a, b, l, r)
            if i % 2:
                x = (x[1], x[0], x[3], x[2])
            new.append(x+(pos,))
    return v, f, new


def substitute(poly, m):
    ans = Counter()
    for mon, c in poly.items():
        term = {zero: c}
        for i, exponent in enumerate(mon):
            for _ in range(exponent):
                buf = Counter()
                for x, val in term.items():
                    buf[shift(x, i, 1)] += val*((m+1)//2)
                    buf[shift(x, i ^ 1, 1)] += val*((m-1)//2)
                term = buf
        ans.update(term)
    return clean(ans)


def positive_definite(mat):
    """Exact Schur complements, no floating point."""
    A = [[Fraction(x) for x in row] for row in mat]
    while A:
        pivot = A[0][0]
        if pivot <= 0:
            return False
        A = [[a-b*c/pivot for a, b in zip(row[1:], A[0][1:])]
             for row, c in ((r, r[0]) for r in A[1:])]
    return True


def sector_test(H, p, q):
    # Hermitian S + i sqrt(3) K, realified and rescaled on imaginary coordinates.
    for begin, end, var in [(0, p, 0), (p, p+q, 2)]:
        M = [[entry.get(var, 0) for entry in row[begin:end]] for row in H[begin:end]]
        block = []
        for g in range(2):
            for i, row in enumerate(M):
                S = [x+M[j][i] for j, x in enumerate(row)]
                K = [x-M[j][i] for j, x in enumerate(row)]
                block.append(S+[-3*x for x in K] if not g else [3*x for x in K+S])
        if not positive_definite(block):
            return False
    return True


def minimum_odd(d):
    a = d*d*(d+2)
    m = isqrt((a-1)//4)+1
    m += 1 - m % 2
    check(4*(m-2)**2 < a <= 4*m**2, "least odd length")
    return m


def baseline_check(g, ms, z):
    """Direct weighted layer totals independent of the block determinant."""
    v, f, edges = g
    a, b, h = dimensions(g)
    p, q = len(a), len(b)
    d = p+q
    m = min(ms)
    layer = Counter()
    direct = Counter()
    root, face = edges[0][0], edges[0][2]
    for js in combinations(range(len(edges)), v-1):
        primal, dual = [], []
        if tree_weights(v, [(edges[i][0], edges[i][1], ms[i] if edges[i][4] else 0)
                            for i in js], root, primal) is None:
            continue
        ok = tree_weights(f, [(l, r, 0 if pos else ms[i])
                              for i, (_, _, l, r, pos) in enumerate(edges)
                              if i not in js], face, dual)
        check(ok is not None, "weighted tree duality")
        term = {zero: 1}
        for i, length in primal + [(2+j, length) for j, length in dual]:
            buf = Counter()
            for key, val in term.items():
                buf[shift(key, i, 1)] += val*((length+1)//2)
                buf[shift(key, i ^ 1, 1)] += val*((length-1)//2)
            term = buf
        direct.update(term)
        w = 1
        for i, e in enumerate(edges):
            if e[4] == (i in js):
                w *= ms[i]
        layer[p-sum(edges[i][4] for i in js)] += w
    check(clean(direct) == z, "unequal lengths vs direct trees")
    check(set(z) == rectangle(p, q, h), "expanded support")
    for j in range(1, h):
        check(j*(h-j)*layer[j]**2 >= (j+1)*(h-j+1)*layer[j-1]*layer[j+1],
              "weighted Newton inequality")
    for (x, y, u, w), c in z.items():
        j = p-x-y
        baseline = Fraction(layer[j]*comb(x+y, x)*comb(u+w, u), 2**(d-2*j))
        ratio = c/baseline
        check(Fraction(2*m*m-d, 2*m*m) <= ratio < Fraction(m*m, m*m-comb(d, 2)),
              "averaged perturbation bound")
    check(sum(layer.values()) == sum(z.values()), "weighted determinant")


def examples():
    # The figure-eight Tait graph is a triangle with a doubled side.
    fig = (3, 3, [(0, 1, 1, 0, True), (1, 0, 1, 2, True),
                  (2, 1, 0, 2, False), (2, 0, 2, 0, False)])
    ref = {zero: 1, (1, 0, 1, 0): 1, (1, 0, 0, 1): 1,
           (0, 1, 1, 0): 1, (0, 1, 0, 1): 1}
    check(compare(fig) == ref, "published figure-eight")
    for p, q in product(range(1, 5), repeat=2):
        joint = compare(joined_example(p, q), False)
        check(joint == {k: 1 for k in rectangle(p, q, 0)}, "sharp rank examples")
    for n in range(2, 11):
        g = cycle(n)
        poly = compare(g, False)
        check(poly == {(j, n-1-j, 0, 0): 1 for j in range(n)}, "sharp cycles")
        for m in (3, 7):
            _, H = matrices(expand(g, [m]*n), 0, 0)
            exact = determinant(H)
            check(exact == substitute(poly, m), "thick cycle")
            # Difference quotient for the two Möbius-transformed powers.
            for x, y in ((2, 1), (-1, 4), (5, -2)):
                A, B = ((m+1)*x+(m-1)*y)//2, ((m-1)*x+(m+1)*y)//2
                val = sum(z*x**a*y**b for (a, b, _, _), z in exact.items())
                check((x-y)*val == A**n-B**n, "power quotient")
    for n in range(3, 8):
        g = wheel(n)
        poly = compare(g, n <= 5)
        p = q = n-1
        d = p+q
        check(any(poly.get((b, a, c, e)) != z for (a, b, c, e), z in poly.items()),
              "one swap really fails")
        check(dimensions(g)[2] == p, "full interaction rank")
        print(f"wheel {n} trees={sum(poly.values())} support={len(poly)}")
        if n == 3:
            expected = {(a, 2-a, b, 2-b): 1 for a, b in product(range(3), repeat=2)}
            expected.update({(a, 1-a, b, 1-b): 1+int(a != b)
                             for a, b in product(range(2), repeat=2)})
            expected[zero] = 1
            check(poly == expected, "wheel 3 polynomial")
            print("wheel 3 coefficients", sorted(poly.items()))
        # Test both uniform substitution and unequal odd lengths.
        boundary = minimum_odd(d)
        lists = [[3]*(2*n), [boundary+2*(i % 3) for i in range(2*n)]]
        if n == 7:
            lists.append([169+2*(i % 3) for i in range(2*n)])
        for lengths in lists:
            big = expand(g, lengths)
            _, H = matrices(big, 0, 0, full=False)
            z = determinant(H)
            if lengths[0] == 3:
                check(z == substitute(poly, 3), "parallel and series substitution")
            else:
                check(sector_test(H, p, q), "rational strict sector")
                baseline_check(g, lengths, z)
                log_lines(z)
                a = alexander(z, d)
                check(all(x*x > y*w for y, x, w in zip(a, a[1:], a[2:])),
                      "strict Alexander log concavity")
                if n == 7:
                    check((len(big[2]), sum(z.values()), a[6]) in {
                        (348, 2688267322644134481, 605898465061106913),
                        (2392, 30315400766052596006701708881, 6838600313559212081530002033)
                    }, "recorded example values")
                    check(sum((-1)**i*x for i, x in enumerate(a)) in (-1, 1),
                          "knot normalization")
                    print(f"mixed example crossings={len(big[2])} determinant={sum(z.values())}")
                    print("absolute Alexander coefficients", a)
    # Independent check on a physically expanded graph, without substitutions.
    check(compare(expand(fig, [3, 3, 3, 3]), False) == substitute(ref, 3),
          "expanded figure-eight")
    for d in range(2, 201):
        m = minimum_odd(d)
        t = Fraction(comb(d, 2), m*m)
        upper = Fraction((m+1)**d+(m-1)**d, 2*m**d)
        lower = 1-Fraction(d, 2*m*m)
        check(upper*(1-t) < 1 and (d+2)*lower*(1-t) > d,
              "rational perturbation threshold")
        for j in range(1, d):
            check(comb(d, j)**2*d**2 >= (d+2)**2*comb(d, j-1)*comb(d, j+1),
                  "binomial margin")


if __name__ == "__main__":
    census()
    examples()
    print("Checks", dict(sorted(checks.items())))
    print("Address space limit in bytes", _limit)
    print("All checks passed, 0 failures")
