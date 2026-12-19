"""Small exhaustive controls for the structural steps, W1, W2, W3 and seven."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from local import boundaries, inspect, member
from revised import mask, boundary, charge, system, counts


def ideals(n, E):
    return [(I, boundary(E, I)) for I, d, z in boundaries(n, E) if z == d and d]


def sum_on(x, U):
    return sum(a for i, a in enumerate(x) if member(U, i))


def div(n, E, values):
    b = [0]*n
    for (a, c), f in zip(E, values):
        b[a] += f
        b[c] -= f
    return tuple(b)


def trees(n, E):
    for T in combinations(range(len(E)), n-1):
        U = {0}
        for _ in range(n):
            for i in T:
                if U.intersection(E[i]):
                    U.update(E[i])
        if len(U) == n:
            yield set(T)


def rounding():
    # Finite feasibility of a rational box via all divergence inequalities.
    # Enumerate integral roundings separately and check directed cut sums.
    rng = Random(31)
    for E in ([(0, 1), (0, 1), (2, 1), (0, 2)],
              [(0, 1), (1, 2), (0, 2), (2, 3), (0, 3), (3, 1)],
              [(0, 1), (0, 2), (3, 1), (3, 2), (0, 3)]):
        n = 1+max(max(e) for e in E)
        T = list(trees(n, E))
        D = ideals(n, E)
        choices = {div(n, E, y): y for y in product((0, 1), repeat=len(E))}
        # W1 with all possible parity vectors in their degree boxes.
        deg = [sum(v in e for e in E) for v in range(n)]
        signs = {div(n, E, z) for z in product((-1, 1), repeat=len(E))}
        lattice = {b for b in product(*(range(-d, d+1, 2) for d in deg))
                   if sum(b) == 0 and all(abs(sum_on(b, U)) <= d for U, d, _ in boundaries(n, E))}
        assert signs == lattice
        for b in lattice:
            y = choices[tuple((a+c)//2 for a, c in zip(b, div(n, E, [1]*len(E))))]
            assert all(2*sum(y[e] for e in C) == len(C)+sum_on(b, I) for I, C in D)
            counts['W1 vectors'] += 1
        for _ in range(80):
            q = rng.randrange(1, 10)
            selected = [rng.choice(T) for _ in range(q)]
            widths = [sum(i in t for t in selected) for i in range(len(E))]
            lo = [rng.randrange(q+1-w) for w in widths]
            hi = [w+a for w, a in zip(widths, lo)]
            caps = []
            for U in range(1, (1 << n)-1):
                cap = sum(hi[i] for i, (a, b) in enumerate(E) if member(U, a) > member(U, b))
                cap -= sum(lo[i] for i, (a, b) in enumerate(E) if member(U, a) < member(U, b))
                caps.append((U, cap))
            B, y = next((b, y) for b, y in choices.items()
                        if all(q*sum_on(b, U) <= cap for U, cap in caps))
            for U, C in D:
                a = sum(y[i] for i in C)
                assert a == sum_on(B, U)
                assert sum(lo[i] for i in C) <= q*a <= sum(hi[i] for i in C)
            counts['boxes'] += 1


def peel(n, E, D, available, tree, k, terms=None):
    assert tree <= available
    a = [int(i in available) for i in range(len(E))]
    f = list(div(n, E, a))
    q = k
    if terms is not None:
        h, x, y = terms
        q = 4
        f[h] -= 4
        f[x] += 2
        f[y] += 2
    assert sum(f) == 0
    bounds = []
    for I, C in D:
        low = (terms is not None and member(I, h) and not (member(I, x)*member(I, y)))
        upper = len(available.intersection(C))-(k-1)
        assert sum_on(f, I) <= q*upper
        assert low or sum_on(f, I) >= q
        bounds.append((I, low, upper))
    # Integer solution in a small box, found by exhaustive enumeration.
    b = next(b for b in product(*(range(z//q, z//q+2) for z in f))
             if not sum(b) and all(sum_on(b, I) <= u and (low or sum_on(b, I) >= 1)
                                   for I, low, u in bounds))
    values = [0]*len(E)
    for i in tree:
        A = {E[i][0]}
        for _ in range(n):
            for j in tree-{i}:
                if A.intersection(E[j]):
                    A.update(E[j])
        values[i] = sum_on(b, mask(A))
    assert div(n, E, values) == b
    J = {i for i in tree if values[i] >= 1}
    for (I, C), (_, low, u) in zip(D, bounds):
        assert len((available-tree).intersection(C)) >= k-2
        assert low or J.intersection(C)
        assert len((available-J).intersection(C)) >= k-1
    counts['W2 peels'] += 1
    return available-J


def peeling():
    for k in (3, 4, 5):
        E = [(0, 1), (0, 2), (1, 2)]*(k-1)+[(0, 2)]
        D = ideals(3, E)
        for H in (set(range(len(E))), set(range(len(E)-1))):
            for i in range(k-1):
                H = peel(3, E, D, H, {3*i, 3*i+1}, k-i)
    G = (5, [(0, 3), (0, 4)]+[(3, 4)]*4+[(3, 1), (3, 2)]*2, 0, 1, 2)
    D, _ = inspect(G, 5)
    n, E = G[:2]
    T = list(trees(n, E))
    for a, b in product(T, repeat=2):
        if not (a & b):
            H = peel(n, E, D, set(range(len(E))), a, 3, G[2:])
            peel(n, E, D, H, b, 2)
            counts["W2 local tree pairs"] += 1
    assert counts["W2 local tree pairs"]
    # Crossing compatibility fact used to extract two tight laminar bases.
    def cross(a, b):
        return bool(a & b and a & ~b and b & ~a and 31 ^ (a | b))
    for a, b, c in product(range(1, 31), repeat=3):
        if cross(a, b) and not cross(b, c) and not cross(a, c):
            assert not cross(a & b, c) and not cross(a | b, c)
            counts["compatibility"] += 1


def branchings():
    # The actual tight-set growth rule on tiny multigraphs.
    for n in (2, 3):
        full = (1 << n)-1
        arcs = [(a, b) for a in range(n) for b in range(n) if a != b]
        for mult in product(range(3), repeat=len(arcs)):
            E = [e for e, m in zip(arcs, mult) for _ in range(m)]
            cuts = [mask(i for i, (a, b) in enumerate(E) if not member(U, a) and member(U, b))
                    for U in range(full+1)]
            for A, B in combinations(range(1, full+1), 2):
                sets = [A, B]
                free = (1 << len(E))-1
                def slack(U):
                    return (free & cuts[U]).bit_count()-sum(not U & S for S in sets)
                if any(slack(U) < 0 for U in range(1, full+1)):
                    continue
                for i in range(2):
                    while sets[i] != full:
                        X = min((U for U in range(1, full+1)
                                 if U & sets[i] and U & ~sets[i] and not slack(U)), key=int.bit_count)
                        e = next(e for e, (a, b) in enumerate(E) if member(free, e)
                                 and member(X & sets[i], a) and member(X & ~sets[i], b))
                        free ^= 1 << e
                        sets[i] |= 1 << E[e][1]
                        assert all(slack(U) >= 0 for U in range(1, full+1))
                        counts["forest extensions"] += 1


def global_tests():
    rng = Random(421)
    for d in range(4, 11):
        for N in range(1, 12):
            for m in range(1, 75):
                if N == 1 or 2*m >= d*N:
                    assert d*(m-N+1) >= (d-2)*m+2
                    counts["W3 levels"] += 1
    # All three-edge boundaries here are trivial, including complements.
    for t in (4, 8, 12, 16, 20):
        for E in ([(0, 1)]*(t-1)+[(0, 2)]+[(2, 1)]*2,
                  [(0, 1)]*(t-3)+[(0, 2), (0, 3), (0, 4)]
                  +[(i, 1) for i in (5, 6, 7)]
                  +[(i+2, (i+j)%3+5) for i in range(3) for j in (0, 1)]):
            n = 1+max(max(e) for e in E)
            assert all(d >= 3+int(1 < I.bit_count() < n-1) for I, d, _ in boundaries(n, E))
            D = ideals(n, E)
            assert min(len(C) for I, C in D) >= t
            for o in range(n):
                R = [(C, 1 if not member(I, o) else -1, t//4+1,
                      I if not member(I, o) else (1 << n)-1-I) for I, C in D]
                for _ in range(3):
                    charge((n, E, None, None, None), system(R, rng), o)
                    counts["global systems"] += 1


def seven():
    # Literal odd cyclic family, independently price its dual at every root.
    n, length = 9, 9
    block = 2+3*(length-1)
    N = n*block
    E, A = [], []
    def layer(i, j):
        if j in (0, length):
            return [i*block+int(j > 0)]*3
        return [i*block+2+3*(j-1)+v for v in range(3)]
    for i in range(n):
        E += [(i*block, ((i+1)%n)*block+1)]*2
        for j in range(1, length+1):
            X, Y = layer(i, j-1), layer(i, j)
            E += list(zip(X, Y))
            if j%2:
                E += list(zip(X[1:], Y[1:]))
            else:
                E += [(X[a], Y[(a+1)%3]) for a in range(3)]
            U = mask(v for s in range(j) for v in layer(i, s))
            F = mask(v for s in range(j, length+1) for v in layer(i, s))
            assert all(member(U, a) >= member(U, b) and member(F, a) <= member(F, b) for a, b in E)
            A += [(i, 1, U), (i, -1, F)]
    assert len(E) < 2*(N-1)
    R = []
    for i, z, U in A:
        assert all(z*(member(U, a)-member(U, b)) >= 0 for a, b in E)
        R.append((i, z, U, boundary(E, U)))
    for omit in range(n):
        L = 0
        load = {z: [0]*len(E) for z in (1, -1)}
        for i, z, U, C in R:
            if i != omit:
                assert not U & (((1 << block)-1) << (block*omit))
                L += 1
                for e in C:
                    load[z][e] += 1
        w = list(map(max, load[1], load[-1]))
        components = list(range(N))
        B = sum(w)
        for i in sorted(range(len(w)), key=w.__getitem__):
            a, b = map(components.__getitem__, E[i])
            if a != b:
                components = [a if v == b else v for v in components]
                B -= w[i]
        assert len(set(components)) == 1
        assert Fraction(B, L) == Fraction(47, 24) < 2
        counts["seven roots"] += block
    print("Seven barrier", N, "vertices", len(E), "arcs, dual", str(Fraction(B, L)))


def run():
    rounding()
    peeling()
    branchings()
    global_tests()
    seven()


def uncross_and_lift():
    from benchmarks import fixtures
    from revised import roots, rows, run_local
    rng = Random(5237)
    for t in (8, 12, 16, 20):
        k = t//4+1
        for label, G in fixtures(t):
            n, E, h, x, y = G
            D, _ = inspect(G, t)
            full = (1 << n)-1
            R = list(rows(G, D, k))
            for z, family in zip((1, -1), roots(G, k)):
                pieces = [U for C, sign, j, U in R if sign == z]
                def gap(U):
                    return max(0, sum(not U & S for S in family)-1)
                for A, B in combinations(pieces, 2):
                    if not (A & B and A & ~B and B & ~A):
                        continue
                    I, U = A & B, A | B
                    assert I and all(z*(member(T, a)-member(T, b)) >= 0
                                     for T in (I, U) for a, b in E)
                    assert gap(I)+gap(U) >= gap(A)+gap(B)
                    assert Counter(boundary(E, A)+boundary(E, B)) == Counter(boundary(E, I)+boundary(E, U))
                    assert I.bit_count()**2+U.bit_count()**2 > A.bit_count()**2+B.bit_count()**2
                    counts["uncrossings"] += 1
                    counts["full unions"] += int(U == full)
            # Add b, u, v and t copies each of bu and bv. Use colorings
            # that omit a specified color on each outside bundle.
            b, u, v = n, n+1, n+2
            all_edges = E+[(b, h), (x, u), (y, v)]+[(b, u)]*t+[(b, v)]*t
            reduced = [(3, 0), (0, 1), (0, 2)]+[(3, 1)]*t+[(3, 2)]*t
            orig = ideals(n+3, all_edges)
            quotient = ideals(4, reduced)
            assert min(len(C) for I, C in orig) >= t
            inside = [run_local((n, E, h, p, q), t, rng) for p, q in ((x, y), (y, x))]
            palette = set(range(k))
            for entrance, cx, cy in product(range(k), repeat=3):
                outer = [entrance, cx, cy]
                for omitted in (cx, cy):
                    seq = sorted(palette-{omitted})
                    outer.extend(seq[j%len(seq)] for j in range(t))
                ok = all({outer[i] for i in C} == palette for I, C in quotient)
                if not ok:
                    assert cx == cy != entrance
                    continue
                swap = cx != cy and entrance == cx
                order = list(dict.fromkeys(([cx, cy] if swap else [cy, cx])+list(range(k))))
                color = [order[c.bit_length()-1] for c in inside[swap]]+outer
                assert all({color[i] for i in C} == palette for I, C in orig)
                counts["full lifts"] += 1
    assert counts["full unions"] > 0
