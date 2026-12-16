#!/usr/bin/env python3
"""Exact certificates for QUDIT_QMC_RESULTS.md. Python 3.10+ on Linux."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, isqrt

checks = 0


def require(ok, label="identity"):
    global checks
    checks += 1
    if not ok:
        raise ArithmeticError(str(label))


def pairs(n):
    return list(combinations(range(n), 2))


def psd(a):
    # Positive diagonal scaling of Schur complements, with exact division.
    h = len(a)
    old = 1
    null = 0
    for k in reversed(range(h)):
        x = a[k]
        p = x[k]
        if p == 0:
            require(not any(x[:k]), "zero pivot")
            null += 1
            continue
        require(p > 0, ("pivot", k, p))
        for i in range(k):
            row = a[i]
            y = x[i]
            for j in range(i+1):
                q, r = divmod(p*row[j]-y*x[j], old)
                if r:
                    raise ArithmeticError("nonintegral elimination")
                row[j] = q
        old = p
    require(True, "all divisions")
    return null


def parts(n, h, cap):
    if not n:
        yield ()
    elif h:
        for i in range(min(n, cap), 0, -1):
            for tail in parts(n-i, h-1, i):
                yield (i,)+tail


def tableaux(shape):
    if not shape:
        yield ()
    for i, size in enumerate(shape):
        if i+1 == len(shape) or size > shape[i+1]:
            sub = tuple(x for x in shape[:i]+(size-1,)+shape[i+1:] if x)
            for smaller in tableaux(sub):
                yield smaller+(size-1-i,)


@lru_cache(None)
def forms(shape):
    # Rational seminormal coordinates. Basis lengths symmetrize all generators.
    n = sum(shape)
    T = list(tableaux(shape))
    m = len(T)
    idx = {t: i for i, t in enumerate(T)}
    rows = []
    norm = [None]*m
    norm[0] = F(1)
    adj = [[] for _ in T]
    for k in range(n-1):
        gen = []
        for i, t in enumerate(T):
            u = F(1, t[k+1]-t[k])
            j = idx.get(t[:k]+(t[k+1], t[k])+t[k+2:], i)
            require((i == j) == (abs(u) == 1))
            if i != j:
                adj[i].append((j, (1-u)/(1+u)))
            gen.append((j, u))
        rows.append(gen)
    stack = [0]
    while stack:
        i = stack.pop()
        for j, scale in adj[i]:
            a = norm[i]*scale
            if norm[j] is None:
                norm[j] = a
                stack.append(j)
            require(norm[j] == a and a > 0)
    den = 1
    ans = {}
    for a, b in pairs(n):
        mat = [[F(int(i == j)) for j in range(m)] for i in range(m)]
        for k in list(range(a, b))+list(range(b-2, a-1, -1)):
            for i, (j, u) in enumerate(rows[k]):
                if j == i:
                    if u < 0:
                        mat[i] = [-x for x in mat[i]]
                elif i < j:
                    v, w = mat[i], mat[j]
                    dif = [u*(x-y) for x, y in zip(v, w)]
                    mat[i] = [x+y for x, y in zip(w, dif)]
                    mat[j] = [x+y for x, y in zip(v, dif)]
        entries = []
        for i in range(m):
            for j in range(i+1):
                x = mat[i][j]*norm[i]
                require(x == mat[j][i]*norm[j])
                if x:
                    den = den*x.denominator//gcd(den, x.denominator)
                    entries.append((i, j, x))
        ans[a, b] = entries
    for x in norm:
        den = den*x.denominator//gcd(den, x.denominator)
    return ([int(x*den) for x in norm],
            {e: [(i, j, int(v*den)) for i, j, v in L] for e, L in ans.items()})


def canonical(k, n, edges):
    nb = [set() for _ in range(n)]
    for i, j in edges:
        nb[i].add(j)
        nb[j].add(i)
    groups = [list(range(k)), list(range(k, n))]
    while True:
        colors = {a: i for i, g in enumerate(groups) for a in g}
        info = [(colors[v], tuple(sorted(colors[u] for u in nb[v]))) for v in range(n)]
        new = [[v for v in range(n) if info[v] == s] for s in sorted(set(info))]
        if len(new) == len(groups):
            break
        groups = new
    def rename(order):
        label = {v: i for i, v in enumerate(sum(order, ()))}
        return tuple(sorted(tuple(sorted((label[i], label[j]))) for i, j in edges))
    return min(rename(o) for o in product(*(permutations(g) for g in groups)))


def blossoms():
    # k internal vertices and f odd pendant incidences. f_v <= 1.
    internal = {()}
    count = 0
    spectra = 0
    for k in range(1, 7):
        internal = {canonical(k, k, e+tuple((i, k-1) for i in range(k-1) if m >> i & 1))
                    for e in internal for m in range(1 << (k-1))}
        require(len(internal) == (1, 2, 4, 11, 34, 156)[k-1])
        seen = set()
        for f in range(1, min(k, 13-2*k)+1, 2):
            for e in internal:
                deg = [sum(i in a for a in e) for i in range(k)]
                for sel in combinations(range(k), f):
                    if any(deg[i]+int(i in sel) < 3 for i in range(k)):
                        continue
                    def extend(rest, out, edges):
                        nonlocal count, spectra
                        if rest:
                            extend(rest[1:], out+1, edges+((rest[0], out),))
                            for j in range(1, len(rest)):
                                extend(rest[1:j]+rest[j+1:], out+1,
                                       edges+((rest[0], out), (rest[j], out)))
                            return
                        key = canonical(k, out, edges)
                        if key in seen:
                            return
                        seen.add(key)
                        count += 1
                        t = k+f//2
                        for shape in parts(out, 3, out):
                            if len(shape) < 3:
                                continue
                            c = sum(x*(x-1)//2-i*x for i, x in enumerate(shape))
                            # Complementary edges each have swap at most 1.
                            if out*(out-1)//2-len(key) <= t+c:
                                continue
                            norm, matrices = forms(shape)
                            a = [[0]*i+[t*x] for i, x in enumerate(norm)]
                            for uv in key:
                                for i, j, x in matrices[uv]:
                                    a[i][j] += x
                            psd(a)
                            spectra += 1
                    extend(sel, k, e)
    require((count, spectra) == (124, 325))
    print("qutrit blossom graphs", count, "nontrivial forms", spectra)


def eta(d):
    return {3: F(5, 8), 4: F(3, 4), 5: F(67, 84), 6: F(54, 65),
            7: F(289, 341)}.get(d, 1-F(5, 3*(d+4)))


def cycle_array(d, m, steps):
    r = m-d
    v = {s: 0 for s in combinations(range(m), r)}
    for bits in product(range(2), repeat=r):
        v[tuple(sorted(i+b*(m//2) for i, b in enumerate(bits)))] = (-1)**sum(bits)

    def sw(s, i, j):
        return tuple(sorted(j if a == i else i if a == j else a for a in s))

    for _ in range(steps):
        v = {s: m*x+sum(v[sw(s, i, (i+1) % m)] for i in range(m))
             for s, x in v.items()}
    for a in combinations(range(m), r-1):
        require(sum(x for s, x in v.items() if set(a) <= set(s)) == 0)
    D = sum(x*x for x in v.values())
    require(D > 0)
    for h in range(1, m//2+1):
        loss = sum((x-v[sw(s, i, (i+h) % m)])**2
                   for i in range(m) for s, x in v.items())
        g = 1-F(d*loss, 2*m*(d+1)*D)
        require(g >= (eta(d) if h == 1 else 0), (m, h, g))


def cycles():
    v = [2, 0, -1, -1, -1, -1, 0, 1, 0, 1]
    M = dict(zip(pairs(5), v))
    def entry(i, j):
        return M[tuple(sorted((i, j)))]
    for i in range(5):
        require(sum(entry(i, j) for j in range(5) if i != j) == 0)
    for h in (1, 2):
        N = sum((entry(i, k)-entry((i+h) % 5, k))**2 for i in range(5)
                for k in range(5) if k not in (i, (i+h) % 5))
        require(1-F(3*N, 20*sum(x*x for x in v)) == (F(67, 100), F(13, 100))[h-1])
    for d in range(4, 9):
        for r in range(1, 4):
            cycle_array(d, d+r, 2 if (d, r) == (4, 3) else 50)
        delta = F(2*(d-2), 5*d-4)
        require(delta == (1-F(1, d)-F(1, 2))/(F(5, 4)-F(1, d)))
        # Affine in the quotient. Use the extra hook at quotient 2, remainder 1.
        for r in range(d):
            q0 = 1 if r == 0 or r >= 4 else 2
            require(1-delta <= d*(1-eta(d)))
            for q in (q0, q0+1):
                k = q*d+r
                blocks = q+int(r > 0)
                loss = blocks-(blocks-1)*delta
                if q == 2 and (r == 1 or (d, r) == (6, 2)):
                    v = {4: [-1, -1, 0, 1, 1], 5: [-2, -2, -1, 1, 2, 2],
                         6: [-1]*3+[0]+[1]*3, 7: [-1]*4+[1]*4,
                         8: [-1]*4+[0]+[1]*4}[d]
                    require(sum(v) == 0)
                    L = F(d, (d+1)*sum(a*a for a in v))
                    require((max(v)-min(v))**2*L <= 1)
                    loss = 2-delta+r*L*sum((x-y)**2 for x, y in zip(v, v[1:]))
                require(loss <= (1-eta(d))*k, (d, k, loss, eta(d)))
    require(240*3 <= 5*12**2)
    require(2+F(49, 20) >= 7*eta(3))
    require(2*2+1 >= 8*eta(3))


def constants(d, bip):
    b = d-1
    B = F(b, 2*d)
    s = F(2, b) if bip else (F(14, 15) if d == 3 else F(2*(d+2), b*(d+2)+1))
    C = (1-B)*eta(d)*s
    T = F(81, 100) if d == 3 else F(b+3, b+4)
    R = (1 if d == 3 else eta(d) if d == 4 else
         eta(d)*(F(2, b-1) if bip else F(2*d, (b-1)*d+1)))
    return B, C, T, (1-B)*R


def matching_ratio(d, bip):
    B, C, T, D = constants(d, bip)
    require(C < B and D > C)
    h = (1-T)*(B-C)/((1+T)*D-(1-T)*C)
    v = 2*(B+(1-h)*C*T)/(1+T)
    require(0 < h < 1 and B+(1-h)*C+h*D == v)
    require(2*B > v > B+C)
    require((d-1)*T+4*T-3 == d-1 and d*T > d-1)
    return v


def mul(a, b):
    x, y = a
    z, w = b
    return (x*z-y*w, x*w+y*z)


def dot(a, b):
    return sum(x*z+y*w for (x, y), (z, w) in zip(a, b))


def plus(a, b):
    return (a[0]+b[0], a[1]+b[1])


def scale(a, k):
    return (a[0]*k, a[1]*k)


def conj(a):
    return (a[0], -a[1])


def prod(xs):
    a = 1
    for x in xs:
        a *= x
    return a


def cprod(xs):
    a = (1, 0)
    for x in xs:
        a = mul(a, x)
    return a


def transform(state, bases):
    # Physical rows, frame columns. Unnormalized integer amplitudes.
    for i, U in enumerate(bases):
        new = {}
        for word, z in state.items():
            for a in range(3):
                w = word[:i]+(a,)+word[i+1:]
                new[w] = plus(new.get(w, (0, 0)), mul(U[a][word[i]], z))
        state = new
    return state


def swapped(w, i, j):
    u = list(w)
    u[i], u[j] = u[j], u[i]
    return tuple(u)


def direct(state, norm, i, j):
    require(dot(state.values(), state.values()) == norm)
    return F(dot(state.values(), (state[swapped(w, i, j)] for w in state)), norm)


def cartan_test(n, E):
    # All three levels, complex phases and nonidentical local frames.
    U = [[[(2 if (a+i) % 3 != b else -1, 0) for b in range(3)]
          for a in range(3)] for i in range(n)]
    A = [[1, 2, 2][i % 3:]+[1, 2, 2][:i % 3] for i in range(n)]
    for V, row in zip(U, A):
        require(sum(x*x for x in row) == 9)
        for a in range(3):
            for b in range(3):
                require(dot(V[a], V[b]) == 9*int(a == b))

    def phase(i, j, a, b):
        if i > j:
            return phase(j, i, b, a)
        if (i, j) not in E:
            return (5, 0)
        return [(3, 4), (5, 0), (0, -5), (-4, 3), (3, -4)][(2*a*b+a+3*b+i+j) % 5]
    state = transform({w: scale(cprod(phase(i, j, w[i], w[j]) for i, j in E),
                                prod(A[k][x] for k, x in enumerate(w)))
                       for w in product(range(3), repeat=n)}, U)
    for i, j in pairs(n):
        S = (0, 0)
        def ov(a, b):
            return sum(U[i][x][a][0]*U[j][x][b][0] for x in range(3))
        for a, b, c, f in product(range(3), repeat=4):
            t = mul(phase(i, j, a, b), conj(phase(i, j, c, f)))
            for k in range(n):
                if k in (i, j):
                    continue
                z = (0, 0)
                for x in range(3):
                    h = cprod((phase(i, k, a, x), phase(j, k, b, x),
                               conj(phase(i, k, c, x)), conj(phase(j, k, f, x))))
                    z = plus(z, scale(h, A[k][x]**2))
                t = mul(t, z)
            S = plus(S, scale(t, A[i][a]*A[j][b]*A[i][c]*A[j][f]*ov(c, b)*ov(a, f)))
        require(S[1] == 0)
        require(F(S[0], 9**4*25*(9*625)**(n-2)) ==
                direct(state, 81**n*25**len(E), i, j), ("cartan", n, i, j))


def rotation_test(n, E, colors, real, imag, rad):
    state = {(0,)*n: (1, 0)}
    norm = 1
    cs = {}
    for h, (i, j) in enumerate(sorted(E)):
        a, b, c = [(4, 3, 5), (12, 5, 13), (24, 7, 25)][h % 3]
        cs[i, j] = cs[j, i] = (F(a*a-b*b, c*c), F(2*a*b, c*c))
        nxt = {}
        for w, z in state.items():
            v = tuple(x ^ int(k in (i, j)) for k, x in enumerate(w))
            nxt[w] = plus(nxt.get(w, (0, 0)), scale(z, a))
            nxt[v] = plus(nxt.get(v, (0, 0)), mul(z, (0, b)))
        state = nxt
        norm *= c*c
    # Each logical word has even parity, so the common square root on
    # every transverse column can be handled by integer rescaling.
    require(2*rad*(real**2+imag**2) == 100)
    require(all(sum(w) % 2 == 0 for w in state))
    state = {w: scale(z, rad**(sum(w)//2)) for w, z in state.items()}
    co = F(rad*(real**2-imag**2), 50)
    si = F(2*rad*real*imag, 50)
    U = [[[(10, 0), (0, 0)] if a == col else [(0, 0), (real, imag)]
          for a in range(3)] for col in colors]
    state = transform(state, U)
    for i, j in pairs(n):
        K = [k for k in range(n) if k not in (i, j)]
        def C(i, k):
            return cs.get((i, k), (F(1), F(0)))[0]
        def S(i, k):
            return cs.get((i, k), (F(1), F(0)))[1]
        A, B = (prod(C(v, k) for k in K) for v in (i, j))
        dm, dp = (prod(C(i, k)*C(j, k)+s*S(i, k)*S(j, k) for k in K) for s in (1, -1))
        Z, Y = (dm+dp)*F(1, 2), (dm-dp)*F(1, 2)
        same = (1+Z+Y)/2
        diff = (1-Z)/4+(1-(A+B)*C(i, j)+Z)/16-(co*Y+si*(A+B)*S(i, j))/4
        require(direct(state, norm*100**n, i, j) ==
                (same if colors[i] == colors[j] else diff), ("rotation", i, j, E))


def matrix_checks():
    # Orthogonal, unnormalized generators, including the imaginary off-diagonals.
    for d in (2, 3, 4, 5, 6):
        gens = []
        for i, j in pairs(d):
            gens += [({(i, j): 1, (j, i): 1}, 2), ({(i, j): 1, (j, i): -1}, -2)]
        for k in range(1, d):
            gens.append(({(a, a): 1 if a < k else -k for a in range(k+1)}, k*(k+1)))
        for a, b, c, e in product(range(d), repeat=4):
            require(sum(F(T.get((a, c), 0)*T.get((b, e), 0), norm) for T, norm in gens)
                    + F(int(a == c and b == e), d) == int(a == e and b == c))
    for n in range(2, 6):
        graphs = [("star", [(0, i) for i in range(1, n)])]
        if n <= 4:
            graphs.append(("clique", pairs(n)))
        if n >= 4:
            graphs.append(("cycle", [(i, i+1) for i in range(n-1)]+[(0, n-1)]))
        words = list(product(range(3), repeat=n))
        for name, E in graphs:
            blocks = {}
            for w in words:
                blocks.setdefault(tuple(sorted(w)), []).append(w)
            # Bound on -sum S. C5 uses a rational upper bound.
            t = {"star": min(2, n-1), "clique": min(len(E), 2) if n == 4 else len(E),
                 "cycle": 2 if n == 4 else 4}[name]
            zeros = 0
            for block in blocks.values():
                idx = {w: r for r, w in enumerate(block)}
                a = [[0]*k+[t] for k in range(len(block))]
                for i, j in E:
                    tr = 0
                    for k, w in enumerate(block):
                        l = idx[swapped(w, i, j)]
                        require(swapped(block[l], i, j) == w)
                        if l <= k:
                            a[k][l] += 1
                        tr += int(l == k)
                    require(0 <= tr <= len(block))
                zeros += psd(a)
            if (n, name) != (5, "cycle"):
                require(zeros > 0, (n, name, t))
            walk_checks(n, E)
            cartan_test(n, set(E))
            for cols in ((0,)*n, tuple(j % 3 for j in range(n))):
                for phase in ((7, 1, 1), (3, 1, 5), (5, 5, 1)):
                    rotation_test(n, set(E), cols, *phase)
    # P4 threshold. Check 243/100 I + sum S positive definite.
    words = list(product(range(3), repeat=4))
    a = [[0]*k+[243] for k in range(len(words))]
    for k, w in enumerate(words):
        for i in range(3):
            j = words.index(swapped(w, i, i+1))
            if j <= k:
                a[k][j] += 100
    require(psd(a) == 0)


def atan_bounds(q):
    lo = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(10))
    return lo, lo+F(1, 21*q**21)


def hermite():
    a, b = atan_bounds(5)
    c, e = atan_bounds(239)
    L, U = 16*a-4*e, 16*b-4*c
    require(F("3.14159") < L < U < F("3.14160"))
    require(9/(8*U) > F(".358") and 9/(16*L**2) < F(".0571"))
    require(1-F(1, 3)-F(9, 8)*9/(8*U)-9/(16*U**2) < F(".207"))
    require(P(F(0)) < F(".712") and F(8, 7)*P(F(4, 5)) < F(".94"))
    g = F(11, 50)
    require((1-g)*F(2, 3)+g*F(".712") == F(4229, 6250) < F(".677"))
    require(((1-g)*F(58, 45)+g*F(".94"))*F(5, 9) == F(9091, 13500) < F(".677"))
    require(36*F(".04475")**2 < 96*F(".0571")*F(".207"))


def P(z):
    t = (1+3*z)/8
    return F(2, 3)+F(".358")*t-F(".0571")*t*t+F(".04475")*t**3-F(".207")*t**4


def sqrtlo(x):
    require(x >= 0)
    return F(isqrt((x.numerator*10**24)//x.denominator), 10**12)


# w, probability of circuit, probability of high graph, finite guarantee
rules = {
    "general": (5, 16310, 78, 67366),
    "triangle-free": (17, 17615, 134, 67394),
    "bipartite": (47, 22719, 504, 72200)
}


def boxes(kind):
    bip = kind == "bipartite"
    tri = kind != "general"
    w, g, h, target = rules[kind]
    w, g, h, target = F(w, 1000), F(g, 100000), F(h, 100000), F(target, 100000)
    B, C, T, D = constants(3, bip)
    require(0 < h < 1-g and 0 < w < F(1, 20))
    reserve = F(1, 100000)
    if not bip:
        require((1-g-h)*2*B > (target+reserve)*F(2, 3))
    # For bipartite, negative z only decreases the right hand side.
    stack = [(F(0), T, 0), (T, F(1), 1)]
    if not bip:
        stack.append((F(-1, 3), F(0), 0))
    leaves = 0
    while stack:
        l, r, high = stack.pop()
        x, y = max(l, F(0)), max(r, F(0))
        L = w*(2-x)
        a = 1-L
        S = sqrtlo((2-w*x)*w*x)
        if bip:
            circuit = (1+a*a+2*S*a)/2
        else:
            p, q = P(l), P(r)
            require(F(2, 3) <= p <= q <= 1)
            loss_z = (3*q/4-F(1, 2))*2*L
            loss_y = 0 if tri else max(0, (1-p)/2-p/5)*2*L
            loss_11 = q/16*(F(12, 5)*w*y+(1 if tri else 4)*L*L)
            circuit = p-loss_z-loss_y-loss_11+p*(1 if tri else F(3, 5))*S*a/2
        lhs = (1-g-h)*2*(B+C*x)+h*2*(B+high*D)+g*circuit
        if lhs >= (target+reserve)*(1+r):
            leaves += 1
            require(True)
        else:
            require(r-l > F(1, 10**10), (kind, l, r, lhs-(target+reserve)*(1+r)))
            m = (l+r)/2
            stack.extend([(l, m, high), (m, r, high)])
    return target, leaves


def walk_bound(d):
    B = F(d-1, 2*d)
    m = (3*d).bit_length()
    best = B
    for j in range((2*m).bit_length()):
        t = 1 << j
        J = 1 << ((2*m+t-1)//t)
        require(J**t >= (3*d+1)**2)
        best = max(best, min(B*24*t/(24*t-1), B+(1-B)/(96*J)))
    return best


@lru_cache(None)
def node(N, j):
    if j == 1:
        return F(0)
    l, r = 0, 1 << 60
    while r-l > 1:
        a = (l+r)//2
        if a**(j-1)*N <= 1 << (60*(j-1)):
            l = a
        else:
            r = a
    require(l**(j-1)*N <= 1 << (60*(j-1)) < r**(j-1)*N)
    return F(l*(j-1), j << 60)


def metric_test(d, N, target, old=False):
    B, C, _, _ = constants(d, False)
    if old:
        C = (1-B)*F(2*(d+2), (d-1)*(d+2)+1)*F(d+1, d+3)
    require(d <= N <= 2*d)
    R = F(N-d+1, 2*N)
    M = (1-B)*(1-F(2*d*(N-d), N*(N-1)))
    if target <= B+C:
        return True
    require(target > 2*C)
    # x=R*t^2. The line from matching wins from the exact crossover.
    limit = (target-B-C)/(target-2*C)
    end = sqrtlo(limit/R)+F(1, 10**12)
    if end > 1:
        return False
    if B+M*node(N, 24) < target:
        return False
    for j in range(1, 24):
        l, r = F(1, j+1), min(end, F(1, j))
        if l > r:
            continue
        a = M*(node(N, j)-node(N, j+1))*j*(j+1)
        b = B+M*node(N, j+1)-a*l
        t = min(r, max(l, -a/(2*R*target)))
        if b+a*t < target*(1-R*t*t):
            return False
    return True


def metric_best(d, N):
    l, r = 50000, 100000
    while r-l > 1:
        m = (l+r)//2
        if metric_test(d, N, F(m, 100000)):
            l = m
        else:
            r = m
    return l


def octopus_test(n, center, weights):
    # The signed representation in the full ternary word space.
    W = sum(weights)
    edges = {tuple(sorted((center, i))): W*x for i, x in enumerate(weights) if i != center}
    for i, j in pairs(n):
        if center not in (i, j):
            edges[i, j] = -weights[i]*weights[j]
    blocks = {}
    for w in product(range(3), repeat=n):
        blocks.setdefault(tuple(sorted(w)), []).append(w)
    for words in blocks.values():
        idx = {w: i for i, w in enumerate(words)}
        a = [[0]*i+[sum(edges.values())] for i in range(len(words))]
        for (i, j), c in edges.items():
            for k, w in enumerate(words):
                h = idx[swapped(w, i, j)]
                if h <= k:
                    a[k][h] += c
        psd(a)


def filter_test(d):
    # The input is two independent normalized alternating pair projectors.
    norm = 0
    sums = {e: 0 for e in pairs(4)}
    for (a, b), (c, e) in product(pairs(d), repeat=2):
        v = {}
        for u, s in (((a, b), 1), ((b, a), -1)):
            for w, t in (((c, e), 1), ((e, c), -1)):
                x = u+w
                y = swapped(x, 1, 2)
                v[x] = v.get(x, 0)+2*s*t
                v[y] = v.get(y, 0)-s*t
        norm += sum(x*x for x in v.values())
        for i, j in sums:
            sums[i, j] += sum(x*v.get(swapped(w, i, j), 0) for w, x in v.items())
    Z = F(5, 4)-F(1, d)
    require(norm == 16*len(pairs(d))**2*Z)
    gains = {e: (1-F(d*s, norm))/(d+1) for e, s in sums.items()}
    require(gains[0, 1] == gains[2, 3] == (1-F(1, d))/Z)
    require(gains[0, 2] == gains[1, 3] == (F(1, 4)-F(1, d))/Z)
    require(gains[1, 2] == (1-F(1, d))/Z)
    require(gains[0, 3] == 1/(d*(d-1)*Z))


def bipartite_test():
    for E in ([(0, 1)], [(0, 1), (0, 2), (0, 3)],
              [(0, 1), (1, 2), (2, 3), (0, 3)]):
        n = max(max(e) for e in E)+1
        left = {0, 2} if len(E) == 4 else {0}
        # Direct rotation. The right frame sends |0> to |1> and |1> to i|0>.
        state = {tuple(int(i not in left) for i in range(n)): 1}
        for i, j in E:
            out = {}
            right = j if i in left else i
            for x, val in state.items():
                y = tuple(a ^ int(k in (i, j)) for k, a in enumerate(x))
                out[x] = out.get(x, 0)+4*val
                out[y] = out.get(y, 0)+(-3 if x[right] else 3)*val
            state = out
        norm = 25**len(E)
        require(sum(x*x for x in state.values()) == norm)
        for i, j in E:
            a, b = [F(7, 25)**(sum(v in e for e in E)-1) for v in (i, j)]
            s = sum(x*state.get(swapped(w, i, j), 0) for w, x in state.items())
            require(2*(1-F(s, norm)) == 1+a*b+F(24, 25)*(a+b))


def word_inequality(n, diagonal, terms):
    # diagonal I + sum c_ij S_ij, with a common integer denominator removed
    blocks = {}
    for w in product(range(3), repeat=n):
        blocks.setdefault(tuple(sorted(w)), []).append(w)
    for words in blocks.values():
        idx = {w: i for i, w in enumerate(words)}
        mat = [[0]*i+[diagonal] for i in range(len(words))]
        for (i, j), c in terms.items():
            for k, w in enumerate(words):
                h = idx[swapped(w, i, j)]
                if h <= k:
                    mat[k][h] += c
        psd(mat)


def walk_checks(n, edges):
    # Independent tests of (3) and (21) as operator inequalities.
    w = {e: k+1 for k, e in enumerate(edges)}
    W = sum(w.values())
    deg = [sum(x for e, x in w.items() if i in e) for i in range(n)]
    A = [[F(w.get(tuple(sorted((i, j))), 0), deg[i]) for j in range(n)] for i in range(n)]
    D = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    mass = {e: F(0) for e in pairs(n)}
    for t in range(1, 9):
        for i, j in mass:
            mass[i, j] += deg[i]*D[i][j]
            require(deg[i]*D[i][j] == deg[j]*D[j][i])
        if t in (2, 4, 8):
            terms = {e: t*(2*t-1)*w.get(e, 0)-mass[e] for e in mass}
            den = prod(x.denominator for x in terms.values())
            terms = {e: int(c*den) for e, c in terms.items()}
            word_inequality(n, sum(terms.values()), terms)
        D = [[sum(D[i][k]*A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    for v in ([1]*n, [(-1)**i*(i+1) for i in range(n)], deg):
        diag = 8*sum(a*a for a in v)-2*sum(v[i]*v[j] for i, j in pairs(n))
        word_inequality(n, diag, {(i, j): 6*v[i]*v[j] for i, j in pairs(n)})
    require(W*2 == sum(deg))


def local_checks():
    for length in (2, 3, 4):
        # A simple path suffices by relabeling and deleting closed subwalks.
        terms = {(i, i+1): length for i in range(length)}
        terms[0, length] = -1
        word_inequality(length+1, length**2-1, terms)
    for flags in product(range(2), repeat=6):
        word_inequality(4, 3, dict(zip(pairs(4), flags)))
    require(240*9*3*13 <= 10*5*12**3 and 240*3*14 <= 5*13**3)
    for d, old in zip((4, 5, 6), (F(113, 168), F(5, 8), F(323, 540))):
        B = F(d-1, 2*d)
        require(old == B+(1-B)*F(2*(d+1), (d-1)*(d+3)))
        require(eta(d) <= 1-F(1, d))
    # Three-site alternating projector is nonzero for d=3.
    a = {w: (-1)**sum(w[i] > w[j] for i, j in pairs(3))
         for w in permutations(range(3))}
    for e in pairs(3):
        require(all(a[swapped(w, *e)] == -x for w, x in a.items()))


def run():
    matrix_checks()
    local_checks()
    bipartite_test()
    for n in range(2, 6):
        for j in range(n):
            octopus_test(n, j, [0 if i == j else 1+i for i in range(n)])
    for d in (4, 5, 6):
        filter_test(d)
    cycles()
    hermite()
    blossoms()
    print("d = 3")
    for kind in rules:
        q, leaves = boxes(kind)
        print(kind, q, "certified intervals", leaves)
    print("d | general and triangle-free | explicit bipartite")
    table = {4: (4, 65779), 5: (5, 61889), 6: (6, 59575), 7: (8, 0),
             8: (9, 0), 9: (11, 0), 10: (13, 55624), 20: (40, 53375),
             50: (100, 52311), 100: (200, 52147), 1000: (2000, 51762),
             10000: (20000, 51486), 1000000: (2000000, 50944)}
    for d, (N, printed) in table.items():
        met = F(metric_best(d, N), 100000)
        require(metric_test(d, N, met))
        if printed:
            require(metric_test(d, N, F(printed, 100000), old=True), ("baseline", d))
        w = walk_bound(d)
        vals = [max(matching_ratio(d, b), met, w) for b in (False, True)]
        print(d, *vals, "floor x 100000", *(int(v*100000) for v in vals))
    print("walk example at d = 2^1024, surplus over 1/2 at least 1/25000")
    require(walk_bound(1 << 1024) >= F(1, 2)+F(1, 25000))
    print(checks, "checks, 0 failures")
    print("peak RSS", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, "KiB")


if __name__ == "__main__":
    run()
