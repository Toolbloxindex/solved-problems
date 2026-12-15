#!/usr/bin/env python3
"""Independent exact checks for rainbow-free zero-sum families. Standard library only.

Run with python3 -I -B verify_rainbow_zerosum.py, or append p k [decimal_places]
to isolate the standard base alone. All bounds use integers or Fractions.
"""
import resource
import sys

# A hard virtual address space limit, including interpreter and libraries.
LIMIT = 240_000_000
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
cap = min(v for v in (LIMIT, soft, hard) if v != resource.RLIM_INFINITY)
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
if not __debug__:
    raise RuntimeError("Run without -O so the checks cannot be skipped")

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, isqrt, prod


def series(p, t):
    return sum(t**i for i in range(p))


def critical(p, x, t):
    return sum((i*x.denominator - (p-1)*x.numerator)*t**i for i in range(p))


def root_floor(y, d, scale):
    """Integer floor of scale times the positive d-th root of y."""
    z = y.numerator * scale**d // y.denominator
    if d == 2:
        return isqrt(z)
    a, b = 0, 1 << ((z.bit_length() + d - 1)//d)
    while b-a > 1:
        c = (a+b)//2
        if c**d <= z:
            a = c
        else:
            b = c
    assert a**d <= z < (a+1)**d
    return a


def interval_power(lo, hi, d, digits):
    scale = 10**digits
    return (Q(root_floor(lo, d, scale), scale),
            Q(1 + root_floor(hi, d, scale), scale))


def isolate(p, x, digits=13):
    """Enclose the minimizing t and H_p(x) by rational monotonicity."""
    assert p >= 2 and 0 < x < Q(1, 2)
    a, b = Q(0), Q(1)
    for _ in range(4*(digits+7) + p.bit_length() + x.denominator.bit_length()):
        t = (a+b)/2
        if critical(p, x, t) < 0:
            a = t
        else:
            b = t
    assert 0 < a < b < 1 and critical(p, x, a) < 0 <= critical(p, x, b)
    d, e = x.denominator, (p-1)*x.numerator
    lo = series(p, a)**d / b**e
    hi = series(p, b)**d / b**e
    l, h = interval_power(lo, hi, d, digits)
    assert l**d <= lo <= hi < h**d and h-l <= Q(2, 10**digits)
    return (a, b), (l, h)


def fixed(q, digits):
    z = q * 10**digits
    assert z.denominator == 1
    a, b = divmod(z.numerator, 10**digits)
    return str(a) + "." + str(b).zfill(digits)


def sau(p, bounds):
    l, h = bounds
    return interval_power(p*l, p*h, 2, 13)


def rounded(bounds, decimal):
    radius = Q(1, 2 * 10**len(decimal.split(".")[1]))
    assert Q(decimal)-radius < bounds[0] <= bounds[1] < Q(decimal)+radius


def numerical():
    t, s, w = Q(21, 37), Q(659, 1000), Q(577, 1000)
    u5, u3, u4 = series(5, t)/t, series(3, s*s)/s, (1+w*w)**2/w
    assert 0 < t < s < 1 and 0 < w < 1
    assert u5 == Q(4078741, 1063713) < Q("3.8344375")
    assert u3 == Q(1622880986961, 659000000000) < Q("2.4626419")
    assert u4 == Q(1776699719041, 577000000000)
    assert 25*(1+3*t) == Q(2500, 37)
    for x, label in [(u5, "3.8344374845"), (u3, "2.4626418619"),
                     (u4, "3.0792022860"), (Q(2500, 37), "67.56756757")]:
        rounded((x, x), label)
    c5, c3 = Q(383443, 100000), Q(12313, 5000)
    r5, r3 = Q(1050517, 1850000), Q(12313, 18680)
    A, B = Q(259, 132), Q(1641556241, 402930000000000)
    C, E = Q(467, 250), Q(25651, 934000000)
    assert min(A, B, C, E) > 0
    assert A == Q(3, 4)+Q(40, 33) and 2*A*r5 == c5-1-Q(20, 33)
    assert C == 1+Q(217, 250) and 2*C*r3 == c3
    assert B == 1-Q(20, 33)**2-A*r5**2 and E == 1-Q(217, 500)**2-C*r3**2
    # Polynomial identity testing at > degree distinct rational points is exact.
    for i in range(-4, 9):
        x = Q(i, 3)
        assert series(5, x)-c5*x == (x*x+x/2-Q(20, 33))**2 + A*(x-r5)**2+B
        assert series(3, x*x)-c3*x == (x*x-Q(217, 500))**2 + C*(x-r3)**2+E
        assert 27*(1+x)**4-256*x == (3*x-1)**2*(3*x*x+14*x+27)
        assert critical(5, Q(1, 4), x) == 4*(3*x**4+2*x**3+x*x-1)
        assert critical(3, Q(1, 4), x*x) == 2*(3*x**4+x*x-1)
        assert critical(2, Q(1, 4), x) == 3*x-1
    assert critical(5, Q(1, 4), 1) == 20
    assert critical(2, Q(1, 4), Q(1, 3)) == 0
    assert (1+Q(1, 3))**4*3 == Q(256, 27) == Q(16, 3)**2/3
    assert Q(256, 27) < u4**2 and u4**4 < Q(4096, 27) == 16*Q(256, 27)
    assert u3**2 < 3*c3 and u5**2 < 5*c5
    low = Q(21893, 5000)
    assert low**2 == Q(479303449, 25000000) < 5*c5 == Q(479303750, 25000000)
    assert low-u5 == Q(2894163709, 5318565000) > Q("0.54416")
    assert (u3+Q("0.2554"))**2 < 3*c3
    assert (u4+Q("0.43032"))**4 < Q(4096, 27)
    assert 2*4**2*15 == 480
    assert Q(480, 25) == Q("19.2")
    _, interval = isolate(5, Q(1, 4), 16)
    assert interval == (Q("3.8344372490288055"), Q("3.8344372490288056"))
    results = {p: isolate(p, Q(1, 4)) for p in (2, 3, 4, 5)}
    g2, g3, g4, g5 = [results[p][1] for p in (2, 3, 4, 5)]
    true4 = interval_power(Q(256, 27), Q(256, 27), 2, 13)
    old4 = interval_power(Q(4096, 27), Q(4096, 27), 4, 13)
    assert g2[0]**4 < Q(256, 27) < g2[1]**4
    assert c3 < g3[0] < g3[1] < u3 and c5 < g5[0] < g5[1] < u5
    assert sau(3, g3)[0]-u3 > Q("0.25543")
    assert sau(5, g5)[0]-u5 > Q("0.54416")
    assert g4[0]-u4 > Q("0.07365") and old4[0]-u4 > Q("0.43032")
    for bounds, label in [(g5, "3.8344372"), (g3, "2.4626419"),
                          (g4, "3.152857"), (sau(5, g5), "4.3786055"),
                          (sau(3, g3), "2.7180739"), (true4, "3.0792014"),
                          (old4, "3.5095307"),
                          (tuple(25*(1+3*x) for x in results[5][0]), "67.5803")]:
        rounded(bounds, label)
    print("PASS  rational witnesses, quartic identities, root intervals and all table gaps")
    print("PASS  arXiv comparison at k=4 for primes >= 5: 2*k^2*Bell(k) = 480")
    for p, k, goal in [(2, 5, "1.700"), (3, 5, "2.340"), (5, 5, "3.564"),
                       (5, 6, "3.396"), (17, 17, "7.190"), (2, 10, "1.585")]:
        b = Q(3, 5*k)
        a = (1-(k-4)*b)/4
        assert 0 < b < Q(1, k) < a < Q(1, 4)
        g = isolate(p, Q(1, k))[1]
        left, right = isolate(p, a)[1], sau(p, isolate(p, b)[1])
        old = sau(p, g)
        assert g[1] < left[0] and max(left[1], right[1]) < Q(goal) < old[0]
        rounded(g, {(2, 5): "1.649385", (3, 5): "2.240883", (5, 5): "3.371186",
                    (5, 6): "3.033946", (17, 17): "3.836748", (2, 10): "1.384145"}[p, k])
        print("PASS  p=%d k=%d  Gamma in [%s,%s]  upper base < %s < square-root benchmark"
              % (p, k, fixed(g[0], 13), fixed(g[1], 13), goal))
    return t, u5, u3, u4


def bounded(p, n, d):
    # Stars and bars, subtracting overflows by inclusion-exclusion.
    return sum((-1)**j*comb(n, j)*comb(n+d-j*p, n)
               for j in range(min(n, d//p)+1))


def thresholds(D, k):
    q, r = divmod(D, k)
    return (q,)*(r+1) + (q-1,)*(k-r-1)


@lru_cache(maxsize=128)
def B(p, n, k):
    return sum(bounded(p, n, d) for d in thresholds(n*(p-1), k))


def compositions(total, k):
    if k == 1:
        yield (total,)
        return
    for i in range(total+1):
        for rest in compositions(total-i, k-1):
            yield (i,) + rest


def degrees(witnesses):
    t, u5, u3, u4 = witnesses
    for p, mx in [(2, 10), (3, 6), (5, 4), (7, 3)]:
        for n in range(1, mx+1):
            h = Counter(map(sum, product(range(p), repeat=n)))
            D = (p-1)*n
            for d in range(-1, D+2):
                count = sum(h[i] for i in range(d+1))
                assert count == bounded(p, n, d)
                assert count <= t**(-d)*series(p, t)**n
    for n in range(1, 21):
        assert thresholds(4*n, 4) == (n, n-1, n-1, n-1)
        assert B(5, n, 4) <= (1+3*t)*u5**n
        assert B(3, n, 4) <= 4*u3**n
        assert B(2, 2*n, 4) <= 4*u4**n
        assert B(2, 2*n, 4) == sum(comb(2*n, i) for d in thresholds(2*n, 4)
                                   for i in range(d+1))
    assert [B(5, n, 4) for n in (1, 2, 3)] == [5, 15, 50]
    for k in range(3, 11):
        for D in range(41):
            ds = thresholds(D, k)
            q, r = divmod(D-k+1, k)
            assert ds == tuple(q+(i < r) for i in range(k))
            assert sum(ds) == D-k+1 and min(ds) >= -1 and k*max(ds) <= D
            b = Q(3, 5*k)
            a = (1-(k-4)*b)/4
            weighted = (int(a*D),)*4 + (int(b*D),)*(k-4) if k >= 4 else ds
            assert sum(weighted)+k > D
            if D <= 9:
                for x in compositions(D, k):
                    assert any(i <= d for i, d in zip(x, ds))
                    assert any(i <= d for i, d in zip(x, weighted))
    print("PASS  bounded counts, all degree residues, biased cuts and majorants")


def expansion(p, n, k):
    # Build the actual slices, coalescing by unary exponent, before evaluation.
    ds = thresholds((p-1)*n, k)
    one = [((0,)*k, 1)]
    for ex in compositions(p-1, k):
        cf = factorial(p-1)//prod(factorial(i) for i in ex)
        one.append((ex, -cf % p))
    groups = defaultdict(list)
    for term in product(one, repeat=n):
        ex = tuple(zip(*(u for u, _ in term)))
        assert all(max(v) < p for v in ex) and sum(map(sum, ex)) <= n*(p-1)
        j = next(i for i in range(k) if sum(ex[i]) <= ds[i])
        groups[j, ex[j]].append((prod(c for _, c in term) % p,
                                  tuple((i, e) for i, e in enumerate(ex) if i != j and any(e))))
    assert len(groups) <= B(p, n, k)
    space = list(product(range(p), repeat=n))
    val = {e: [prod(a**b for a, b in zip(x, e)) % p for x in space] for e in space}
    for ix in product(range(len(space)), repeat=k):
        sums = tuple(sum(space[i][c] for i in ix) % p for c in range(n))
        actual = prod(1-pow(x, p-1, p) for x in sums) % p
        res = 0
        for (j, e), terms in groups.items():
            factor = val[e][ix[j]]
            if factor:
                res += factor*sum(c*prod(val[u][ix[i]] for i, u in others)
                                  for c, others in terms)
        assert res % p == actual == int(not any(sums))


def partitions(k):
    # Canonical labels in order of first appearance.
    def extend(x):
        if len(x) == k:
            yield x
        else:
            for a in range(max(x)+2):
                yield from extend(x+(a,))
    yield from extend((0,))


@lru_cache(maxsize=8192)
def profile(x):
    return tuple(sorted(Counter(x).values(), reverse=True))


@lru_cache(maxsize=4096)
def pattern(x):
    key = {a: i for i, a in enumerate(dict.fromkeys(x))}
    return tuple(key[a] for a in x)


def accounting():
    bells = [1]
    for i in range(9):
        bells.append(sum(comb(i, j)*bells[j] for j in range(i+1)))
    for k in range(3, 9):
        pts = list(partitions(k))
        assert len(set(pts)) == len(pts) == bells[k]
        processed = [x for x in pts if max(x) != k-1 and profile(x) != (k-1, 1)]
        cost = sum(len(set(x)) for x in processed)
        sharp = sum(len(set(x)) for x in processed if profile(x).count(1) <= 2)
        assert cost == bells[k+1]-bells[k]-3*k
        if k <= 5:
            assert cost == (1, 25, 136)[k-3]
            assert sharp == (1, 25, 96)[k-3]
        assert 0 < sharp <= cost < 2*k*k*bells[k]
        if k == 4:
            assert Counter(map(profile, pts)) == {(4,): 1, (3, 1): 4, (2, 2): 3,
                                                  (2, 1, 1): 6, (1,)*4: 1}
            assert 6*3+3*2+1 == cost and 4*cost == 100
    print("PASS  Bell and partition costs for 3 <= k <= 8")


def basis(rows, p):
    """Incrementally reduce a row space with normalized leftmost pivots."""
    pivots = {}
    for row in rows:
        v = tuple(x % p for x in row)
        for i in sorted(pivots):
            if v[i]:
                v = tuple((x-v[i]*y) % p for x, y in zip(v, pivots[i]))
        i = next((j for j, x in enumerate(v) if x), None)
        if i is not None:
            inv = pow(v[i], -1, p)
            w = tuple(x*inv % p for x in v)
            for j, u in pivots.items():
                if u[i]:
                    pivots[j] = tuple((x-u[i]*y) % p for x, y in zip(u, w))
            pivots[i] = w
    return tuple(pivots[i] for i in sorted(pivots))


def orth(rows, m, p):
    R = basis(rows, p)
    piv = [next(i for i, x in enumerate(u) if x) for u in R]
    for j in range(m):
        if j not in piv:
            v = [0]*m
            v[j] = 1
            for i, row in zip(piv, R):
                v[i] = -row[j] % p
            yield tuple(v)


def spaces(m, p):
    """All reduced echelon bases, once each, including the zero space."""
    for r in range(m+1):
        for piv in combinations(range(m), r):
            free = [(j, c) for j in range(r) for c in range(piv[j]+1, m) if c not in piv]
            for z in product(range(p), repeat=len(free)):
                rows = [[int(c == i) for c in range(m)] for i in piv]
                for (j, c), v in zip(free, z):
                    rows[j][c] = v
                yield tuple(map(tuple, rows))


def fiber(U, V, labels, p):
    m, s = len(labels), 1+max(labels)
    rows = []
    for u, v in product(U, V):
        a = [0]*s
        for i, t in enumerate(labels):
            a[t] += u[i]*v[i]
        rows.append(a)
    relations = tuple(orth(rows, s, p))
    # Coefficient tuples of formal polynomials. Do not specialize X in F_p.
    polys = [tuple(row[t] for row in relations) for t in labels]
    dep = {i for i in range(m) if any(polys[i])}
    for u, v in product(U, V):
        for r in range(len(relations)):
            assert sum(u[i]*v[i]*polys[i][r] for i in dep) % p == 0
    assert len(dep) <= 2*m-len(U)-len(V)
    return dep


def partial(m, i):
    rem = [j for j in range(m) if j != i]
    for n in range(m):
        for domain in combinations(rem, n):
            for target in permutations(rem, n):
                f = dict(zip(domain, target))
                f[i] = i
                empty = iter(j for j in rem if j not in target)
                perm = tuple(f[j] if j in f else next(empty) for j in range(m))
                yield tuple(f.get(j, -1) for j in range(m)), perm


def greedy(V, seq, p):
    seen = []
    mask = 0
    for i in seq:
        v = tuple(r[i] for r in V)
        if len(basis(seen+[v], p)) > len(seen):
            mask |= 1 << i
            seen.append(v)
    assert len(seen) == len(V)
    return mask


def lemmas():
    seen, included = 0, 0
    for p in (2, 3, 5):
        S = list(spaces(3, p))
        assert len(set(S)) == len(S) == 2*(p*p+p+2)
        orders = list(permutations(range(3)))
        greedy_bits = {(U, order): greedy(U, order, p) for U in S for order in orders}
        for V in S:
            assert basis(orth(orth(V, 3, p), 3, p), p) == V
            options = []
            for i in range(3):
                for f, perm in partial(3, i):
                    assert f[i] == perm[i] == i and sorted(perm) == [0, 1, 2]
                    PV = [tuple(v[j] if j >= 0 else 0 for j in f) for v in V]
                    options.append((i, perm, PV))
            assert len(options) == 21
            for F in S:
                for labels in partitions(3):
                    fiber(V, F, labels, p)
                    seen += 1
                found = set()
                for i, perm, PV in options:
                    if len(basis(list(F)+PV, p)) != len(F):
                        continue
                    found.add(i)
                    included += 1
                    for pi in orders:
                        moved = tuple(perm[j] for j in pi)
                        assert (greedy_bits[V, moved] & (1 << i)) <= (greedy_bits[F, pi] & (1 << i))
                if len(found) == 3:
                    assert len(V) <= len(F)
    assert fiber(((1, 1, 1),), ((1, 1, 1),), (0, 1, 2), 2) == {0, 1, 2}
    assert all(sum(x) < 3 for x in product(range(2), repeat=3) if sum(x) % 2 == 0)
    U = tuple(orth([(1, 1, 0, 0, 0, 0), (0, 0, 1, 2, 0, 0)], 6, 5))
    V = tuple(orth([(1, 4, 0, 0, 0, 0), (0, 0, 1, 0, 1, 0)], 6, 5))
    assert fiber(U, V, (0, 0, 1, 1, 2, 2), 5) == {0, 1}
    print("PASS  %d fiber cases and %d admissible partial maps with all orders" % (seen, included))

    # Symbolic determinant by Leibniz expansion over Z, stronger than small-field evaluation.
    labels = ((3, -1, -1, 0), (1, 0, -1, -1), (-1, 2, 1, -1), (-1, -1, 3, 2))
    terms = Counter()
    for perm in permutations(range(4)):
        word = tuple(sorted(labels[i][j] for i, j in enumerate(perm)))
        if min(word) >= 0:
            terms[word] += (-1)**sum(a > b for a, b in combinations(perm, 2))
    assert dict(terms) == {(0, 1, 2, 3): 0}
    for p in (2, 3, 5):
        for V in [((1, 1, 0, 1), (0, 1, 1, 0)), ((1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1))]:
            F = basis((tuple(sum(v[j] for j, t in enumerate(row) if t == a) for row in labels)
                       for a, v in product(range(4), V)), p)
            counts = [[sum((greedy(U, pi, p) >> i) & 1 for pi in permutations(range(4)))
                       for i in range(4)] for U in (V, F)]
            assert all(x <= y for x, y in zip(*counts))
            assert all(sum(c) == 24*len(U) for c, U in zip(counts, (V, F)))
    print("PASS  singular matrix example as a formal identity over the integers")


def binary_search_rank():
    """Test every contraction obstruction for sr < 3 over F_2, order 4."""
    S = list(spaces(3, 2))
    triples = list(product(range(3), repeat=3))
    def constraints(V):
        # A tensor with the first two indices equal has just 27 possible entries.
        for u, v, w, z in product(*V):
            yield sum(1 << b for b, (i, j, k) in enumerate(triples)
                      if u[i] and v[i] and w[j] and z[k])
    checks = []
    for V in product(S, repeat=4):
        if sum(map(len, V)) > 9:
            checks.append(tuple(constraints(V)))
    assert len(checks) == 351
    num = 0
    for maps in product(*[list(partial(3, i)) for i in range(3)]):
        T = sum(1 << b for b, (i, j, k) in enumerate(triples) if maps[i][0][j] == k)
        assert all(any((T & row).bit_count() % 2 for row in rows) for rows in checks)
        num += 1
    assert num == 343
    print("PASS  343 binary tensors x 351 candidate annihilator tuples, no sr < 3")


def sparse_test():
    count = 0
    for p, m in [(2, 4), (3, 3), (5, 2)]:
        choices = []
        for i in range(m):
            choices.append([v for v in product(range(p), repeat=m) if v[i] == 1])
        for rows in product(*choices):
            r = len(basis(rows, p))
            sizes = [sum(x != 0 for x in row) for row in rows]
            assert m*m <= r*sum(sizes)
            assert sum(Q(1, d) for d in sizes) <= r
            count += 1
    print("PASS  %d sparse witness matrices with unit diagonal" % count)


def block_products():
    cases = 0
    for p in (2, 3, 5):
        m = 3 if p == 2 else 2
        S = list(spaces(m, p))
        units = [tuple(int(i == j) for j in range(m)) for i in range(m)]
        for size in (2, 3, 4):
            for block in combinations_with_replacement(S, size):
                W = ((1,)*m,)
                for U in block:
                    W = basis((tuple(a*b for a, b in zip(u, w))
                               for u, w in product(U, W)), p)
                lost = sum(basis(W+(e,), p) != W for e in units)
                assert lost <= sum(m-len(U) for U in block)
                cases += 1
    print("PASS  %d coordinatewise product spans for the sharp subclass" % cases)


def group(p, n):
    V = list(product(range(p), repeat=n))
    lookup = {v: i for i, v in enumerate(V)}
    plus = [[lookup[tuple((a+b) % p for a, b in zip(x, y))] for y in V] for x in V]
    return plus, [row.index(0) for row in plus]


def zeroes(A, plus, minus):
    last = {a: i for i, a in enumerate(A[-1])}
    for ix in product(range(len(A[0])), repeat=len(A)-1):
        s = 0
        for X, i in zip(A, ix):
            s = plus[s][X[i]]
        if minus[s] in last:
            yield ix+(last[minus[s]],)


def paired(A, plus, minus):
    m, k = len(A[0]), len(A)
    assert all(len(set(X)) == m for X in A)
    Z = set(zeroes(A, plus, minus))
    assert all(z[0] == z[1] for z in Z)
    assert all((i,)*k in Z for i in range(m))
    for j in range(2, k):
        edges = {(z[0], z[j]) for z in Z}
        assert len(edges) == len({plus[A[0][i]][A[j][a]] for i, a in edges})
    for i in range(m):
        pairs = [(z[2], z[3]) for z in Z if z[0] == i and all(a == i for a in z[4:])]
        assert (i, i) in pairs
        assert len(pairs) == len({a for a, _ in pairs}) == len({b for _, b in pairs})
    return Z


def peel(A, Z, p, n, plus, minus):
    m, k = len(A[0]), len(A)
    alive, spent = set(range(m)), 0
    assert all((i,)*k in Z for i in alive)
    assert all(profile(z) != (k-1, 1) and len(set(z)) < k for z in Z)
    if k == 3:
        assert len(Z) == m
        return
    by = defaultdict(list)
    for z in sorted(Z):
        by[pattern(z)].append(z)
    for tau in sorted(by, key=lambda x: -max(x)):
        selected, used = [], set()
        for z in by[tau]:
            if set(z) <= alive-used:
                selected.append(z)
                used.update(z)
        if not selected:
            continue
        r = 1+max(tau)
        assert len(used) == r*len(selected)
        a, b = next((i, j) for i, j in combinations(range(k), 2) if tau[i] == tau[j])
        order = [a, b]+[i for i in range(k) if i not in (a, b)]
        sub = [tuple(A[i][z[i]] for z in selected) for i in order]
        for ix in paired(sub, plus, minus):
            assert all(len({ix[u] for u, j in enumerate(order) if tau[j] == c}) == 1
                       for c in set(tau))
        assert len(selected) <= B(p, n, 4)
        spent += len(used)
        alive -= used
        assert not any(set(z) <= alive for z in by[tau])
    assert spent == m and not alive


def families():
    # Translate one row to all zero and sort the first column. Infer the last
    # column from diagonal sums. This covers all families up to these symmetries.
    for p, n, k in [(2, 2, 3), (3, 1, 3), (5, 1, 3), (2, 2, 4), (3, 1, 4),
                    (5, 1, 4), (2, 2, 5), (3, 1, 5), (5, 1, 5)]:
        plus, neg = group(p, n)
        nz = range(1, p**n)
        total = ok = best = 0
        for m in range(1, p**n+1):
            for first in combinations(nz, m-1):
                for rest in product(permutations(nz, m-1), repeat=k-2):
                    A = [(0,)+col for col in (first,)+rest]
                    last = []
                    for row in zip(*A):
                        z = 0
                        for x in row:
                            z = plus[z][x]
                        last.append(neg[z])
                    if len(set(last)) < m:
                        continue
                    A.append(tuple(last))
                    total += 1
                    Z = list(zeroes(A, plus, neg))
                    if any(len(set(z)) == k for z in Z):
                        continue
                    peel(A, Z, p, n, plus, neg)
                    best, ok = m, ok+1
        if k == 4:
            expected = {(2, 2): (86, 76, 4), (3, 1): (10, 10, 3),
                        (5, 1): (1156, 583, 5)}
            assert (total, ok, best) == expected[p, n]
        print("PASS  F_%d^%d k=%d normalized %d rainbow-free of %d, R=%d"
              % (p, n, k, ok, total, best))
    plus, neg = group(5, 2)
    a, b = tuple(range(5)), tuple(range(0, 25, 5))
    A = (a, tuple(neg[i] for i in a), b, tuple(neg[i] for i in b))
    Z = paired(A, plus, neg)
    assert Z == {(i, i, j, j) for i, j in product(range(5), repeat=2)}
    peel(A, Z, 5, 2, plus, neg)
    # A nonconstant first-pair sum with both off-diagonal entries in each tail matrix.
    plus, neg = group(3, 2)
    A = [tuple(3*i for i in range(3)), tuple(3*(-i % 3)+i for i in range(3)),
         (0, 1, 2), (0, 1, 2)]
    Z = paired(A, plus, neg)
    assert Z == {(i, i, j, (-i-j) % 3) for i, j in product(range(3), repeat=2)}
    for u, v in product(permutations(range(3)), repeat=2):
        assert any(u.index(j) > u.index(i) and v.index(b) > v.index(i)
                   for i, _, j, b in Z)
    peel(A, Z, 3, 2, plus, neg)
    print("PASS  nonvacuous four-color families with both off-diagonal profiles")


def isolation():
    # All choices of neighborhood and mode subspace in dimension three.
    cases = 0
    for p in (2, 3, 5):
        for F in spaces(3, p):
            V = tuple(orth(F, 3, p))
            assert basis(orth(V, 3, p), p) == F
            for mask, i in product(range(1, 8), range(3)):
                N = [j for j in range(3) if (mask >> j) & 1]
                if i not in N:
                    continue
                W = basis((tuple(v[j] for j in N) for v in V), p)
                e = tuple(int(i == j) for j in N)
                possible = basis(W+(e,), p) == W
                bad = False
                for c in orth(W, len(N), p):
                    if c[N.index(i)]:
                        ext = tuple(c[N.index(j)] if j in N else 0 for j in range(3))
                        assert basis(F+(ext,), p) == F
                        bad = True
                assert possible != bad
                cases += 1
    print("PASS  %d isolation versus dual-witness tests" % cases)


def counterexamples():
    # F_2^3, T(a,b,c)=(b,c,a+b). Both T and I+T are bijective.
    plus, neg = group(2, 6)
    I = tuple(range(8))
    X = tuple(i << 3 for i in I)
    T = tuple(4*b+2*c+(a ^ b) for a, b, c in product(range(2), repeat=3))
    U = tuple(i ^ t for i, t in zip(I, T))
    A = (X, X, I, T, U)
    Z = paired(A, plus, neg)
    assert len(Z) == 8**3 and B(2, 3, 3) == 6 < len(I)
    for i, j, a, b, c in product(I, repeat=5):
        assert ((i, j, a, b, c) in Z) == (i == j and a ^ T[b] ^ U[c] == 0)
    # k=10 avoids an exponential loop: enumerate all attainable tail sums.
    sums = {0}
    for _ in range(8):
        sums = {a ^ b for a in sums for b in I}
    assert sums == set(I)
    assert all(((a ^ b) in sums) == (a == b) for a in X for b in X)
    assert all((i ^ i) == 0 for i in I) and B(2, 6, 10) == 7 < 8
    assert 10**10 < 32*9**9
    assert (1+Q(1, 9))**10*9 == Q(10**10, 9**9)
    assert 2*series(17, Q(1, 2)) < 4 and 4**2 < 17
    plus, neg = group(17, 1)
    labels = range(17)
    assert all((plus[i][neg[j]] == 0) == (i == j) for i, j in product(labels, repeat=2))
    final = [(-14*i) % 17 for i in labels]
    assert len(set(final)) == 17 and all((14*i+final[i]) % 17 == 0 for i in labels)
    print("PASS  k=5 sr <= 6 < 8, k=10 B=7 < 8, Gamma < sqrt(p) for (2,10),(17,17)")


def main():
    if len(sys.argv) != 1:
        if len(sys.argv) not in (3, 4):
            raise SystemExit("usage: verify_rainbow_zerosum.py [p k [digits]]")
        p, k = map(int, sys.argv[1:3])
        digits = int(sys.argv[3]) if len(sys.argv) == 4 else 13
        if p < 2 or k < 3 or digits < 1:
            raise SystemExit("need alphabet size >= 2, k >= 3, digits >= 1")
        _, (low, high) = isolate(p, Q(1, k), digits)
        print(fixed(low, digits), "<= Gamma(%d,%d) <" % (p, k), fixed(high, digits))
        return
    degrees(numerical())
    for p, n, k in [(2, 2, 3), (2, 3, 3), (2, 2, 4), (2, 2, 5), (3, 2, 4), (5, 1, 4)]:
        expansion(p, n, k)
    print("PASS  grouped polynomial slices on six complete input grids")
    accounting()
    lemmas()
    binary_search_rank()
    sparse_test()
    block_products()
    isolation()
    families()
    counterexamples()
    print("All checks passed with 0 failures")


if __name__ == "__main__":
    main()
