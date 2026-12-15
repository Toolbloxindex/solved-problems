#!/usr/bin/env python3
"""Standalone finite checks for the DNF and parity results. Python 3.10+ on Linux."""
import resource

_limit = min([96 * 1024**2] + [
    x for x in resource.getrlimit(resource.RLIMIT_AS) if x != resource.RLIM_INFINITY
])
resource.setrlimit(resource.RLIMIT_AS, (_limit, _limit))

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def ln_bounds(x):
    """Integrate the geometric series on [0,(x-1)/(x+1)]."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    n = 20
    lo = 2 * sum(z**i / i for i in range(1, 2*n, 2))
    return lo, lo + 2*z**(2*n+1)/((2*n+1)*(1-z*z))

LN_LO, LN_HI = ln_bounds(F(2))
assert F(2, 3) < LN_LO < LN_HI < F(7, 10)
assert F(3, 2) + 12 + F(16, 3) < 19
assert 6 + 28 + F(32, 3) < 45
assert 576 * 16 < 2**14

@lru_cache(maxsize=2048)
def log_bounds(x):
    x = F(x)
    assert x > 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / F(2)**e
    if y < 1:
        y *= 2
        e -= 1
    if y == 1:
        return F(e), F(e)
    a, b = ln_bounds(y)
    return e + a/LN_HI, e + b/LN_LO

def upper_eta(x):
    return x * log_bounds(1 / x)[1] if x else F(0)

@lru_cache(maxsize=4096)
def root_up(x, k):
    """A rational upper bound on the positive kth root with error < 2^-80."""
    assert x >= 0 and k >= 1
    if not x:
        return F(0)
    scale = 1 << 80
    num = x.numerator * scale**k
    den = x.denominator
    l, h = 0, 1 << ((num.bit_length()+k-1)//k)
    while h-l > 1:
        m = (l+h)//2
        if m**k * den >= num:
            h = m
        else:
            l = m
    assert (h-1)**k*den < num <= h**k*den
    return F(h, scale)

def low_bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def walsh(f):
    a = list(f)
    for b in low_bits(len(f)-1):
        for j in range(len(f)):
            if not j & b:
                a[j], a[j+b] = a[j]+a[j+b], a[j]-a[j+b]
    return a

def directional(f):
    return [sum(x != f[i^v] for i, x in enumerate(f)) for v in range(len(f))]

def stats(f):
    a = walsh(f)
    n = len(f)
    assert sum(x*x for x in a) == n*n
    ds = directional(f)
    for b in low_bits(n-1):
        assert ds[b]*n == sum(x*x for s, x in enumerate(a) if s&b)
    return a, ds, F(sum(ds[b] for b in low_bits(n-1)), n)

def exact_maxima():
    # H/I = log2(A/B)/D. Compare by integer powers, with no logarithm rounding.
    known = [(0, 0), (20000000000, 20000000000),
             (29558895822, 29558895823), (34024755511, 34024755512)]
    for n in range(1, 5):
        N = 1 << n
        def data(f):
            a = walsh(f)
            w = sum(j.bit_count()*x*x for j, x in enumerate(a))
            den = prod((x*x)**(x*x) for x in a if x)
            return w, den
        target, denominator = data([1]*(N-1)+[-1])
        num = (N*N)**(N*N)
        assert target == n*(1 << (n+1))
        # Group truth tables by (influence numerator, entropy denominator).
        groups = Counter(data(f) for f in product((-1, 1), repeat=N))
        assert sum(groups.values()) == 1 << N
        for w, den in groups:
            if w:
                assert num**target * denominator**w <= num**w * den**target
        lo, hi = log_bounds(F(num, denominator))
        left, right = known[n-1]
        assert left*target <= lo*10**10 <= hi*10**10 <= right*target
        print(f"all {1 << N} sign tables on {n} bits  max H/I in [{left}, {right}] / 10^10")

@lru_cache(maxsize=6)
def independent(n):
    if n == 0:
        return {(1,), (-1,)}
    return {tuple(a for y in g for x in f for a in (x,y))
            for i in range(n) for f in independent(i) for g in independent(n-1-i)}

def span(rows):
    u = {0}
    for v in rows:
        u |= {x^v for x in u}
    return u

def change(f, rows, n):
    return tuple(f[sum(((x&r).bit_count() & 1) << j for j,r in enumerate(rows))]
                 for x in range(1 << n))

def check_transfer():
    count = changes = 0
    for m in range(1, 6):
        assert len(independent(m)) == (4, 12, 52, 268, 1492)[m-1]
        for f in independent(m):
            count += 1
            a, ds, inf = stats(f)
            for v in range(1, 1 << m):
                assert ds[v] >= max(ds[b] for b in low_bits(v))
            if m > 3:
                continue
            n = 3
            for rows in permutations(range(1, 1 << n), m):
                if len(span(rows)) != (1 << m):
                    continue
                changes += 1
                aa, _, ii = stats(change(f, rows, n))
                assert ii >= inf
                assert sorted(abs(x) << (n-m) for x in a if x) == sorted(abs(x) for x in aa if x)
    f = tuple(1 if x in (5,6) else -1 for x in range(8))
    g = change(f, (3,2,4), 3)
    for word, goal in [(f, F(3,2)), (g, F(1))]:
        a, ds, inf = stats(word)
        assert inf == goal and sorted(map(abs, a)) == [0]*4+[4]*4
    assert directional(f)[3] == 0
    print(f"directional dominance on {count} canonical tables and {changes} full-rank maps with tables")
    print("read-two obstruction  H = 2, I = 3/2 then 1")

def list_checks():
    # Test the exact potential equation at dyadic p. Certified logs bound
    # the inequalities. The functional equation uses formal log coefficients.
    for j in range(1025):
        p = F(j,1024)
        q = p/2
        def potential(t):
            if t == 0:
                return F(0), F(0)
            a,b = log_bounds(2*t)
            return 4*t/LN_HI-8*t*t*b, 4*t/LN_LO-8*t*t*a
        # Coefficients of E, log_2(p) and 1 in U(p/2) - U(p)/2.
        assert (4*q-2*p, -8*q*q+4*p*p, 4*p*p) == (0, 2*p*p, 4*p*p)
        if p > F(1,2):
            assert potential(1-p)[0] > potential(p)[1]
        if q:
            assert potential(q)[0] > upper_eta((1-2*q)**2)
    # All sign patterns on paths through depth 9. x_0 is tested first.
    checked = 0
    level = [((s,), F(0), F(0)) for s in (-1,1)]
    for depth in range(1,10):
        new = []
        for g, ig, hg in level:
            for b in (-1,1):
                f = tuple(z for v in g for z in (b,v))
                p = F(sum(v != b for v in g), len(g))
                inf = p + ig/2
                h = hg/2 + 4*p*(1-p) + upper_eta(p*p)
                a = walsh(f)
                assert inf == F(sum(x*x*j.bit_count() for j,x in enumerate(a)), len(f)**2)
                assert h == sum(upper_eta(F(x*x, len(f)**2)) for x in a[1:])
                if inf:
                    assert h + upper_eta(F(a[0]**2, len(f)**2)) < 4*inf
                new.append((f,inf,h))
                checked += 1
        level = new
    print(f"list recursion and strict ratio on {checked} lists, 1025 potential checks")

def witness(ts, s, x):
    """The full-path encoder. Literal constraints have the form x & mask == value."""
    free = s
    altered = x
    union = hint = marks = pos = length = 0
    for m, v in ts:
        if (x^v)&m&~free:
            continue
        batch = m&free
        if not batch:
            break
        altered = (altered & ~batch) | (v & batch)
        for b in low_bits(m & ~union):
            if b & s:
                marks |= 1 << pos
                hint |= int(bool(b&x)) << length
                length += 1
            pos += 1
        union |= m
        free ^= batch
        if not free:
            return altered, hint, marks, pos
        if x & m == v:
            break
    return None

def decode(ts, encoded):
    y, hint, marks = encoded
    left = marks.bit_count()
    union = pos = s = 0
    while left:
        m = next(m for m,v in ts if y&m == v)
        was = left
        for b in low_bits(m & ~union):
            if marks & (1 << pos):
                s |= b
                y = (y & ~b) | ((hint & 1)*b)
                hint >>= 1
                left -= 1
            pos += 1
        union |= m
        assert left < was
    return s, y

def one_list(n, ts):
    N = 1 << n
    reads = {b:sum(bool(m&b) for m,v in ts) for b in low_bits(N-1)}
    # Partition by the first satisfied test. Optimize its output labels
    # independently at each frequency to check (4) for all labelings.
    hit = [next((j for j,(m,v) in enumerate(ts) if x&m == v),len(ts))
           for x in range(N)]
    seen = set()
    level = [F(0)]*(n+1)
    width = max(m.bit_count() for m,_ in ts)
    width_moment = F(0)
    counts = [[0]*(n+1) for _ in range(n+1)]
    for s in range(1,N):
        d = s.bit_count()
        by_label = [0]*(len(ts)+1)
        full = cost = 0
        for x in range(N):
            by_label[hit[x]] += (-1)**((x&s).bit_count())
            code = witness(ts, s, x)
            if code is None:
                continue
            key, u = code[:3], code[3]
            assert d <= u <= min(n,d*width)
            assert key not in seen and decode(ts,key) == (s,x)
            seen.add(key)
            counts[d][u-d] += 1
            full += 1
            cost += 1 << (u-d)
        max_num = sum(map(abs,by_label))
        K = prod(reads[b] for b in low_bits(s))
        assert max_num <= full
        assert cost <= N*K
        # a = 1/2 and z_i = 1/(16 sqrt(k_i)). K = 0 implies full = 0.
        if full:
            level[d] += root_up(F(full**3,N**3*K),2)/16**d
        width_moment += F(max_num,N*(12*width)**d)
    assert width_moment <= 1
    for d in range(1,n+1):
        assert level[d] <= F(1, 2**d)
        for num, den in ((1,2),(1,4),(1,16),(2,3)):
            # (6) after multiplication by N * den^n.
            assert sum(counts[d][r]*num**d*(den-num)**r*den**(n-d-r)
                       for r in range(n-d+1)) <= N*(1 << d)*den**n
    return len(seen)

def all_lists():
    n = 3
    ts = [(m,v) for m in range(1,8) for v in range(8) if v&~m == 0]
    layouts = decoded = 0
    for d in range(1,4):
        for seq in permutations(ts,d):
            decoded += one_list(n,seq)
            layouts += 1
    assert layouts == 16276
    rng = Random(231209)
    for n in (4,5,6,7):
        for _ in range(20):
            seq = tuple((m, rng.randrange(1 << n) & m)
                        for m in rng.choices(range(1,1 << n), k=8))
            decoded += one_list(n,seq)
            layouts += 1
    print(f"conjunction lists  {layouts} layouts, {decoded} full encodings decoded")

def rank_depth(tree):
    if isinstance(tree, int):
        return 0, 0, 1
    r, d, s = rank_depth(tree[1])
    rr, dd, ss = rank_depth(tree[2])
    return max(r,rr)+(r==rr), 1+max(d,dd), s+ss

def check_pdt(n, tree):
    N = 1 << n
    rows = Counter()
    hits = [[0]*(n+1) for _ in range(N)]
    leaves = Counter()
    def visit(t,u,level):
        if isinstance(t,int):
            leaves[level] += 1
            return
        mask, lo, hi = t
        assert mask not in u and 0 < mask < N
        rows[mask] += 1
        new = {v^mask for v in u}
        for v in new:
            hits[v][level+1] += N >> level
        child = u | new
        assert len(child) == 1 << (level+1)
        for den in (2, 5):
            assert sum(den**(n-v.bit_count()) for v in child) <= (
                den**(n-level-1)*(den+1)**(level+1))
        visit(lo,child,level+1)
        visit(hi,child,level+1)
    visit(tree,{0},0)
    def value(x):
        t = tree
        while not isinstance(t,int):
            t = t[1+((x&t[0]).bit_count()&1)]
        return t
    f = tuple(map(value,range(N)))
    a = walsh(f)
    h = len(rows) - (len(span(rows)).bit_length()-1)
    k = max(rows.values(), default=1)
    assert h >= 0
    r,d,s = rank_depth(tree)
    assert sum(leaves.values()) == s
    assert sum(c*(N>>j) for j,c in leaves.items()) == N
    for v in range(1,N):
        assert abs(a[v]) <= sum(hits[v]) <= N
        for j in range(1,n+1):
            assert sum(hits[v][j:]) <= (1 << h)*k*j*(N >> (j-1))
    if r:
        # Use ceil(log2 s) to keep the size test rational.
        for b in (2*d, 4*r, 2*(s-1).bit_length()):
            assert sum(c*(N>>j)*(b+1)**j*b**(d-j) for j,c in leaves.items()) <= 2*N*b**d
            assert sum(abs(a[v])*b**(n-v.bit_count()) for v in range(1,N)) <= N*b**n
        # Check the moment directly for a rational exponent 1/L',
        # L' = 4 + h + ceil(log2(k)), and z = 1/(16 L').
        L = 4+h+(k-1).bit_length()
        assert sum(F(abs(a[v]),N)*root_up(F(abs(a[v]),N),L)/(16*L)**v.bit_count()
                   for v in range(1,N)) <= 1

def tree_checks():
    # Exhaust all ordered masks in full depth-two trees on three bits,
    # and all 16 output patterns for each layout.
    n_cases = 0
    for a,b,c in product(range(1,8), repeat=3):
        if a in (b,c):
            continue
        for u,v,w,x in product((-1,1), repeat=4):
            check_pdt(3, (a,(b,u,v),(c,w,x)))
            n_cases += 1
    rng = Random(617)
    for n in (3,4,5,6,7):
        def make(u):
            if len(u) == (1 << n) or (len(u)>1 and rng.randrange(4)==0):
                return rng.choice((-1,1))
            a = rng.choice([j for j in range(1,1 << n) if j not in u])
            child = u | {a^v for v in u}
            return a, make(child), make(child)
        for _ in range(60):
            check_pdt(n, make({0}))
            n_cases += 1
    print(f"parity trees  {n_cases} exact span, entry, rank and moment checks")

def tensor_products(t):
    out = [F(1)]
    for v in t:
        out += [x*v for x in out]
    return out

def coefficients(f, ps):
    # A zero bit represents sign +1, including for the product inputs.
    a = list(map(F, f))
    for j,p in enumerate(ps):
        b = 1 << j
        for i in range(len(f)):
            if not i&b:
                v,w = a[i],a[i+b]
                a[i],a[i+b] = p*v+(1-p)*w, (v-w)/2
    return a

def masses(f, ps):
    c = coefficients(f,ps)
    t = tensor_products([4*p*(1-p) for p in ps])
    P = [s*v*v for s,v in zip(t,c)]
    assert sum(P)==1
    return c,P

Z = F(1,64)
@lru_cache(maxsize=1024)
def hc_check(g):
    N = len(g)
    a = [F(v,N) for v in walsh(g)]
    b = sum(x*x for x in a[1:])
    mean = a[0]
    m = round(mean)
    assert sum((x-m)**2 for x in g) <= 2*N*b
    assert sum(x*x/3**j.bit_count() for j,x in enumerate(a) if j)**2 <= (2*b)**3
    assert sum(Z**j.bit_count()*root_up(abs(x)**3,2) for j,x in enumerate(a) if j) <= 1
    assert sum(root_up((Z/9)**(2*j.bit_count())*abs(x)**11,6)
               for j,x in enumerate(a) if j) <= 2*b
    return tuple(a), b

def submask_list(m):
    return [t for t in range(m+1) if t & ~m == 0]

def check_derivative(g, ps, c, P, i, ti):
    N = len(g)
    t = tensor_products([4*p*(1-p) for p in ps])
    live = [2*min(p,1-p) for p in ps]
    u = tensor_products(live)
    C = coefficients(g, ps)
    B = sum(s*h*h for s,h in zip(t[1:],C[1:]))
    def add_i(s):
        return (s & (i-1)) | ((s & ~(i-1)) << 1) | i
    for s in range(N):
        assert C[s] == c[add_i(s)] and P[add_i(s)] == t[s]*C[s]**2*ti
    # Independent random restriction with a fair coin on each live bit.
    mix = [F(0)]*N
    weights = [F(0)]*N
    EB = F(0)
    fixed = sum(1 << j for j,p in enumerate(ps) if p < F(1,2))
    for mask in range(N):
        prob = prod(q if mask>>j&1 else 1-q for j,q in enumerate(live))
        if not prob:
            continue
        indices = submask_list(mask)
        h = tuple(g[(fixed&~mask)|s] for s in indices)
        aa,b = hc_check(h)
        EB += prob*b
        for s,v in zip(indices,aa):
            mix[s] += prob*v
            weights[s] += prob
    assert weights == u
    assert mix == [q*v for q,v in zip(u,C)]
    assert EB <= B
    assert sum(s*root_up((Z/72)**(2*j.bit_count())*abs(v)**11,6)
               for j,(s,v) in enumerate(zip(t,C)) if j) <= 2*EB
    return B

def check_law(f, ps):
    N = len(f)
    c,P = masses(f,ps)
    delta = sum((s.bit_count()-1)*p for s,p in enumerate(P) if s)
    jtotal = 0
    for j,p in enumerate(ps):
        bit = 1 << j
        g = tuple((f[x]-f[x|bit])//2 for x in range(N) if not x&bit)
        other = ps[:j]+ps[j+1:]
        b = check_derivative(g,other,c,P,bit,4*p*(1-p))
        A = 4*p*(1-p)*b
        assert A == sum(P[s] for s in range(1,N) if s&bit and s!=bit)
        if c[bit]:
            assert P[bit]*log_bounds(1/abs(c[bit]))[1] <= A/LN_HI
        jtotal += A
    assert jtotal <= 2*delta
    cost = sum(2*P[s]*log_bounds(1/abs(c[s]))[1] for s in range(1,N) if c[s])
    assert cost <= (4/LN_HI+4*log_bounds(576/Z)[0])*delta

def composition():
    # F = AND on two subfunctions. Compare every nonconstant block frequency.
    ps = (F(1,8), F(5,16), F(7,8), F(3,4), F(1,64))
    g = (1,-1,-1,1)
    h = (1,1,-1,1,-1,-1,1,-1)
    outer = (1,-1,-1,-1)
    f = tuple(outer[(g[x&3]<0)+2*(h[x>>2]<0)] for x in range(32))
    A, PA = masses(g, ps[:2])
    B, PB = masses(h, ps[2:])
    v1, v2 = 1-PA[0], 1-PB[0]
    D, PD = masses(outer,((1+A[0])/2, (1+B[0])/2))
    C, PC = masses(f, ps)
    for s in range(1,32):
        i,j = s&3, s>>2
        t = int(i!=0)+2*int(j!=0)
        assert C[s] == D[t]*(A[i] if i else 1)*(B[j] if j else 1)
        assert PC[s] == PD[t]*(PA[i]/v1 if i else 1)*(PB[j]/v2 if j else 1)
    def excess(P):
        return sum((s.bit_count()-1)*v for s,v in enumerate(P) if s)
    assert excess(PC) == (excess(PD)+(PD[1]+PD[3])*excess(PA)/v1
                          +(PD[2]+PD[3])*excess(PB)/v2)

def product_checks():
    laws = [(F(1,32),F(7,8),F(5,8)), (F(1,2),F(1,8),F(1,256)),
            (F(1,100),F(99,100),F(1,1000))]
    for ps in laws:
        for f in product((-1,1), repeat=8):
            check_law(f,ps)
    for shift in range(4):
        ts = [(7,1),(14,4),(25,9),(28,8),(3,2)]
        f = tuple(1 if any(((x^shift)&m)==v for m,v in ts) else -1 for x in range(32))
        check_law(f, (F(1,2), F(1,2**30), F(7,8), F(2,3), F(511,512)))
    composition()
    print("product measures  772 tables with bias vectors, derivative inequalities and composition")

def average_depth_checks():
    # One prefix bit and a complete depth-two ending. Fix the prefix output
    # to +1 by a global sign change. The prefix mask is the first coordinate.
    cases = 0
    for a in range(2,16):
        forbidden = span((1,a))
        allowed = sorted(set(range(1,16)) - forbidden)
        for b,c in product(allowed,repeat=2):
            for u,v in product((1,-1),repeat=2):
                def value(x):
                    if x & 1:
                        return 1
                    if (x&a).bit_count() & 1:
                        return v*(-1)**(x&c).bit_count()
                    return u*(-1)**(x&b).bit_count()
                f = tuple(map(value,range(16)))
                if b^c in forbidden:
                    assert any(all(f[x] == u*(-1)**(x&mask).bit_count()
                                   for x in range(0,16,2)) for mask in (b,b^a))
                else:
                    assert len(span((1,a,b,c))) == 16
                vals, _, I = stats(f)
                assert sum(upper_eta(F(j*j,256)) for j in vals) < 4*I
                cases += 1
    assert cases == 8064
    # Test the rare-branch construction by a direct transform on 2-bit blocks.
    for word in product((-1,1), repeat=4):
        if len(set(word)) == 1:
            continue
        h = walsh(word)
        I = F(sum(j.bit_count()*x*x for j,x in enumerate(h)),16)
        for m in (1,2):
            t = m*m
            G = tuple((-1)**(x&1)*prod(word[(x>>(1+2*j))&3] for j in range(t))
                      for x in range(1 << (1+2*t)))
            A = walsh(G)
            assert A[0] == 0
            assert sorted(map(abs,A)) == sorted(
                [0]*(4**t)+[2*abs(prod(u)) for u in product(h,repeat=t)])
            Fvals = G+(1,)*(((1<<m)-1)*len(G))
            B = walsh(Fvals)
            assert all(B[z*len(G)+j] == A[j]
                       for z in range(1 << m) for j in range(1,len(G)))
            inf = F(sum(j.bit_count()*x*x for j,x in enumerate(B)),len(B)**2)
            assert inf == (1+t*I+m)/(1 << m)
    print(f"expected depth  {cases} terminal forks and 28 rare-branch transforms")

def main():
    exact_maxima()
    check_transfer()
    list_checks()
    all_lists()
    tree_checks()
    product_checks()
    average_depth_checks()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert rss*1024 < 300000000
    print(f"PASS  0 failures, peak RSS {rss} KiB, address space cap {_limit//1024} KiB")

if __name__ == "__main__":
    main()
