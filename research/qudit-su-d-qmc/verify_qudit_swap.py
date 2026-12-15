#!/usr/bin/env python3
"""Exact finite checks for weighted SWAP spectra. Standard library only."""
import sys
import resource

# Linux. Bound the virtual address space, including interpreter and libraries.
old_limit, hard = resource.getrlimit(resource.RLIMIT_AS)
limit = 250_000_000
if old_limit != resource.RLIM_INFINITY:
    limit = min(limit, old_limit)
resource.setrlimit(resource.RLIMIT_AS, (limit, hard))
if not __debug__:
    sys.exit("Run without -O. This verifier uses assertions.")
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product, chain
from math import comb, factorial, gcd
from collections import Counter
from time import monotonic

DIMS = (2, 3, 4)
def pairs(n):
    return tuple(combinations(range(n), 2))

def partitions(n, cap=100):
    if n == 0:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for p in partitions(n-i, i):
            yield (i,)+p

@cache
def tabs(p):
    # The row of each letter, zero based, in label order.
    if not p:
        return ((),)
    ans = []
    for i, a in enumerate(p):
        if i+1 == len(p) or a > p[i+1]:
            q = p[:i]+((a-1,) if a > 1 else ())+p[i+1:]
            ans.extend(t+(i,) for t in tabs(q))
    return tuple(sorted(ans))

def contents(t):
    return tuple(t[:i].count(r)-r for i, r in enumerate(t))

def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def plus(a, b, k=1):
    return [[x+k*y for x,y in zip(u,v)] for u,v in zip(a,b)]

def mul(a,b):
    # Sparse outer products. a and b are integer matrices.
    c = [[0]*len(b[0]) for _ in a]
    byrow = [[(j,x) for j,x in enumerate(r) if x] for r in b]
    for u,r in zip(a,c):
        for i,k in enumerate(u):
            if k:
                for j,x in byrow[i]:
                    r[j] += k*x
    return c

def trace(a):
    return sum(row[i] for i,row in enumerate(a))

def zero(n):
    return [[0]*n for _ in range(n)]

def specht(p):
    """Young rational matrices, then change to a checked integral basis."""
    ts = tabs(p)
    pos = {t:i for i,t in enumerate(ts)}
    n, size = sum(p), len(ts)
    ct = [contents(t) for t in ts]
    assert len(set(ct)) == size
    steps = []
    for i in range(n-1):
        step = []
        for j,t in enumerate(ts):
            a = Q(1, ct[j][i+1]-ct[j][i])
            u = t[:i]+(t[i+1],t[i])+t[i+2:]
            k = pos.get(u,-1)
            if k == j:
                k = -1
            assert (k == -1) == (abs(a) == 1)
            step.append((a,k))
        steps.append(step)
    def act(i, x):
        y = [Q(0)]*size
        for j,v in enumerate(x):
            if v:
                a,k = steps[i][j]
                y[j] += a*v
                if k >= 0:
                    y[k] += (1+a)*v
        return y
    # Orbit columns obtained by straightening a row inversion. The
    # triangularity and integrality needed for the computation are checked.
    cols = [[Q(1)]+[Q(0)]*(size-1)]
    for j in range(1, size):
        t = ts[j]
        i = next(i for i in range(n-1) if t[i] > t[i+1])
        k = steps[i][j][1]
        assert 0 <= k < j
        x = act(i,cols[k])
        assert x[j] and not any(x[j+1:])
        cols.append(x)
    def integral(x):
        y = [0]*size
        for j in reversed(range(size)):
            if x[j]:
                a = x[j]/cols[j][j]
                assert a.denominator == 1
                y[j] = a.numerator
                for l in range(j+1):
                    x[l] -= a*cols[j][l]
        assert not any(x)
        return y
    s = []
    for i in range(n-1):
        s.append([list(r) for r in zip(*(integral(act(i,x)) for x in cols))])
    ident = eye(size)
    for i,a in enumerate(s):
        assert mul(a,a) == ident
        for j,b in enumerate(s[:i]):
            if i == j+1:
                assert mul(mul(a,b),a) == mul(mul(b,a),b)
            else:
                assert mul(a,b) == mul(b,a)
    swaps = {}
    cas = zero(size)
    for j in range(1,n):
        b = s[j-1]
        jm = zero(size)
        for i in reversed(range(j)):
            m = b if i == j-1 else mul(b,mul(swaps[i,j-1],b))
            swaps[i,j] = m
            jm = plus(jm,m)
            assert mul(m,m) == ident
        cas = plus(cas,jm)
        # Diagonalization in the original tableau basis, B J = diag(c) B.
        for r in range(size):
            for col in range(size):
                assert sum(cols[h][r]*jm[h][col] for h in range(size)
                           if jm[h][col] and cols[h][r]) == ct[r][j]*cols[col][r]
    assert cas == plus(zero(size),ident,sum(ct[0]))
    # Unnormalized antisymmetrizer on the first k sites.
    anti = ident
    for k in range(2,n+1):
        x = ident
        for i in range(k-1):
            x = plus(x,swaps[i,k-1],-1)
        anti = mul(x,anti)
        assert mul(anti,anti) == plus(zero(size),anti,factorial(k))
        assert (anti == zero(size)) == (k > len(p))
    return swaps

def combination(size, swaps, weights, sign=-1):
    s = zero(size)
    for e,w in weights:
        if w:
            s = plus(s,swaps[e],sign*w)
    return s

# Coefficients in descending order. Given a real-rooted polynomial, testing
# at a rational point needs no floating point approximations.
def at(p, x, den=1):
    v, scale = p[0], den
    for a in p[1:]:
        v = x*v + scale*a
        scale *= den
    return v

def derivatives(p):
    while p:
        yield p
        p = tuple(x*i for i,x in zip(range(len(p)-1,0,-1),p))

def relation(ds, x, den=1):
    # Compare largest root to x/den.
    eq = False
    for j,p in enumerate(ds):
        v = at(p,x,den)
        if v < 0:
            return 1
        if not j and not v:
            eq = True
    return 0 if eq else -1

def primitive(p):
    g = gcd(*p)
    if not g:
        return ()
    j = next(i for i,a in enumerate(p) if a)
    if p[j] < 0:
        g = -g
    return tuple(x//g for x in p[j:])

def pgcd(p,q):
    while q:
        while p and len(p) >= len(q):
            a,b = p[0],q[0]
            p = primitive([b*x-(a*q[i] if i<len(q) else 0)
                           for i,x in enumerate(p)])
        p,q = q,p
    return p

def times(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            r[i+j] += x*y
    return tuple(r)

def hessenberg(a,mod):
    # Simultaneous row and inverse column operations modulo mod.
    n = len(a)
    for j in range(n-2):
        k = j+1
        h = next((i for i in range(k,n) if a[i][j]),None)
        if h is None:
            continue
        if h != k:
            a[h],a[k] = a[k],a[h]
            for row in a:
                row[h],row[k] = row[k],row[h]
        inv = pow(a[k][j],-1,mod)
        for i in range(k+1,n):
            if a[i][j]:
                t = (a[i][j]*inv)%mod
                a[i][j] = 0
                for l in range(k,n):
                    a[i][l] = (a[i][l]-t*a[k][l])%mod
                for row in a:
                    row[k] = (row[k]+t*row[i])%mod
    # Expand the leading minors of tI-A along the last column.
    ps = [[1]]
    for i,row in enumerate(a):
        p = ps[-1]+[0]
        u = 1
        for j in range(i,-1,-1):
            t = u*a[j][i]%mod
            if t:
                for l,x in enumerate(ps[j], i+1-j):
                    p[l] -= t*x
            if not j or not a[j][j-1]:
                break
            u = u*a[j][j-1]%mod
        ps.append([x%mod for x in p])
    return tuple(x if x<=mod//2 else x-mod for x in ps[-1])

def charpoly(a,w):
    # Eigenvalues have modulus at most w. No primality assumption is used.
    n = len(a)
    bound = (1+w)**n
    mod = (1 << max(61,(2*bound+1).bit_length()))-1
    while True:
        try:
            p = hessenberg([[x%mod for x in r] for r in a],mod)
            break
        except ValueError:  # a nonunit pivot, retry
            mod = 2*mod+1
    assert mod > 2*bound and p[0] == 1 and p[1] == -trace(a)
    assert sum(map(abs,p)) <= bound
    if n>1:
        assert p[1]**2-2*p[2] == sum(x*a[j][i] for i,r in enumerate(a)
                                      for j,x in enumerate(r) if x)
    return p

class Root:
    """Largest root. lo/den < root <= (lo+1)/den."""
    __slots__ = ('p','ds','lo','den')
    def __init__(self,p,w):
        self.p = p
        self.ds = tuple(derivatives(p))
        a,b = -w-1,w
        while b-a>1:
            m = (a+b)//2
            if relation(self.ds,m) > 0:
                a = m
            else:
                b = m
        self.lo,self.den = a,1
    def refine(self):
        self.lo *= 2
        self.den *= 2
        if relation(self.ds,self.lo+1,self.den)>0:
            self.lo += 1
    def integer(self,k):
        if k<=self.lo//self.den:
            return 1
        if k>(self.lo//self.den)+1:
            return -1
        return relation(self.ds,k)
    def compare(self,b):
        if self.p == b.p:
            return 0
        tried = False
        while True:
            if (self.lo+1)*b.den <= b.lo*self.den:
                return -1
            if (b.lo+1)*self.den <= self.lo*b.den:
                return 1
            if not tried and min(self.den,b.den)>=64:
                tried = True
                g = pgcd(self.p,b.p)
                if len(g)>1:
                    ds = tuple(derivatives(g))
                    def same(r):
                        # A single distinct root in the interval suffices.
                        return (relation(ds,r.lo,r.den)>0 and
                                variations(r.ds,r.lo,r.den)==
                                variations(ds,r.lo,r.den)) or (
                                relation(ds,r.lo,r.den)>0 and
                                distinct_top(r))
                    if same(self) and same(b):
                        return 0
                    # A gcd can have a smaller root very close to the top.
                    if (relation(ds,self.lo,self.den)>0 and
                        relation(ds,b.lo,b.den)>0):
                        tried = False
            if self.den <= b.den:
                self.refine()
            else:
                b.refine()
    def __lt__(self,b):
        return self.compare(b)<0

def variations(ds,x,den):
    signs = [v>0 for p in ds if (v:=at(p,x,den))]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def distinct_top(r):
    # Sign variations count roots above the point with multiplicity.
    g = pgcd(r.p,r.ds[1])
    return (variations(r.ds,r.lo,r.den)-
            variations(derivatives(g),r.lo,r.den)) == 1

def balanced(n,d):
    q,r = divmod(n,d)
    return tuple([q+1]*r+[q]*(d-r))

def casimir(n,d):
    return sum(a*i-comb(a,2) for i,a in enumerate(balanced(n,d)))

def clique_count(n,d):
    q,r = divmod(n,d)
    return q*comb(d,2)+comb(r,2)

def eigens(reps,weights):
    w = sum(t for _,t in weights)
    return {p:Root(charpoly(combination(len(tabs(p)),s,weights),w),w)
            for p,s in reps.items() if len(p)<=4}

def top(roots,d):
    return max(r for p,r in roots.items() if len(p)<=d)

def canonical(n,edges):
    # Color refinement followed by exhaustive permutations of tied classes.
    nbr = [[] for _ in range(n)]
    for i,j in edges:
        nbr[i].append(j)
        nbr[j].append(i)
    colors = [len(t) for t in nbr]
    while True:
        sig = [(colors[i],tuple(sorted(colors[j] for j in v)))
               for i,v in enumerate(nbr)]
        codes = {s:i for i,s in enumerate(sorted(set(sig)))}
        new = [codes[s] for s in sig]
        if len(set(colors)) == len(codes):
            break
        colors = new
    cells = [[j for j in range(n) if new[j]==c] for c in range(len(codes))]
    best = None
    for blocks in product(*(permutations(c) for c in cells)):
        pos = [0]*n
        for i,j in enumerate(chain.from_iterable(blocks)):
            pos[j] = i
        key = tuple(sorted((min(pos[i],pos[j]),max(pos[i],pos[j]))
                           for i,j in edges))
        if best is None or key<best:
            best,aut = key,1
        elif key == best:
            aut += 1
    return best,aut

def graphs(n,last):
    g = {}
    for edges in last:
        for mask in range(1<<(n-1)):
            e = edges+tuple((i,n-1) for i in range(n-1) if mask>>i & 1)
            key,aut = canonical(n,e)
            g[key] = factorial(n)//aut
    assert sum(g.values()) == 1 << comb(n,2)
    return g

def components(n,edges):
    groups = [{i} for i in range(n)]
    for i,j in edges:
        if groups[i] is not groups[j]:
            s = groups[i]|groups[j]
            for k in s:
                groups[k] = s
    return [s for i,s in enumerate(groups) if min(s)==i]

def packing(n,edges,d,strict):
    bit = [1<<i for i in range(n)]
    @cache
    def opt(mask):
        if not mask:
            return 0
        pivot = mask & -mask
        rest = mask^pivot
        a = rest
        best = 0
        while True:
            s = a|pivot
            if s.bit_count()<=d:
                score = sum(1 for i,j in edges if bit[i]&s and bit[j]&s)
                if not strict or score==comb(s.bit_count(),2):
                    best = max(best,score+opt(rest^a))
            if not a:
                break
            a = (a-1)&rest
        return best
    v = opt((1<<n)-1)
    opt.cache_clear()
    return v

def bmatch(n,weights,b):
    nbr = [[] for _ in range(n)]
    for (i,j),w in weights:
        nbr[i].append((j,w))
    @cache
    def opt(c):
        if not c:
            return 0
        i = n-len(c)
        avail = [(j-i,w) for j,w in nbr[i] if c[j-i]]
        best = 0
        for k in range(min(c[0],len(avail))+1):
            for choice in combinations(avail,k):
                x = list(c)
                t = 0
                for j,w in choice:
                    x[j] -= 1
                    t += w
                best = max(best,t+opt(tuple(x[1:])))
        return best
    ans = opt((b,)*n)
    opt.cache_clear()
    return ans

@cache
def colorings(n,k):
    if not n:
        return ((),)
    return tuple(t+(a,) for t in colorings(n-1,k)
                 for a in range(min(k,max(t,default=-1)+2)))

def cuts(n,weights,d):
    return max(sum(w for (i,j),w in weights if t[i]!=t[j])
               for t in colorings(n,d))

def check_characters(n,reps):
    # Every cycle type. The trace on balanced words is the number of ways
    # to color the cycles to their prescribed total sizes.
    cls = list(partitions(n))
    sizes = []
    chars = {}
    for typ in cls:
        z = 1
        for k,r in Counter(typ).items():
            z *= k**r*factorial(r)
        sizes.append(factorial(n)//z)
    assert sum(sizes)==factorial(n)
    for p,s in reps.items():
        row = []
        for typ in cls:
            a = eye(len(tabs(p)))
            j = 0
            for k in typ:
                for i in range(j,j+k-1):
                    a = mul(a,s[i,i+1])
                j += k
            row.append(trace(a))
        chars[p] = row
    def inner(x,y):
        v = sum(h*a*b for h,a,b in zip(sizes,x,y))
        assert v%factorial(n)==0
        return v//factorial(n)
    for p in cls:
        for q in cls:
            assert inner(chars[p],chars[q])==int(p==q)
    out = {}
    for d in DIMS:
        target = balanced(n,d)
        @cache
        def count(cycles,t):
            if not cycles:
                return int(not any(t))
            return sum(count(cycles[1:],t[:i]+(a-cycles[0],)+t[i+1:])
                       for i,a in enumerate(t) if a>=cycles[0])
        x = [count(typ,target) for typ in cls]
        mult = {p:inner(x,y) for p,y in chars.items()}
        assert all(m>=0 and (m>0)==(len(p)<=d) for p,m in mult.items())
        assert x == [sum(mult[p]*chars[p][i] for p in cls)
                     for i in range(len(cls))]
        count.cache_clear()
        out[d] = mult
    return out

def check_local(n,reps):
    for p,s in reps.items():
        m = len(tabs(p))
        ident = eye(m)
        for e,a in s.items():
            t = plus(ident,a,-1)
            assert mul(t,t)==plus(t,t)
            assert mul(t,a)==plus(zero(m),t,-1)
            for f,b in s.items():
                if e>=f:
                    continue
                g = tuple(sorted(set(e)^set(f)))
                ab,ba = mul(a,b),mul(b,a)
                if len(g)==4:
                    assert ab==ba
                    continue
                c = s[g]
                anti = plus(plus(plus(ident,a,-1),b,-1),c,-1)
                anti = plus(plus(anti,ab),ba)
                if len(p)<=2:
                    assert anti==zero(m)
                assert mul(anti,anti)==plus(zero(m),anti,6)
                lhs = plus(mul(t,b),mul(plus(ident,b,-1),a))
                assert lhs==plus(plus(ident,c,-1),anti,-1)

def check_deletion(n,reps,weights):
    # Full qubit endpoint-deletion identity including the matching slacks.
    mu = bmatch(n,weights,1)
    w = sum(t for _,t in weights)
    for p,s in reps.items():
        if len(p)>2:
            continue
        m = len(tabs(p))
        ident = eye(m)
        a = combination(m,s,weights)
        b = plus(plus(zero(m),ident,mu),a,-1)
        rhs = mul(b,b)
        for e,u in weights:
            t = plus(ident,s[e],-1)
            dis = [(f,v) for f,v in weights if set(e).isdisjoint(f)]
            assert mu>=u+bmatch(n,dis,1)
            c = plus(combination(m,s,dis,1),ident,mu-u)
            # Commute disjoint factors and check the doubled sandwich.
            rhs = plus(rhs,mul(t,c),u)
            assert mul(t,mul(c,t))==plus(mul(t,c),mul(t,c))
            for f,v in weights:
                if e<f and len(set(e)&set(f))==1:
                    g = tuple(sorted(set(e)^set(f)))
                    rhs = plus(rhs,plus(ident,s[g],-1),u*v)
        assert rhs==plus(zero(m),b,w+mu)

def shifted(p,w):
    # p(t+w)
    a = (p[0],)
    for x in p[1:]:
        a = times(a,(1,w))
        a = a[:-1]+(a[-1]+x,)
    return a

def forest_check(n,d,weights,reps,mult):
    # Only small configuration graphs are used for independent forest sums.
    base = tuple(i for i,m in enumerate(balanced(n,d)) for _ in range(m))
    words = sorted(set(permutations(base)))
    where = {t:i for i,t in enumerate(words)}
    v = len(words)
    assert v<=12
    moves = []
    a = zero(v)
    for r,t in enumerate(words):
        for (i,j),w in weights:
            u = list(t)
            u[i],u[j] = u[j],u[i]
            k = where[tuple(u)]
            a[k][r] -= w
            if r<k:
                moves.append((r,k,w))
    assert len(moves)<=18
    w = sum(z for _,z in weights)
    lap = plus(a,eye(v),w)
    assert all(sum(row)==0 for row in lap)
    coeff = [0]*(v+1)
    def visit(start,blocks,mass,k):
        rooted = mass
        for group in blocks:
            rooted *= group.bit_count()
        coeff[k] += (-1)**k*rooted
        for l in range(start,len(moves)):
            i,j,t = moves[l]
            x = next(b for b in blocks if b>>i&1)
            y = next(b for b in blocks if b>>j&1)
            if x!=y:
                visit(l+1,[b for b in blocks if b!=x and b!=y]+[x|y],
                      mass*t,k+1)
    visit(0,[1<<i for i in range(v)],1,0)
    p = shifted(coeff,w)
    assert p==charpoly(a,w)
    q = (1,)
    for shape,m in mult.items():
        if m:
            h = combination(len(tabs(shape)),reps[shape],weights)
            f = charpoly(h,w)
            for _ in range(m):
                q = times(q,f)
    assert p==q

def check_examples(n,reps):
    def compare_example(weights,expected):
        rs = eigens(reps,weights)
        for d,k in zip(DIMS,expected):
            r = top(rs,d)
            if isinstance(k,int):
                assert r.integer(k)==0
            else:
                assert r.compare(Root(k,sum(w for _,w in weights)))==0
    if n==3:
        compare_example([((0,1),2),((0,2),1)],[(1,0,-3),3,3])
    if n==4:
        compare_example([(e,1) for e in pairs(4)[1:]],[1,3,5])
        compare_example([((i,i+1),1) for i in range(3)],
                        [(1,0,-3),(1,-2,-1),3])
        compare_example([((0,1),3),((0,2),2),((0,3),2)],
                        [(1,2,-11),5,7])
    if n==5:
        cycle = [((i,i+1),1) for i in range(4)]+[((0,4),1)]
        rs = eigens(reps,cycle)
        for d,shape,poly in (
            (2,(3,2),(1,5,0,-20,0,16)),
            (3,(2,2,1),(1,-5,0,20,0,-16)),
            (4,(2,1,1,1),times((1,-5,5),(1,-5,5)))):
            assert rs[shape].p==poly and rs[shape].compare(top(rs,d))==0
        compare_example(cycle,
                        [(1,2,-4),(1,-2,-4),(1,-5,5)])
    if n==6:
        g = [(i,j) for i in range(3) for j in range(3,6)]
        for d,shape,poly,factors in (
            (3,(2,2,2),(1,-2,-12),[(1,0),(1,-2),(1,-2)]),
            (4,(2,2,1,1),(1,-9,19,9,-28),[(1,-1),(1,-2),(1,-4),(1,-5,2)])):
            es = [(e,1) for e in g if e[1]-e[0]!=3 or e[0]>=6-d]
            rs = eigens(reps,es)
            assert rs[shape].compare(Root(poly,len(es)))==0
            assert rs[shape].compare(top(rs,d))==0
            for f in factors:
                poly = times(poly,f)
            assert rs[shape].p==poly
        compare_example([((i,j),1) for i in range(3) for j in range(3,6)],
                        [3,3,5])
    for d in DIMS:
        g = [(e,1) for e in pairs(n) if e[0]%d != e[1]%d]
        assert top(eigens(reps,g),d).integer(clique_count(n,d))==0

def check_weighted(n,reps):
    from itertools import combinations_with_replacement
    num = 0
    for vals in combinations_with_replacement((1,2,4),n-1):
        a = vals[::-1]
        weights = [((i,n-1),w) for i,w in enumerate(a)]
        rs = eigens(reps,weights)
        for d in DIMS:
            b = d-1
            cmp = top(rs,d).integer(sum(a[:b]))
            assert cmp<=0 and (cmp==0)==(len(a)<=b or a[b-1]==a[-1])
        num += 1
    for seed in range(6):
        weights = [(e,1+(l*l+3*seed+7*l)%9) for l,e in enumerate(pairs(n))
                   if (l+seed+e[0]*e[1])%4]
        rs = eigens(reps,weights)
        check_deletion(n,reps,weights)
        for d in DIMS:
            w = sum(t for e,t in weights)
            r = top(rs,d)
            assert r.integer(2*cuts(n,weights,d)-w)<=0
            ub = sum(sum(sorted((z for e,z in weights if j in e),
                                reverse=True)[:d-1]) for j in range(n))
            assert relation(r.ds,ub,2)<=0
            if d==2:
                t = r.integer(bmatch(n,weights,1))
                assert t<=0 and (t==0)==qubit_sharp(n,weights)
        num += 1
    return num

def check_tree(n,edges,d,r,mu):
    # Independent calculation using only the ordinary Laplacian.
    assert n==d+1
    w = sum(t for e,t in edges)
    a = zero(n)
    for (i,j),t in edges:
        a[i][i] -= t
        a[j][j] -= t
        a[i][j] += t
        a[j][i] += t
    a = plus(a,eye(n),w)
    p = charpoly(a,w)
    q = [1]
    for v in p[1:-1]:
        q.append(v+w*q[-1])
    assert times((1,-w),tuple(q))==p
    h = Root(tuple(q),w)
    assert r.compare(h)==0
    lower = w-min(x for e,x in edges)
    assert mu.compare(max(h,Root((1,-lower),w)))==0

def weighted_trees(n,reps):
    d = n-1
    if d not in DIMS:
        return
    for z in range(7):
        es = [(((i*i+z)%i,i),1+(i*i+2*z)%7) for i in range(1,n)]
        r = top(eigens(reps,es),d)
        mu = max(top(eigens(reps,[e for j,e in enumerate(es) if mask>>j&1]),d)
                 for mask in range(1<<len(es)))
        check_tree(n,es,d,r,mu)

def qubit_sharp(n,weights):
    # Test the injection-sum criterion separately on each component.
    w = dict(weights)
    edges = [e for e,z in weights if z]
    for comp in components(n,edges):
        if len(comp)==1:
            continue
        colors = {min(comp):0}
        while len(colors)<len(comp):
            for i,j in edges:
                if i in comp:
                    if i in colors:
                        colors[j] = 1-colors[i]
                    elif j in colors:
                        colors[i] = 1-colors[j]
            if any(colors[i]==colors[j] for i,j in edges
                   if i in colors and j in colors):
                return False
        a,b = sorted(([x for x,t in colors.items() if t==c]
                      for c in (0,1)),key=len)
        sums = {sum(w.get((min(i,j),max(i,j)),0) for i,j in zip(a,t))
                for t in permutations(b,len(a))}
        if len(sums)>1:
            return False
    return True

def named_graphs(n):
    k = {}
    if n==4:
        k[canonical(n,pairs(4)[1:])[0]] = (2,3,5)
    if n==5:
        cycle = ((0,1),(1,2),(2,3),(3,4),(0,4))
        k[canonical(n,cycle)[0]] = (2,(1,-2,-4),(1,-5,5))
    if n==6:
        g = tuple((i,j) for i in range(3) for j in range(3,6))
        k[canonical(n,g)[0]] = (3,(1,-2,-12),(1,-9,19,9,-28))
    return k

def multipartite(n,reps):
    for d in DIMS:
        if n%d:
            continue
        g = [(e, 2+sum(i%3 for i in e)) for e in pairs(n)
             if e[0]%d != e[1]%d]
        r = top(eigens(reps,g),d)
        assert r.integer((d-1)*sum(1+i%3 for i in range(n)))==0
    for a in range(1,n//2+1):
        for plus in (False,True):
            g = [((i,j),1+i+(j if plus and n==2*a else 0))
                 for i in range(a) for j in range(a,n)]
            assert qubit_sharp(n,g)
            assert top(eigens(reps,g),2).integer(bmatch(n,g,1))==0

def census(n,g,reps):
    # Dynamic programming over edge deletions. Canonicalization uses all
    # graphs, including disconnected ones.
    named = named_graphs(n)
    assert named.keys()<=g.keys()
    saved = {}
    counts = {d:Counter() for d in DIMS}
    for edges in sorted(g,key=len):
        m = len(edges)
        weights = tuple((e,1) for e in edges)
        children = {canonical(n,edges[:i]+edges[i+1:])[0] for i in range(m)}
        comps = components(n,edges)
        rs = eigens(reps,weights)
        saved[edges] = {}
        for d in DIMS:
            b = d-1
            r = top(rs,d)
            old = max((saved[f][d] for f in children), default=r)
            mu = max(r,old)
            saved[edges][d] = mu
            if edges in named:
                target = named[edges][d-2]
                if isinstance(target,int):
                    assert mu.integer(target)==0
                else:
                    assert mu.compare(Root(target,m))==0
            bm = bmatch(n,weights,b)
            pack = packing(n,edges,d,True)
            cut = cuts(n,weights,d)
            sat = max(map(len,comps))<=d
            assert (r.integer(m)==0) == sat == (mu.integer(m)==0)
            assert mu.integer(pack)>=0 and mu.integer(cut)<=0
            assert (mu.integer(cut)==0) == sat
            assert r.integer(2*cut-m)<=0
            assert relation(mu.ds,b*n,2)<=0
            if d==2:
                assert pack == bm and mu.integer(bm)==0
                assert (r.integer(bm)==0)==qubit_sharp(n,weights)
            if n==d+1:
                if m==n-1 and len(comps)==1:
                    check_tree(n,weights,d,r,mu)
                missing = set(pairs(n))-set(edges)
                is_star = bool(missing) and any(
                    all(i in e for e in missing) for i in range(n))
                assert mu.integer(comb(d,2))<=0
                assert (r.integer(comb(d,2))==0)==is_star
                assert (mu.integer(comb(d,2))==0)==(pack==comb(d,2))
            if m==comb(n,2):
                assert r.integer(casimir(n,d))==0
                assert mu.integer(clique_count(n,d))==0
            if m and any(all(i in e for e in edges) for i in range(n)):
                assert r.integer(min(b,m))==0
            if len(comps)==1:
                c = counts[d]
                c['graphs'] += 1
                c['attain'] += r.compare(mu)==0
                c['clique_fail'] += r.integer(pack)>0
                c['block_fail'] += r.integer(packing(n,edges,d,False))>0
                c['b_equal'] += r.integer(bm)==0
                c['b_fail'] += r.integer(bm)>0
                c['color_fail'] += r.integer(cuts(n,weights,b))>0
                c['cap_fail'] += r.integer(clique_count(n,d))>0
                c['cap_equal'] += r.integer(clique_count(n,d))==0
    return counts

def check_transfer(n):
    # Check the two replacement directions on word basis vectors. Only two
    # letters are active. Other letters all behave as the third symbol.
    def replace(word,src,dst):
        for i,c in enumerate(word):
            if c==src:
                yield word[:i]+(dst,)+word[i+1:]
    def swap(word,i):
        return word[:i]+(word[i+1],word[i])+word[i+2:]
    for t in product(range(3),repeat=n):
        u = list(replace(t,0,1))
        v = list(replace(t,1,0))
        c = Counter(x for y in u for x in replace(y,1,0))
        c.subtract(x for y in v for x in replace(y,0,1))
        c[t] -= t.count(0)-t.count(1)
        assert not any(c.values())
        for i in range(n-1):
            assert (set(swap(y,i) for y in u)==
                    set(replace(swap(t,i),0,1)))

def check_sos(n,reps):
    # Direct Lagrange projectors on each integral-spectrum star block.
    # In a nonorthogonal basis test P^2=P and sum (c-s)P^2=cI-A.
    for p,s in reps.items():
        m = len(tabs(p))
        ident = eye(m)
        a = combination(m,s,[((i,n-1),1) for i in range(n-1)])
        roots = {-contents(t)[-1] for t in tabs(p)}
        c = max(roots)
        total = zero(m)
        squares = zero(m)
        for r in roots:
            v = ident
            den = 1
            for b in roots-{r}:
                v = mul(v,plus(a,ident,-b))
                den *= r-b
            proj = [[Q(x,den) for x in row] for row in v]
            assert mul(proj,proj)==proj
            assert mul(a,proj)==plus(zero(m),proj,r)
            total = plus(total,proj)
            squares = plus(squares,mul(proj,proj),c-r)
        assert total==ident and squares==plus(plus(zero(m),ident,c),a,-1)

def check_sector_vectors(n,g,named):
    # Sparse actions on balanced words for exact expectations and SDP cuts.
    for d in DIMS:
        base = tuple(i for i,m in enumerate(balanced(n,d)) for _ in range(m))
        words = sorted(set(permutations(base)))
        index = {x:i for i,x in enumerate(words)}
        moves = {}
        for i,j in pairs(n):
            col = []
            for t in words:
                a = list(t)
                a[i],a[j] = a[j],a[i]
                col.append(index[tuple(a)])
            moves[i,j] = col
        for sign in (-1,1):
            # Integer amplitudes varying across the word orbit.
            v = [((k*k+sign*7*k+12)%23)-11 for k in range(len(words))]
            norm = sum(x*x for x in v)
            assert norm
            y = {}
            for e,h in moves.items():
                z = -sum(v[i]*v[j] for i,j in enumerate(h))
                assert norm+z==sum((v[i]-v[j])**2 for i,j in enumerate(h) if i<j)
                y[e] = max(0,z)
                assert y[e]<=norm
            for i in range(n):
                assert sum(y[e] for e in y if i in e)<=(d-1)*norm
            for u in combinations(range(n),d+1):
                assert sum(y[e] for e in combinations(u,2))<=comb(d,2)*norm
            for es in named:
                assert es in g
                bound = named[es][d-2]
                z = sum(y[e] for e in es)
                if isinstance(bound,int):
                    assert z<=norm*bound
                else:
                    assert relation(derivatives(bound),z,norm)>=0

def check_exterior(n,reps):
    # Compare each signed permutation on wedge sites to the one-particle
    # edge Laplacian acting separately on each wedge slot.
    for k in range(1,min(n,3)+1):
        bases = list(combinations(range(n),k))
        pos = {e:i for i,e in enumerate(bases)}
        def term(t):
            if len(set(t))!=len(t):
                return 0,0
            inv = sum(a>b for a,b in combinations(t,2))
            return pos[tuple(sorted(t))],(-1)**inv
        size = len(bases)
        a = zero(size)
        weights = []
        for i,j in pairs(n):
            w = 1+(5*i+j)%4
            weights.append(((i,j),w))
            perm = {i:j,j:i}
            for h,t in enumerate(bases):
                r,z = term(tuple(perm.get(x,x) for x in t))
                a[r][h] -= w*z
                lhs = [0]*size
                lhs[h] = 1
                lhs[r] -= z
                rhs = [0]*size
                for l,x in enumerate(t):
                    if x in perm:
                        rhs[h] += 1
                        r,z = term(t[:l]+(perm[x],)+t[l+1:])
                        rhs[r] -= z
                assert lhs==rhs
        w = sum(v for e,v in weights)
        p = charpoly(a,w)
        r = Root(p,w)
        assert r.compare(top(eigens(reps,weights),k+1))<=0

def main():
    start = monotonic()
    last = {():1}
    weighted = forests = 0
    totals = {d:Counter() for d in DIMS}
    labels = [0]
    for n in range(1,8):
        reps = {p:specht(p) for p in partitions(n)}
        assert sum(len(tabs(p))**2 for p in reps)==factorial(n)
        mult = check_characters(n,reps)
        if n<=5:
            check_local(n,reps)
        check_examples(n,reps)
        weighted += check_weighted(n,reps)
        weighted_trees(n,reps)
        multipartite(n,reps)
        if n<=4:
            for d in DIMS:
                if n==4 and d==4:
                    continue
                for m in range(1<<(n-1)):
                    es = [((i,i+1),i+1) for i in range(n-1) if m>>i&1]
                    forest_check(n,d,es,reps,mult[d])
                    forests += 1
        g = graphs(n,last)
        check_transfer(n)
        check_sos(n,reps)
        check_exterior(n,reps)
        check_sector_vectors(n,g,named_graphs(n))
        con = [e for e in g if len(components(n,e))==1]
        labels.append((1<<comb(n,2))-sum(comb(n-1,k-1)*labels[k]*
                       (1<<comb(n-k,2)) for k in range(1,n)))
        assert sum(g[e] for e in con) == labels[n]
        stats = census(n,g,reps)
        print(f'n={n}  all={len(g)}  connected={len(con)}  labeled={labels[n]}')
        assert len(con)==[0,1,1,2,6,21,112,853][n]
        assert len(g)==[0,1,2,4,11,34,156,1044][n]
        assert labels[n]==[0,1,1,4,38,728,26704,1866256][n]
        assert [stats[d]['attain'] for d in DIMS]==[
            [],[1,1,1],[1,1,1],[1,2,2],[2,4,6],[2,8,17],[3,18,50],
            [3,28,167]][n]
        for d in DIMS:
            print(f"  d={d} equality={stats[d]['attain']}")
            totals[d].update(stats[d])
        last = g
        print("elapsed %.2fs"%(monotonic()-start),flush=True)
    print("Candidate counterexamples among connected graphs")
    print("d    clique   block   (d-1)-cut   b-match   F_d(n)")
    for d,c in totals.items():
        assert c['graphs']==996 and c['cap_fail']==c['b_fail']==0
        assert c['attain']==(13,62,244)[d-2]
        assert c['clique_fail']==(0,335,810)[d-2]
        assert c['block_fail']==(0,158,395)[d-2]
        assert c['b_equal']==(13,27,33)[d-2]
        assert c['color_fail']==(727,2,1)[d-2]
        print(d, *(f"{c[key+'_fail']:9d}" for key in
                   ('clique','block','color','b','cap')))
    print("Checked 1,252 graph classes, including 996 connected classes")
    print("Dimensions",DIMS,"attaining counts",
          [c['attain'] for c in totals.values()])
    assert sum(labels)==1893732 and weighted==126 and forests==37
    print("weighted star/general tests",weighted,"forest tests",forests)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert peak*1024<300_000_000
    print(f"0 failures, peak RSS {peak} KiB")

if __name__ == '__main__':
    main()
