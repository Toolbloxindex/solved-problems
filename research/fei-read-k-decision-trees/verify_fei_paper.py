#!/usr/bin/env python3
"""Standalone verifier for the manuscript paper.tex (Correia, 2026):
"A doubly logarithmic entropy-influence bound for read-k decision trees and a
nearly sharp read-once constant".

Checks every computer-assisted step and stress-tests every analytic theorem:
  * Theorems 3.2, 3.4 and Proposition 3.5: covariance bound, exact maxima D(k),
    selector trees for all k <= 65;
  * Theorem 4.1: the exact read-3 tree (Cov = 203/128, Var = 1, I = 461/256)
    and the amplification identities;
  * Theorem 5.3/Corollary 5.5: the entropy bound (5.3) and closed form (5.4)
    on all reduced 3-variable trees and thousands of further trees;
  * Theorem 6.3 (Lemmas 6.4, 6.5): interval-arithmetic certificates, k = 1..4;
  * Theorem 6.7: the explicit read-once witness with H > 4.2491 I.

Use Python 3.10+ without -O. Standard library only. Deterministic (seeded
pseudorandom generators). Every certification step is integer or rational
interval arithmetic; floating point is used only for printing.
"""
import resource
if not __debug__:
    raise SystemExit("Assertions are required. Run without -O.")
_limit = 96 * 1024**2
_soft, _hard = resource.getrlimit(resource.RLIMIT_AS)
if _soft == resource.RLIM_INFINITY or _soft > _limit:
    resource.setrlimit(resource.RLIMIT_AS, (_limit, _hard))

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import count, product
from random import Random
from math import isqrt, factorial
import base64, hashlib, zlib

P = 1 << 64
W = 1 << 96

def ceildiv(a, b):
    return -((-a) // b)

def ln12(n, d):
    """Integer interval in units 1/W. For 1 <= n/d <= 2."""
    assert d <= n <= 2*d
    a, b = n-d, n+d
    u, v = 2*a*W, b
    low = 0
    for j in range(24):
        low += u // ((2*j+1)*v)
        u *= a*a
        v *= b*b
    return low, low+24+ceildiv(u*b*b, 49*v*(b*b-a*a))

LN0, LN1 = ln12(2, 1)
E0, E1 = Q(W, LN1), Q(W, LN0)   # bounds on log_2(e)
assert Q(1442695, 10**6) < E0 < E1 < Q(1442696, 10**6)

@lru_cache(maxsize=16384)
def logs(n, d=1):
    """Integer interval for P log2(n/d), exact on powers of two."""
    assert n > 0 and d > 0
    j = n.bit_length()-d.bit_length()
    if j >= 0:
        d <<= j
    else:
        n <<= -j
    if n < d:
        n *= 2
        j -= 1
    if n == d:
        return j*P, j*P
    lo, hi = ln12(n, d)
    return j*P+lo*P//LN1, j*P+ceildiv(hi*P, LN0)

def logbound(x, hi=False):
    return Q(logs(x.numerator, x.denominator)[hi], P)

def eta(x, hi=False):
    return -x*logbound(x, not hi) if x else Q(0)

def h(x, hi=False):
    assert 0 <= x <= 1
    return eta(x, hi)+eta(1-x, hi)

# Taylor series through term 20 and a geometric majorant of its tail.
EULER_HI = sum(Q(1,factorial(i)) for i in range(21))+Q(1,20*factorial(20))
@lru_cache(maxsize=4096)
def closed_lower(B):
    """Lower bound for the right side of (5.4). Valid for every B > 0."""
    assert B > 0
    x = B*EULER_HI**3
    root_hi = Q(1+isqrt((P*P*x.numerator)//x.denominator),P)
    assert root_hi**2 > x
    return logbound(B)+3*E0+2*E0/root_hi

def scalar_checks():
    for centi,milli,param,_ in CERTS:
        # Global supporting line bound on the overlap cost at this C.
        u = Q(param, 100000)
        a, z = 2*u/(1+u*u), (1-u*u)/(1+u*u)
        assert a*a+z*z == 1
        half = Q(centi,200)
        cap = half*a-1+h((1-a)/2, True)-h((1-z)/2)
        def slope(hi):
            return half-(logbound((1+a)/(1-a), not hi)
                          + a/z*logbound((1+z)/(1-z), not hi))/2
        assert cap+max(-a*slope(False),(1-a)*slope(True)) < Q(milli,1000)
    # Check the elementary inequalities on rational parametrizations, endpoints
    # and near-degenerate dyadics, including signs of both children.
    grid = {Q(i, 512) for i in range(513)} | {Q(1,1<<i) for i in range(10,26)}
    for t in grid:
        assert h(t) >= 2*min(t, 1-t)
        a, z = 2*t/(1+t*t), (1-t*t)/(1+t*t)
        b = (1-z)/2
        for sign in (-1, 1):
            q = (1-sign*a)/2
            assert 1-h(b) <= 2*q*E0
            assert Q(17,8)*sign*a-1+h(q,True)-h(b) < Q(529,1000)
        for beta in (Q(1,8),Q(1,2),1,Q(3,2),2,3,7,10,1024,1<<30):
            # Stress the maximization immediately preceding (5.4), for any B > 0.
            lhs = (1-t)*logbound(beta,True)+(3-t)*E1+2*eta(t,True)
            assert lhs <= closed_lower(beta)
        if t:
            assert h(t, True) <= eta(t)+t*E0
    assert 2+6*logbound(3) > Q(11509,1000)
    print("Scalar certificates passed, including all four supporting lines")
    headline_table()

def closed_upper(B):
    """Upper bound for the right side of (5.4)."""
    x = B*Q(27182818284,10**10)**3
    root_lo = Q(isqrt((P*P*x.numerator)//x.denominator),P)
    assert root_lo**2 <= x
    return logbound(B,True)+3*E1+2*E1/root_lo

def headline_table():
    """Corollary 5.5 values with B = 2 + D(k), compared with 2+(2k+2)log2(3)."""
    rows = []
    for k in (1,2,3,4,16,1024,1<<20):
        B = 2+D(k)
        lo, hi = closed_lower(B), closed_upper(B)
        assert lo <= hi
        www = 2+(2*k+2)*logbound(3)
        assert hi < www
        rows.append((lo, hi, "k=%d: %.4f" % (k, float(hi))))
    # Sanity check of monotonicity in k (the closed form increases on B >= 2).
    assert all(r[1] < s[0] for r, s in zip(rows, rows[1:]))
    rows = [r[2] for r in rows]
    print("Closed form (5.4) at B=2+D(k), upper values:", ", ".join(rows))

# The polynomial is U(s)=(1-s^2) sum_j B[j] T_{2j}(s)/10^6.
# (C in hundredths, overlap cap in thousandths, tangent parameter, B)
CERTS = [
    (425,529,31911,(1569600,-169882,23432,33110,25412,16071,8653,4212,2377,1425)),
    (434,556,32914,(2081800,-126072,52105,49994,32734,17399,8085,4333,2355,11)),
    (447,595,34375,(2664000,-58684,93508,69840,37604,16412,8159,4451,-357,742)),
    (468,662,36759,(3360400,-20169,87496,34308,-4289,-11478,-7506,-8341,-736,61)),
]
N = 1 << 16
assert P % (N*N*8) == 0

@lru_cache(maxsize=8192)
def potential(i,B):
    """Lower endpoint in units 1/P. Upper endpoint is lower + 1."""
    assert 0 <= i <= N
    den = N*N
    arg = 2*i*i-den
    # Numerators of T_j(arg/den) with denominator den**j
    r, t = 1, arg
    num = B[0]
    for b in B[1:]:
        num = den*num+b*t
        r, t = t, 2*arg*t-den*den*r
    return (P*(den-i*i)*num)//(10**6*den**len(B))

@lru_cache(maxsize=8192)
def eta_square_hi(i):
    if not i:
        return 0
    return ceildiv(-2*i*i*logs(i,N)[0], N*N)

def floor_hi(i,k):
    _,milli,_,B = CERTS[k-1]
    return (eta_square_hi(i)-potential(i,B)
            +ceildiv(P*(k-1)*milli*(N*N-i*i),1000*N*N))

@lru_cache(maxsize=32768)
def gate_hi(i,j,k):
    centi,_,_,B = CERTS[k-1]
    assert 0 <= i and 0 <= j and i+j <= N
    return (eta_square_hi(j)+potential(i,B)+1
            -(potential(i+j,B)+potential(abs(i-j),B))//2
            -(((centi-400)*(N*N-i*i)+(centi+400)*j*j)*P//(200*N*N)))

def certify_potential(k):
    """Cover both continuous domains, with no acceptance at a depth cutoff."""
    centi,milli,_,B = CERTS[k-1]
    floor = Q((k-1)*milli,1000)
    assert Q(425,100) <= Q(centi,100) <= Q(468,100)
    assert sum(abs(b)*(16*j*j+2) for j,b in enumerate(B)) < 49*10**6
    assert sum(abs(b)*4*j*j for j,b in enumerate(B)) < 11*10**6
    assert Q(sum(B),10**6)-Q(11,16384) > E1+floor
    assert 6*E1 < 9 and 98+9+9 <= 116 and 49+9+2*floor < 64
    assert Q(18+25,512) < Q(1,8) and 18 > 2*E1
    def floor_mesh(i,w):
        if i >= N-N//16384:
            return 1
        if max(floor_hi(i,k),floor_hi(i+w,k))+8*w*w*(P//(N*N)) <= 0:
            return 1
        assert w > 1, ("floor",i,w)
        return floor_mesh(i,w//2)+floor_mesh(i+w//2,w//2)
    # Triangle vertices (i,j),(i+w,j),(i,j+w). Signed leg w.
    def mesh(i,j,w):
        if max(j,j+w) <= N//512:
            return 1, abs(w)
        if max(gate_hi(i,j,k),gate_hi(i+w,j,k),gate_hi(i,j+w,k))+29*w*w*(P//(N*N)) <= 0:
            return 1, abs(w)
        assert abs(w)>1, ("gate",i,j,w)
        b = w//2
        parts = (mesh(i,j,b),mesh(i+b,j,b),mesh(i,j+b,b),mesh(i+b,j+b,-b))
        return sum(t for t,_ in parts), min(m for _,m in parts)
    intervals = floor_mesh(0,N)
    triangles, w = mesh(0,0,N)
    print("Read",k,"potential certified:", intervals,"intervals,",triangles,
          "triangles, smallest leg 1/"+str(N//w))
    gate_hi.cache_clear()
    potential.cache_clear()
    eta_square_hi.cache_clear()

def D(k):
    if not k:
        return Q(0)
    m = k.bit_length()-1
    return m+Q(k-(1<<m),1<<m)

def discrete_checks():
    opt = [Q(0), Q(0)]
    for k in range(2,257):
        opt.append(max(max(opt[j],opt[k-j],1+(opt[j]+opt[k-j])/2)
                       for j in range(1,k//2+1)))
        assert opt[-1] == D(k) <= logbound(k)
        assert (opt[-1] == logbound(k)) == (k & (k-1) == 0)
    # Check all mass split endpoints, plus some interior rational points.
    for a,b in product(range(1,33),repeat=2):
        for x,y in product(range(6),repeat=2):
            assert (2*min(x,y)+x*D(a)+y*D(b)) <= (x+y)*D(a+b)
    print("Sharp discrete recurrence verified through k=256")

def walsh(bits, size):
    a = [1 if (bits>>i)&1 else -1 for i in range(size)]
    s = 1
    while s < size:
        for i in range(0,size,2*s):
            for j in range(i,i+s):
                x,y = a[j],a[j+s]
                a[j],a[j+s] = x+y,x-y
        s *= 2
    return a

@lru_cache(maxsize=12)
def masks(n):
    size = 1<<n
    return tuple(sum(1<<j for j in range(size) if not j>>i&1) for i in range(n))

@lru_cache(maxsize=4096)
def metric(k):
    return D(k)

def check_tree(T,n):
    """Integer bit-parallel truth tables. A tuple is (coordinate, plus, minus).
    All recursive energies are in units 1/size^2. The independent transform at
    the end uses the truth table only. Fresh occurrence weights use the same units.
    """
    size = 1<<n
    R = size*size
    pos = masks(n)
    full = (1<<size)-1
    counts, occurrences = [0]*n,[[] for i in range(n)]
    charges = [0]*n
    def visit(t,path,depth):
        if type(t) is int:
            assert abs(t)==1
            return (full if t==1 else 0), t*size, 0,0,0,0,0
        i,g,h_ = t
        assert 0 <= i < n and not (path>>i&1)
        counts[i] += 1
        passed = path | (1<<i)
        a,x,C,L,F,M,J = visit(g,passed,depth+1)
        b,y,c,l,f,m,j = visit(h_,passed,depth+1)
        z = (x+y)//2
        diff = (a^b).bit_count()*size
        cov = R-2*diff-x*y
        d2 = ((x-y)//2)**2
        v = R-z*z
        assert 2*diff == v+d2-cov and d2 <= diff
        assert abs(x-y)*size <= 2*diff
        if diff:
            occurrences[i].append(diff>>depth)
        local = 0
        for r in range(n):
            if passed>>r&1:
                continue
            shift = 1<<r
            common = min(((a^(a>>shift))&pos[r]).bit_count(),
                         ((b^(b>>shift))&pos[r]).bit_count())*2*size
            local += common
            charges[r] += common>>depth
        assert abs(cov) <= local
        return ((a&pos[i])|(b&(full^pos[i])),z,
                cov+(C+c)//2,v+(L+l)//2,diff+(F+f)//2,
                abs(cov)+(M+m)//2,d2+(J+j)//2)
    tt,mu,cov,L,I,absolute,stops = visit(T,0,0)
    V = R-mu*mu
    assert V == stops <= I <= L == 2*I-V+cov
    assert abs(cov) <= absolute <= sum(charges)
    k = max(counts,default=0)
    if k <= 1:
        assert absolute == 0
    w = walsh(tt,size)
    assert w[0] == mu and sum(x*x for x in w) == R
    fp = [0]*n
    H = 0
    for s,x in enumerate(w):
        if not x:
            continue
        H += x*x*logs(R,x*x)[1]
        while s:
            j = (s&-s).bit_length()-1
            fp[j] += x*x
            s &= s-1
    assert sum(fp) == I
    total_weight = 0
    for i,inf in enumerate(fp):
        assert inf == sum(occurrences[i])
        if not inf:
            assert charges[i] == 0
            continue
        m = len(occurrences[i])
        assert m <= counts[i]
        assert charges[i] <= inf*metric(m) <= inf*metric(counts[i])
        entropy = sum(x*logs(inf,x)[0] for x in occurrences[i])
        assert charges[i]*P <= entropy
        total_weight += inf*logs(counts[i])[0]
    assert sum(charges)*P <= total_weight
    if not I:
        assert V == L == H == 0
        return k
    # Use upper endpoints for H and lower endpoints for all right sides.
    M, A = L-V, I-V
    bound = R*eta(Q(R-V,R))+2*V*logbound(Q(I,V))+2*A*E0
    if M:
        bound += M*h(Q(A,M))
    assert Q(H,P) <= bound
    # A weaker closed form drops a negative term only after maximization.
    # Check the intermediate local expression before that maximization.
    r = Q(V,I)
    u = 1-r
    B0 = 2+Q(sum(charges),I)
    relaxed = r*E0+2*eta(r)+u*(logbound(B0)+3*E0)+eta(u)
    assert Q(H,I*P) <= relaxed
    assert M <= B0*I
    assert Q(H,I*P) <= closed_lower(B0)
    if k <= 4:
        assert I*CERTS[k-1][0]*P >= 100*H
    return k

def trees(indices,d):
    yield -1
    yield 1
    if d:
        for i in indices:
            rest = [j for j in indices if j != i]
            children = list(trees(rest,d-1))
            for g,h_ in product(children,repeat=2):
                yield (i,g,h_)

def random_tree(n,k,rng):
    left = [k]*n
    bias = rng.choice([1,4,8,16,24,28,31])
    stop = rng.choice([0,1,2,3,5])
    def rec(path):
        avail = [i for i in range(n) if left[i] and not path>>i&1]
        if not avail or (path and rng.randrange(16) < stop):
            return 1 if rng.randrange(32)<bias else -1
        i = rng.choice(avail)
        left[i] -= 1
        return (i,rec(path|1<<i),rec(path|1<<i))
    return rec(0)

def route(leaves, depth=0):
    # Splitting as evenly as possible also gives a two-level leaf profile.
    if len(leaves) == 1:
        return leaves[0]
    b = len(leaves)//2
    return (depth, route(leaves[:b],depth+1),route(leaves[b:],depth+1))

def unusual_cases():
    # Thresholds, parity, exact Hamming layers, tribes and address functions.
    for n in range(1,10):
        def symmetric(i,j,values):
            if i==n:
                return values[j]
            a,b = symmetric(i+1,j+1,values),symmetric(i+1,j,values)
            return a if a==b else (i,a,b)
        for t in range(n+1):
            for equal in (False,True):
                values = [1 if (i==t if equal else i>=t) else -1 for i in range(n+1)]
                yield symmetric(0,0,values),n
        yield symmetric(0,0,[(-1)**i for i in range(n+1)]),n
    for width,blocks in [(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(4,2),(5,2)]:
        rest = -1
        for b in reversed(range(blocks)):
            sub = 1
            for i in reversed(range(b*width,(b+1)*width)):
                sub = (i,sub,rest)
            rest = sub
        yield rest,width*blocks
    for m in range(1,4):
        yield route([(m+i,1,-1) for i in range(1<<m)]),m+(1<<m)
    # Mixtures of a common signal with unbalanced gates and sign reversals.
    # Every ordered pair/triple/quadruple of these gadgets is used.
    gadgets = [(2,1,-1),(2,-1,1),(3,(2,1,-1),-1),(2,1,(4,1,-1)),
               (4,(3,(2,1,-1),-1),-1),(2,(3,1,-1),(4,1,-1)),1,-1]
    for k in (2,3,4):
        for seq in product(gadgets,repeat=k):
            yield route(seq),5
    # Strongly asymmetric split with one live singleton and many weak ones.
    for t in range(1,7):
        sub = (6,1,-1)
        for i in range(t):
            sub = (7+i,sub,-1)
        for k in (3,4,5,8,16,32):
            yield (5,(6,1,-1),route([sub]*(k-1))),7+t

def run_tree_tests():
    hist = Counter(check_tree(t,3) for t in trees([0,1,2],3))
    assert sum(hist.values()) == 16430
    print("All reduced three-variable trees by read count:",dict(sorted(hist.items())))
    rng = Random(20261215)
    hist = Counter()
    for k in (1,2,3,4,8):
        for _ in range(2000):
            n = rng.randrange(4,9)
            got = check_tree(random_tree(n,k,rng),n)
            assert got <= k
            hist[got] += 1
    print("Random trees by actual read count:",dict(sorted(hist.items())))
    hst = Counter(check_tree(t,n) for t,n in unusual_cases())
    print("Structured adversarial trees:",sum(hst.values()))

def sparse_audit(T, essential=False):
    """Independent, recursive rational Fourier polynomials using integer masks."""
    occ = Counter()
    def visit(t,path):
        if type(t) is int:
            return {0:Q(t)}, Q(0), Q(0), Q(0)
        i,g,h_ = t
        r = 1<<i
        assert not path&r
        occ[i] += 1
        a,A,I,U = visit(g,path|r)
        b,B,J,V = visit(h_,path|r)
        if essential:
            assert a != b
        out = {}
        cov = Q(0)
        for mask in a.keys()|b.keys():
            x,y = a.get(mask,Q(0)),b.get(mask,Q(0))
            if x+y:
                out[mask] = (x+y)/2
            if x-y:
                out[mask|r] = (x-y)/2
            if mask:
                cov += x*y
        return (out,cov+(A+B)/2,
                (I+J+1-cov-a.get(0,0)*b.get(0,0))/2,abs(cov)+(U+V)/2)
    spec,C,I,A = visit(T,0)
    weights = Counter()
    for s,x in spec.items():
        while s:
            weights[(s&-s).bit_length()-1] += x*x
            s &= s-1
    assert sum(weights.values()) == I
    assert sum(x*x for x in spec.values()) == 1
    assert abs(C) <= A <= sum(v*metric(occ[i]) for i,v in weights.items())
    H = sum(eta(x*x,True) for x in spec.values())
    if occ and max(occ.values())<=4:
        assert H <= Q(CERTS[max(occ.values())-1][0],100)*I
    return max(occ.values(),default=0),C,I,1-spec.get(0,Q(0))**2,H

def distinct_route(parts,ids):
    if len(parts)==1:
        return parts[0]
    j = len(parts)//2
    return (next(ids),distinct_route(parts[:j],ids),distinct_route(parts[j:],ids))

def essential_family(k,t):
    ids = count(1)
    def end():
        rare = 1
        for _ in range(t):
            rare = (next(ids),rare,-1)
        return (0,1,rare)
    return distinct_route([end() for _ in range(k)],ids)

def extremal_checks():
    for k in range(1,66):
        n = (k-1).bit_length()
        T = route([(n,1,-1)]*k)
        assert check_tree(T,n+1)==k
        assert sparse_audit(T) == (k,D(k),1,1,0)
    for k,t in product([1,2,3,4,5,7,8,11],range(1,6)):
        p = Q(1,1<<t)
        r,C,I,V,_ = sparse_audit(essential_family(k,t),True)
        assert (r,C,I,V) == (k,(1-p)**2*D(k),1-p+t*p+p*(1-p)*D(k),1-p*p)
    for k in [3,9,37,1000,1<<30]:
        old = Q(-1)
        for t in range(2,81):
            p = Q(1,1<<t)
            ratio = (1-p)**2*D(k)/(1-p+t*p+p*(1-p)*D(k))
            assert old < ratio < D(k)
            old = ratio
    print("All-k equality and essential-query formulas passed")

def dyadic_tree(s,ids):
    if abs(s)==1:
        return int(s)
    sign = 1 if s >= 0 else -1
    return (next(ids),sign,dyadic_tree(2*s-sign,ids))

def read3_example(s,depth,ids):
    if not depth:
        f = dyadic_tree(s,ids)
        return distinct_route([f]*3,ids)
    f = dyadic_tree(s,ids)
    def fill(t):
        if type(t) is int:
            return read3_example((s+t)/2,depth-1,ids)
        return t[0],fill(t[1]),fill(t[2])
    return (next(ids),fill(f),(next(ids),f,f))

def variance_checks():
    for sign in (-1,1):
        assert sparse_audit(read3_example(sign*Q(3,4),0,count()))[2] == Q(3,4)
        assert sparse_audit(read3_example(sign*Q(1,4),0,count()))[2] == Q(5,4)
        assert sparse_audit(read3_example(sign*Q(1,2),1,count()))[2] == Q(189,128)
    c = Q(3,2)
    for depth in range(3):
        T = read3_example(Q(0),depth,count())
        k,C,I,V,H = sparse_audit(T)
        assert (k,C,V)==(3,c,1)
        if depth==2:
            assert C == Q(203,128) > logbound(3,True)
            assert I == Q(461,256)
            nodes = list(_ro_nodes(T))
            print("Read-3 direct check: Cov =",C,"Var =",V,"I =",I,"internal nodes",
                  len(nodes),"variables",len(set(nodes)),"H/I <=","%.4f" % float(H/I))
        c = 1+Q(3,8)*c
    # More biases and dyadic contraction factors in the amplification identity.
    for s,t in product([Q(i,8) for i in range(-8,9)],[Q(i,16) for i in range(17)]):
        V = 1-s*s
        outer = private = Q(0)
        for y in (-1,1):
            p = (1+s*y)/2
            z = s+t*(y-s)
            assert -1 <= z <= 1
            outer += p*(z-s)*(y-s)
            private += p*(1-z*z)
        assert outer == t*V and private == (1-t*t)*V
    assert 2**203 > 3**128
    assert Q(8,5) > logbound(3,True)
    for m in range(1,13):
        t = Q(1,2)
        b = (1-t*t)/2
        gain = Q(0)
        for j in range(21):
            assert gain == Q(8,5)*(1-b**j)
            gain = t+Q(1,2)+b*gain
        assert m*gain > logbound(3**m,True)
    # Golden ratio exceeds 8/5. Check finite approximants using integer bisection.
    for d in range(3,31):
        n = 1<<d
        l,r = 0,n
        while r>l+1:
            a = (l+r)//2
            if a*a+a*n < n*n:
                l = a
            else:
                r = a
        t = Q(l,n)
        assert t*t+t < 1 < (t+Q(1,n))**2+t+Q(1,n)
        x = (1+2*t)/(1+t*t)
        assert x*x-x <= 1 and x > logbound(3,True)
    print("Variance amplification and dyadic approximations passed")

RO_WITNESS = (
    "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"
    "RlGKUJhCFKQA+clHXvKY17z4L1PxpEw="
)

# ===========================================================================
# Read-once lower bound (Theorem 6.7): an explicit witness with H > 4.2491 I.
# ===========================================================================
# If the root of a read-once tree queries a fresh variable and its subtrees
# have disjoint variable sets, means a,b, entropies H*_a,H*_b (empty set
# excluded) and influences I_a,I_b, then (Lemma 6.6)
#   H* = (H*_a+H*_b)/2 + (1-a^2) + (1-b^2) + eta(((a-b)/2)^2),
#   I  = (I_a+I_b)/2 + (1-ab)/2,      H = H* + eta(mean^2).
# Means live on the grid (p-N)/N, p = 0..2N. A split rule q sends an interior
# index p to children p+q and p-q. The decision-list rule is min(p, 2N-p).
# The witness T_t(p) uses the embedded rule on its top t levels and decision
# lists below; every internal node queries a fresh variable.
RO_NB, RO_ROOT, RO_DEPTH = 11, 69, 256
RO_SHA256 = "386e9acf3d2ce1d9309aaec0fdedb5bc9d44220c12f6ba8cde61624fcf09e01b"
RO_TARGET = Q(42491, 10000)

def ro_rule():
    raw = zlib.decompress(base64.b64decode("".join(RO_WITNESS)))
    assert hashlib.sha256(raw).hexdigest() == RO_SHA256
    N = 1 << RO_NB
    vals = [int.from_bytes(raw[2*i:2*i+2], "little") for i in range(len(raw)//2)]
    assert len(vals) == 2*N-1
    return [0]+vals+[0]

def ro_gains(N, p, qq, hi=False):
    """(entropy gain, influence gain) in units 1/P. The entropy gain is
    rounded down, or up if hi. The influence gain is exact."""
    a, b = p+qq-N, p-qq-N
    assert -N <= b < a <= N
    exact = (2*N*N-a*a-b*b)*(P//(N*N))
    lo, up = logs(N, qq)
    ent = ceildiv(2*qq*qq*up, N*N) if hi else (2*qq*qq*lo)//(N*N)
    return exact+ent, (N*N-a*b)*(P//(2*N*N))

def ro_eta_mean(N, p, hi=False):
    """Bound in units 1/P for eta(((p-N)/N)^2)."""
    m = abs(p-N)
    if m in (0, N):
        return 0
    lo, up = logs(N, m)
    return ceildiv(2*m*m*up, N*N) if hi else (2*m*m*lo)//(N*N)

def ro_values(N, rule, T, hi=False):
    """Scaled exact values of T_T(p) for all p: lists ZH, ZI, size and the
    common scale, with H*(p) = ZH[p]/scale (rounded) and I(p) = ZI[p]/scale."""
    n = 2*N+1
    S0 = N.bit_length()
    memo = {0: (Q(0), Q(0), 0), 2*N: (Q(0), Q(0), 0)}
    def lst(p):
        if p not in memo:
            qq = min(p, 2*N-p)
            h1, i1, s1 = lst(p+qq)
            h2, i2, s2 = lst(p-qq)
            gH, gI = ro_gains(N, p, qq, hi)
            memo[p] = ((h1+h2)/2+Q(gH, P), (i1+i2)/2+Q(gI, P), 1+s1+s2)
        return memo[p]
    ZH, ZI, size = [0]*n, [0]*n, [0]*n
    for p in range(n):
        h1, i1, s1 = lst(p)
        zh, zi = h1*(P << S0), i1*(P << S0)
        assert zh.denominator == 1 and zi.denominator == 1
        ZH[p], ZI[p], size[p] = int(zh), int(zi), s1
    gains = [None]*n
    for p in range(1, 2*N):
        assert 1 <= rule[p] <= min(p, 2*N-p)
        gains[p] = ro_gains(N, p, rule[p], hi)
    for t in range(1, T+1):
        w = 1 << (t+S0)
        nH, nI, nS = ZH[:], ZI[:], size[:]
        for p in range(1, 2*N):
            qq = rule[p]
            gH, gI = gains[p]
            nH[p] = ZH[p+qq]+ZH[p-qq]+w*gH
            nI[p] = ZI[p+qq]+ZI[p-qq]+w*gI
            nS[p] = 1+size[p+qq]+size[p-qq]
        ZH, ZI, size = nH, nI, nS
    return ZH, ZI, size, P << (T+S0)

def ro_tree(N, rule, T, p, ids):
    """The explicit tree T_T(p) as nested tuples (small cases only)."""
    if p in (0, 2*N):
        return 1 if p else -1
    qq = rule[p] if T else min(p, 2*N-p)
    return (next(ids), ro_tree(N, rule, max(T-1, 0), p+qq, ids),
            ro_tree(N, rule, max(T-1, 0), p-qq, ids))

def readonce_witness():
    # Cross-check the recursion against explicit trees and their full
    # sparse Fourier expansions, for random split rules on a coarse grid.
    rng = Random(4249)
    for nb, T in ((2, 3), (3, 2), (3, 3), (4, 1)):
        N = 1 << nb
        for _ in range(12):
            rule = [0]+[rng.randint(1, min(p, 2*N-p)) for p in range(1, 2*N)]+[0]
            lo = ro_values(N, rule, T)
            up = ro_values(N, rule, T, True)
            for p in range(1, 2*N):
                tree = ro_tree(N, rule, T, p, count())
                k, _, I, V, Hhi = sparse_audit(tree)
                assert k == 1 and V == 1-Q(p-N, N)**2
                assert I == Q(lo[1][p], lo[3]) == Q(up[1][p], up[3])
                assert lo[2][p] == sum(1 for _ in _ro_nodes(tree))
                Hlo = Q(lo[0][p], lo[3])+Q(ro_eta_mean(N, p), P)
                Hup = Q(up[0][p], up[3])+Q(ro_eta_mean(N, p, True), P)
                assert Hlo <= Hhi and Hup-Hlo < Q(1, 1 << 40)
    # The witness itself: grid 2^-11, rule on the top 256 levels.
    N = 1 << RO_NB
    rule = ro_rule()
    ZH, ZI, size, scale = ro_values(N, rule, RO_DEPTH)
    p = RO_ROOT
    I = Q(ZI[p], scale)
    Hlo = Q(ZH[p], scale)+Q(ro_eta_mean(N, p), P)
    assert I > 0 and Hlo > RO_TARGET*I
    ratio = Hlo/I
    digits = int(ratio*10**7)
    assert Q(42491012, 10**7) <= ratio
    print("Read-once witness: mean", Q(p-N, N), "depth <=", RO_DEPTH+RO_NB+1,
          "internal nodes about 10^%d," % (len(str(size[p]))-1),
          "certified H/I >=", "%d.%07d" % (digits//10**7, digits % 10**7))
    print("  influence I =", "%.12f" % (ZI[p]/scale), "(exact dyadic, denominator 2^%d)"
          % (I.denominator.bit_length()-1))

def _ro_nodes(t):
    if type(t) is int:
        return
    yield t[0]
    yield from _ro_nodes(t[1])
    yield from _ro_nodes(t[2])

def overlap_check(t):
    if type(t) is int:
        return {0:Q(t)},Counter(),Q(0)
    i,g,h_ = t
    a,ca,ma = overlap_check(g)
    b,cb,mb = overlap_check(h_)
    c = ca+cb
    c[i] += 1
    spec = {}
    M = (ma+mb)/2
    for s in a.keys()|b.keys():
        x,y = a.get(s,Q(0)),b.get(s,Q(0))
        assert not (s>>i&1)
        if x+y:
            spec[s] = (x+y)/2
        if x-y:
            spec[s|(1<<i)] = (x-y)/2
        if s and x*y:
            M += (x*x+y*y)/2
    rhs = sum((max(c[i] for i in c if s>>i&1)-1)*x*x
              for s,x in spec.items() if s)
    assert M <= rhs
    k = max(c.values())
    if k<=4:
        centi,milli,_,_ = CERTS[k-1]
        V = 1-spec.get(0,Q(0))**2
        I = sum(s.bit_count()*x*x for s,x in spec.items())
        H = sum(eta(x*x,True) for x in spec.values())
        assert H <= Q(centi,100)*I-Q(milli,1000)*((k-1)*V-M)
    return spec,c,M

def biased_check(t,pr):
    n = len(pr)
    mass = []
    for x in range(1<<n):
        prob = Q(1)
        for j,p in enumerate(pr):
            prob *= p if x>>j&1 else 1-p
        mass.append(prob)
    def mean(a):
        return sum(w*x for w,x in zip(mass,a))
    def influences(a):
        return [4*p*(1-p)*sum(w for x,w in enumerate(mass) if a[x]!=a[x^(1<<i)])
                for i,p in enumerate(pr)]
    def walk(t,seen):
        if type(t) is int:
            return [t]*len(mass),[0]*n,[Q(0)]*n,Q(0)
        i,g,h_ = t
        assert i not in seen
        a,ca,ia,A = walk(g,seen|{i})
        b,cb,ib,B0 = walk(h_,seen|{i})
        cov = abs(mean([x*y for x,y in zip(a,b)])-mean(a)*mean(b))
        assert cov <= sum(map(min,ia,ib))
        p = pr[i]
        val = [x if j>>i&1 else y for j,(x,y) in enumerate(zip(a,b))]
        iv = influences(val)
        for j in range(n):
            if j != i:
                assert iv[j] == p*ia[j]+(1-p)*ib[j]
        c = [x+y for x,y in zip(ca,cb)]
        c[i] += 1
        return val,c,iv,cov*h(p,True)+p*A+(1-p)*B0
    _,c,iv,A = walk(t,set())
    # Certify in the strict direction, including when both sides vanish.
    assert A <= sum(v*logbound(a) for a,v in zip(c,iv) if a)

def extensions():
    # Two-literal AND and the impossibility of a negative correction.
    assert sparse_audit((0,(1,1,-1),-1))[:4] == (1,0,1,Q(3,4))
    # Unfolded DAG and DNF (x0 AND x1) OR (x2 AND x3).
    q = (2,(3,1,-1),-1)
    T = (0,(1,1,q),q)
    assert sparse_audit(T)[1] == Q(3,8)
    assert check_tree(T,4)==2
    # Distinct parity labels at nodes, with a linear dependence across paths.
    vals = [(x, x*y if y==1 else 1) for x,y in product((-1,1),repeat=2)]
    assert Q(sum(x*y for x,y in vals),4)==Q(1,2) and sum(x for x,_ in vals)==0
    # Global change of parity basis, rows x0*x1, x1*x2, x2.
    for f in range(256):
        def linear(x):
            return ((x^(x>>1))&3)|(x&4)
        g = sum(((f>>linear(x))&1)<<x for x in range(8))
        wf,wg = walsh(f,8),walsh(g,8)
        for s in range(8):
            assert wf[s] == wg[((s^(s<<1))&7)]
    rng = Random(8801)
    for j in range(160):
        pr = [rng.choice([Q(1,8),Q(1,3),Q(1,2),Q(3,4),Q(15,16)]) for _ in range(4)]
        biased_check(random_tree(4,4,rng),pr)
    for t in trees([0,1,2],3):
        overlap_check(t)
    for _ in range(600):
        overlap_check(random_tree(7,rng.randrange(1,8),rng))
    print("Overlap, product-measure, parity, DAG and DNF checks passed")

if __name__ == "__main__":
    scalar_checks()
    for k in range(1,5):
        certify_potential(k)
    discrete_checks()
    extremal_checks()
    variance_checks()
    extensions()
    run_tree_tests()
    readonce_witness()
    print("All checks passed. Peak RSS (Linux KiB):",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
