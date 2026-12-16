#!/usr/bin/env python3
"""Deterministic finite certificates for EGZ_BELOW4_RESULTS.md. Python 3.9+ on Linux."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement, permutations
from math import comb, factorial, prod

P = (2, 3, 5, 7, 11, 13, 17, 19, 23)
seed = 20261216


def pick(n):
    global seed
    seed = (6364136223846793005 * seed + 1442695040888963407) % (1 << 64)
    return (seed * n) >> 64


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def points(mod):
    return product(*(range(q) for q in mod))


def add(a, b, mod, sign=1):
    return tuple((x + sign*y) % q for x, y, q in zip(a, b, mod))


def scale(w, a, mod):
    return tuple(w*x % q for x, q in zip(a, mod))


def S(mod):
    return sum(q-1 for q in mod)


@lru_cache(None)
def layers(mod):
    if not mod:
        return (1,)
    q = mod[-1]
    old = layers(mod[:-1])
    out = []
    v = 0
    for j in range(len(old)+q-1):
        if j < len(old):
            v += old[j]
        if j >= q:
            v -= old[j-q]
        out.append(v)
    return tuple(out)


def M(mod, D):
    return sum(layers(mod)[:max(0, D+1)])


def ie(q, n, D):
    return sum((-1)**i * comb(n, i)*comb(n+D-q*i, n)
               for i in range(min(n, D//q)+1))


def base_count(p, n, length=None):
    return M((p,)*n, n*(p-1)//(length or p))


def cap_data(p, n):
    mod = (p,)*n
    D, rem = divmod(S(mod), p)
    theta = p-1-rem
    R = D-theta
    b, c = M(mod, D), M(mod, R)
    h = min(c, M(mod, R+1)//(theta+2))
    return b+c, min(2*b-int(p>2 and n>=2), b+(c+(p-2)*h)//(p-1))


def pack(mod, k, d):
    bag = [i for i, q in enumerate(mod) for _ in range(q-1)]
    check(k*d <= len(bag), mod, k, d)
    parts = [bag[j*d:(j+1)*d] for j in range(k)]
    return [tuple(x.count(i) for i in range(len(mod))) for x in parts]


def total(a, mod):
    return tuple(sum(col) % q for col, q in zip(zip(*a), mod))


def cutoff_tests():
    table = []
    for n in range(1, 13):
        row = [n, comb(2*n, n), 9 if n == 3 else comb(2*n-1, n)+1]
        for p in P:
            b = base_count(p, n)
            row.append(2*b)
            check((2*b == row[1]) == (n <= p), row)
            if n >= 3:
                check((2*b < row[2]) == (n > p), row)
        check(sorted(row[3:]) == row[3:], row)
        table.append(row)
    print("n Oct Nov(3 uses 9) and coefficients for", P)
    for row in table:
        print(*row)
    for p in P:
        for n in range(1, 2*p+5):
            mod = (p,)*n
            a = layers(mod)
            D = S(mod)//p
            b = M(mod, D)
            q, r = divmod(n, p)
            check(D+1 == n-q+(r == 0) and p*(D+1)-S(mod) == (r or p), p, n)
            check(a == a[::-1] and sum(a) == p**n, p, n)
            for d in {D-1, D, D+1, 0, S(mod), S(mod)//2}:
                check(M(mod, d) == ie(p, n, d), p, n, d)
            check(p*D <= S(mod) < p*(D+1), 'cut', p, n)
            v = pack(mod, p, D)
            check(all(sum(x) == D for x in v) and max(map(sum, zip(*v))) < p, v)
            if r == 0:
                check(all(sum(c) == p-1 for c in zip(*v)), 'socle')
            H = comb(2*n-1, n)
            check(b == H if n <= p else 2*b <= 2*comb(2*n-2, n) < H, p, n)
            if p == 2:
                check(2*b == 2**n + (comb(n,n//2) if n%2 == 0 else 0), n)
            if n <= 12:
                for L in (p, 2*p, p*p, p**3):
                    d = S(mod)//L
                    check(L*d <= S(mod) < L*(d+1) and M(mod,d) == ie(p,n,d), mod, L)
                    if d:
                        check(max(map(sum, zip(*pack(mod,L,d)))) < p, mod, L)
    check(base_count(5,6) == 210 and base_count(5,20) == 5658145570
          and comb(39,20) == 68923264410, 'sample counts')
    check([cap_data(3,n)[1] for n in range(1,13)] ==
          [2,4,11,29,70,191,546,1293,3561,10272,24594,67980], 'cap table')
    print("Petrov and product-code bounds for p=3", [cap_data(3,n) for n in range(1,13)])


# Exact scaled comparisons. All polynomial evaluations use integers.
def homogeneous(q, L, a, b):
    # N(a/b)*b^(q-1), derivative sign polynomial times b^(q-1)
    v = w = 0
    scale = 1
    for j in reversed(range(q)):
        v = v*a+scale
        w = w*a+(L*j-(q-1))*scale
        scale *= b
    return v, w


def floor_root_ratio(A, B, k, limit):
    lo, hi = 0, limit+1
    while hi-lo > 1:
        x = (lo+hi)//2
        if B*x**k <= A:
            lo = x
        else:
            hi = x
    check(B*lo**k <= A < B*hi**k, 'root')
    return lo


UNIT = 10**9


@lru_cache(None)
def bracket(q, L):
    if q < 2 or L < 2:
        raise ValueError((q,L))
    if L == 2:
        return q*UNIT, q*UNIT
    den = 1 << 60
    a, b = 0, den
    while b-a > 1:
        t = (a+b)//2
        if homogeneous(q,L,t,den)[1] <= 0:
            a = t
        else:
            b = t
    va, wa = homogeneous(q,L,a,den)
    vb, wb = homogeneous(q,L,b,den)
    check(wa <= 0 < wb and a > 0, q,L)
    # Round N outwards first to keep powers small.
    z = 10**16
    v = den**(q-1)
    lo = va*z//v
    hi = vb*z//v+1
    B = z**L*b**(q-1)
    low = (lo*UNIT)**L*v
    high = (hi*UNIT)**L*v
    x = floor_root_ratio(low, B, L, q*UNIT)
    if x**L*B == low:
        x -= 1
    y = floor_root_ratio(high, B, L, q*UNIT)+1
    check(B*x**L < low <= high < B*y**L and y-x <= 2, q,L,x,y)
    return x,y


def dec(x):
    return f"{x//UNIT}.{x%UNIT:09d}"


def types(n, p):
    if p == 1:
        yield (n,)
    else:
        for j in range(n+1):
            for tail in types(n-j, p-1):
                yield (j,)+tail


def type_test(k):
    n, p = sum(k), len(k)
    val = factorial(n)//prod(factorial(x) for x in k)
    check(val*prod(x**x for x in k)*comb(n+p-1,p-1) >= n**n, k)


def gamma_tests():
    # The candidate's printed open intervals, in millionths.
    digits = [(2755104,2755104,2874945,2874947),
              (3371186,4461577,4105597,4105599),
              (3585682,6156204,5009967,5009969),
              (3746519,9533685,6419634,6419636),
              (3786205,11219907,7015744,7015746),
              (3836747,14590117,8076180,8076183),
              (3853957,16274551,8557171,8557173),
              (3879376,19642636,9445932,9445935)]
    for p in P:
        l,u = bracket(p,p)
        L,H = F(l,UNIT), F(u,UNIT)
        h = sum(F(1,2)**i for i in range(p))
        half = h**p * 2**(p-1)
        check(half == F(4**p,2)*(1-F(1,2**p))**p < 4**p, p)
        check(4**(p-1)*(1-F(3,4)**p)**p < L**p <= H**p < half, p)
        for i in range(1,41):
            t = F(i,40)
            N = sum(t**j for j in range(p))
            f = F(N**p,t**(p-1))
            if 4*t <= 1:
                check(f >= 4**(p-1), p,t)
            elif 4*t <= 3:
                check(4*t*(1-t) <= 1 and f == t*F(1-t**p,t*(1-t))**p, p,t)
            else:
                check(f >= (4*(1-F(3,4)**p))**p, p,t)
        if p > 2:
            a,b,c,d = digits[P.index(p)-1]
            z,w = bracket(p,3)
            check(a*1000 <= l < u <= (a+1)*1000 and b*1000 <= z < w <= (b+1)*1000
                  and (c*1000)**2 < p*l*UNIT < p*u*UNIT < (d*1000)**2, p)
            if p >= 5:
                check(u < 4*UNIT < c*1000 < d*1000 < z, p)
        print("q =",p,"Gamma intervals (L, lower, upper)")
        for length in sorted({p, 2*p, 3*p, p*p, 2*p*p}):
            x,y = bracket(p,length)
            if length > p:
                check(y < l, p,length)
            print(length,dec(x),dec(y))
            for n in range(1,13):
                m = base_count(p,n,length)
                check(m*UNIT**n <= y**n, 'finite n',p,length,n)
                check(m**length*2**((p-1)*n*(length-1)) <= (2**p-1)**(n*length),
                      'half',p,length,n)
        for n in (1,2,7,12,100,1000):
            t = F(1,1) if p == 2 else F(1,2)
            v = [t**i for i in range(p)]
            mu = [F(n*a,sum(v)) for a in v]
            k = [int(a) for a in mu]
            k[0] += n-sum(k)
            delta = k[0]-mu[0]
            check(mu[0] >= F(n,p) and 0 <= delta < p-1
                  and delta+F(delta**2,mu[0]) < p+F(p**3,n), 'rounding',p,n)
            check(0 <= sum(i*(v-j) for i,(v,j) in enumerate(zip(mu,k))) < p*(p-1)//2, p,n)
            type_test(k)
        # Certify floors for the true tilted law by interval evaluation.
        if p > 2:
            a,b = 0,1 << 64
            den = b
            while b-a>1:
                mid = (a+b)//2
                if homogeneous(p,p,mid,den)[1] < 0:
                    a = mid
                else:
                    b = mid
            va = homogeneous(p,p,a,den)[0]
            vb = homogeneous(p,p,b,den)[0]
            for n in range(1,13):
                k = [0]
                for i in range(1,p):
                    scale = n*den**(p-1-i)
                    x,y = scale*a**i//vb,scale*b**i//va
                    check(x == y,'tilt',n,p,i)
                    k.append(x)
                k[0] = n-sum(k)
                check(sum(j*i for i,j in enumerate(k)) <= n*(p-1)//p and
                      0 <= F(k[0])-F(n*den**(p-1),va) <=
                      F(k[0])-F(n*den**(p-1),vb) < p-1,'true type')
                type_test(k)
    for p in (2,3,5,7):
        for n in range(1,8):
            for k in types(n,p):
                type_test(k)
    t = F(29,60)
    check(F(sum(t**j for j in range(5))**5,t**4) ==
          F(8688119476313672307488548269465875101,19953174364553871360000000000000000)
          < F(33712,10000)**5, 'test point')
    for q in (4,8,9,16,25,27,49):
        for L in (q,2*q,q*q):
            x,y = bracket(q,L)
            check(UNIT < x < y < 4*UNIT and all(base_count(q,n,L)*UNIT**n <= y**n
                  for n in range(1,13)),q,L)
    print("Exact rational and type certificates passed")


def pp_part(x,p):
    if x < 1:
        raise ValueError(x)
    q = 1
    while x % p == 0:
        q *= p
        x //= p
    return q


def lucas(a,b,p):
    s = 1
    while b:
        s = s*comb(a%p,b%p)%p
        a //= p
        b //= p
    return s


def cancellation_tests():
    for p in P:
        for k in sorted({1,2,3,4,5,6,p,p+1,2*p,p*p}):
            L = k*p
            Q = pp_part(L,p)
            for gap in {p-1,Q-1,L-1,0,1,2,2*p-1}:
                ids = list(range(L+1))
                coeff = [lucas(L+gap-j,gap,p) for j in ids]
                for j,v in zip(ids,coeff):
                    if L < 250 or j in {1,Q}:
                        check(v == comb(L+gap-j,gap)%p, p,L,gap,j)
                    if gap in (p-1,Q-1):
                        check(v == (j%(gap+1) == 0), 'survivor', p,L,gap,j)
                if coeff[0]:
                    check(coeff[ids.index(Q)], 'unavoidable', p,L,gap)
                    if Q == L and gap < L-1:
                        check(lucas(gap+pp_part(gap+1,p),gap,p), 'minimal',p,L,gap)
                if gap == L-1:
                    check((coeff[0] == 1 and not any(coeff[1:-1])) == (L == Q),p,L)
        for L in range(p, min(5*p,60)+1,p):
            for gap in range(2*L):
                vals = [comb(L+gap-j,gap)%p for j in range(L+1)]
                clean = bool(vals[0]) and not any(vals[1:-1])
                check(clean == (pp_part(L,p) == L and gap%L == L-1
                                and (gap//L+1)%p != 0), p,L,gap)
    print("Lucas and cancellation tests passed")


def plus(f,g,p,c=1):
    out = f.copy()
    for x,v in g.items():
        t = (out.get(x,0)+c*v)%p
        if t:
            out[x] = t
        else:
            out.pop(x,None)
    return out


def mul(f,g,mod,p,group=False):
    out = {}
    for a,v in f.items():
        for b,w in g.items():
            if group:
                x = add(a,b,mod)
            else:
                x = tuple(i+j for i,j in zip(a,b))
                if any(i >= q for i,q in zip(x,mod)):
                    continue
            out[x] = (out.get(x,0)+v*w)%p
    return {x:v for x,v in out.items() if v}


def elem(fs,k,mod,p,group=False):
    dp = [{(0,)*len(mod):1}]+[{} for _ in range(k)]
    for i,f in enumerate(fs):
        for r in range(min(i+1,k),0,-1):
            dp[r] = plus(dp[r], mul(dp[r-1],f,mod,p,group),p)
    return dp[k]


def moment(a,x):
    return prod(comb(i,j) for i,j in zip(a,x))


def expand(a,p):
    return {x:c for x in points(tuple(i+1 for i in a)) if (c := moment(a,x)%p)}


def coeff0(f,p):
    return sum((-1)**sum(x)*c for x,c in f.items())%p


def ring_tests():
    # One-coordinate tensor factors, full multiplication table via cyclic generator.
    for p in P:
        x = {(0,):1}
        for a in range(p):
            check(expand((a,),p) == x, p,a)
            for k in range(p):
                check(prod(a-i for i in range(k))*pow(factorial(k),-1,p)%p ==
                      x.get((k,),0), p,a,k)
            x = mul(x,{(0,):1,(1,):1},(p,),p)
        check(x == {(0,):1},p)
    for p,mod,L in ([(p,(p,),p) for p in P]+
                    [(2,(2,)*4,2),(3,(3,)*3,3),(5,(5,)*2,5),(2,(2,4),4),
                     (3,(3,9),9),(2,(2,2,2),4),(3,(3,3),6)]):
        A = list(points(mod))
        z = A[0]
        one = {z:1}
        Q = pp_part(L,p)
        d = S(mod)//Q+1
        X = {a:expand(a,p) for a in A}
        for a in A:
            check(coeff0(X[a],p) == (a == z) and X[a][a] == 1, p,a)
            for b in A:
                check(mul(X[a],X[b],mod,p) == X[add(a,b,mod)],p,a,b)
        # Compute ideal powers by actual monomial multiplication.
        cur = {z}
        for i in range(S(mod)+2):
            check(cur == {a for a in A if sum(a)==i}, mod,i)
            cur = {a[:j]+(a[j]+1,)+a[j+1:] for a in cur
                   for j,q in enumerate(mod) if a[j]+1 < q}
        for trial in range(3):
            xs = [A[pick(len(A))] for _ in range(Q)]
            if trial == 1:
                xs[-1] = scale(-1,total(xs[:-1],mod),mod)
            fs = [X[a] for a in xs] if trial < 2 else [
                {a:v for a in A if (v := pick(p))} for _ in range(Q)]
            suffix = [None]*Q+[one]
            for j in reversed(range(Q)):
                suffix[j] = mul(fs[j],suffix[j+1],mod,p)
            pref = one
            val = 0
            for j,f in enumerate(fs):
                other = mul(pref,suffix[j+1],mod,p)
                for a,c in f.items():
                    if sum(a) < d:
                        val += c*coeff0(mul({a:1},other,mod,p),p)
                pref = mul(pref,{a:v for a,v in f.items() if sum(a)>=d},mod,p)
            check(not pref and val%p == coeff0(suffix[0],p), 'slices',p,mod,trial)
            if trial < 2:
                check(suffix[0] == X[total(xs,mod)], 'basis slices')
        u = X[A[-1]]
        fs = [plus(u,{a:v for a in A if sum(a)>=d and (v := pick(p))},p)
              for _ in range(L+Q-1)]
        check(elem(fs,L,mod,p) == one, 'e',p,mod,L)
    for p in P:
        # Incorrect L-cutoff for L=2p in odd characteristic, L=6 in binary.
        L = p*(2 if p>2 else 3)
        n = 2
        mod = (p,)*n
        check(S(mod)//L == 0 and p <= S(mod), 'failure parameters')
        one = {(0,0):1}
        ys = [{x:1} for x in pack(mod,p,1)]
        fs = [plus(one,y,p) for y in ys]+[one]*(L-1)
        check(elem(fs,L,mod,p) != one, 'failed naive cutoff',p)
        # Top-layer error really can cancel the desired coefficient.
        mod = (p,)*p
        D = p-1
        a = tuple([p-1]*p)
        check(tuple(map(sum,zip(*pack(mod,p,D)))) == a and
              coeff0({(0,)*p:1,a:(-1)**(sum(a)+1)},p)==0, 'socle',p)
    print("Ring, slice, elementary symmetric and failure witnesses passed")


# Incremental row reduction with optional change-of-basis matrix.
def axpy(row,f,other,p):
    if f:
        for i,v in enumerate(other):
            row[i] = (row[i]-f*v)%p


def basis(rows,p,trace=False):
    E = {}
    for i,row in enumerate(rows):
        v = list(row)
        t = [int(i==j) for j in range(len(rows))] if trace else []
        for j,(r,u) in E.items():
            a = v[j]
            axpy(v,a,r,p)
            axpy(t,a,u,p)
        j = next((h for h,w in enumerate(v) if w),None)
        if j is not None:
            c = pow(v[j],-1,p)
            E[j] = ([w*c%p for w in v],[w*c%p for w in t])
    return E


def solve(rows,target,p):
    E = basis(rows,p,True)
    check(len(E) == len(rows),'basis')
    out = [0]*len(rows)
    v = list(target)
    for j,(r,u) in E.items():
        a = v[j]
        axpy(v,a,r,p)
        axpy(out,-a,u,p)
    check(not any(v) and sum(out)%p == 1,'affine',rows,target)
    return out


def peel(rows,indices,p):
    piv = {}
    B = []
    rest = []
    for i in indices:
        v = list(rows[i])
        for j,r in piv.items():
            axpy(v,v[j],r,p)
        j = next((h for h,w in enumerate(v) if w),None)
        if j is None:
            rest.append(i)
        else:
            B.append(i)
            c = pow(v[j],-1,p)
            piv[j] = [w*c%p for w in v]
    check(B and len(B) <= len(rows[0]), 'peel')
    return B,rest


def weights(p,W):
    if len(set(W)) != len(W) or not W or any(w%p == 0 for w in W):
        raise ValueError(W)
    return {w:prod(-v*pow(w-v,-1,p) for v in W if v!=w)%p for w in W}


def profile(mod,Q,mode):
    D,rem = divmod(S(mod),Q)
    theta = Q-1-rem
    low = [a for a in points(mod) if sum(a) <= D]
    full = [tuple(low)]*(2*Q-2)
    if mode == 'plain' or not D:
        return full
    if mode == 'split':
        return full[:2*Q-2-theta]+[tuple(a for a in low if sum(a)<D)]*theta
    if isinstance(mode,tuple):
        # t free boundary layers, all other blocks use the same coordinate subset
        k,t = mode
        check(0<=t<=theta and 1<=k<=len(mod),'profile')
        cut = S(mod[:k])//(theta+1-t)+1
        strict = tuple(a for a in low if sum(a)<D or sum(a[:k])<cut)
        return [strict]*(2*Q-2-t)+[tuple(a for a in low if sum(a)<D)]*t
    if mode == 'prune':
        cut = (mod[0]-1)//(theta+1)+1
        return [tuple(a for a in low if sum(a)<D or a[0]<cut)]*(2*Q-2)
    if mode == 'reverse' and rem == 0:
        return [tuple(a for a in low if sum(a)<D or a[0]>0)]*(2*Q-2)
    raise ValueError(mode)


def logmoment(a,x,p):
    return prod(pow(i,j,p)*pow(factorial(j),-1,p) for i,j in zip(a,x))%p


def setup(mod,p,L,mode,W):
    Q = pp_part(L,p)
    check(L%max(mod)==0 and Q >= max(mod), mod,L)
    C = weights(p,W)
    shapes = profile(mod,Q,mode)
    if W != (1,):
        check(max(mod)==p, 'log domain')
        shapes = [tuple(x for x in shape if sum(c*pow(w,sum(x),p) for w,c in C.items())%p)
                  for shape in shapes]
    return Q,C,shapes


def need(mod,p,L,mode='plain',W=(1,)):
    Q,_,shapes = setup(mod,p,L,mode,W)
    return sum(map(len,shapes))+1+L-Q


def recover(terms,L,mod,p):
    # Store every prefix coefficient, then backtrack through nonzero summands.
    z = (0,)*len(mod)
    dp = [[{z:1}]+[{} for _ in range(L)]]
    for block in terms:
        f = {}
        for i,w,x,c in block:
            f = plus(f,{x:c},p)
        old = dp[-1]
        new = [old[0]]
        for j in range(1,L+1):
            new.append(plus(old[j],mul(old[j-1],f,mod,p,True),p))
        dp.append(new)
    check(dp[-1][L] == {z:1}, 'full group identity',mod,L)
    x,j = z,L
    ans = []
    for r in reversed(range(len(terms))):
        if dp[r][j].get(x,0):
            continue
        for i,w,a,c in terms[r]:
            y = add(x,a,mod,-1)
            if c and j and dp[r][j-1].get(y,0):
                ans.append((i,w))
                j,x = j-1,y
                break
        else:
            raise ArithmeticError('backtrack')
    check(j==0 and x==z, 'terminal')
    return ans


def validate(seq,ans,L,mod,W=(1,)):
    check(len(ans) == len(set(i for i,_ in ans)) == L and
          all(0<=i<len(seq) and w in W for i,w in ans) and
          total([scale(w,seq[i],mod) for i,w in ans],mod) == (0,)*len(mod),
          'bad witness', mod,ans)


def extract(seq,mod,p,L,mode='plain',W=(1,)):
    Q,C,shapes = setup(mod,p,L,mode,W)
    if L>Q:
        # Each ordinary Q-block consumes Q positions. Extract the
        # first Q from the full list and repeat while the guarantee remains.
        left = list(range(len(seq)))
        ans = []
        for _ in range(L//Q):
            sub = extract([seq[i] for i in left],mod,p,Q,mode,W)
            used = {i for i,w in sub}
            ans.extend((left[i],w) for i,w in sub)
            left = [i for j,i in enumerate(left) if j not in used]
        validate(seq,ans,L,mod,W)
        return ans
    check(len(seq) >= 1+sum(map(len,shapes)), 'budget')
    rest = list(range(len(seq)))
    blocks = []
    cache = {}
    for shape in shapes:
        if shape not in cache:
            rows = [[(moment(a,x)%p if W==(1,) else logmoment(a,x,p))
                     for x in shape] for a in seq]
            check(all(r[0]==1 for r in rows), 'constant')
            cache[shape] = rows
        rows = cache[shape]
        B,rest = peel(rows,rest,p)
        check(rest and len(basis([rows[i] for i in B+rest],p))==len(B),'nested')
        blocks.append((B,rows,shape))
    star = rest[0]
    terms = []
    for B,rows,shape in blocks:
        lamb = solve([rows[i] for i in B],rows[star],p)
        t = [(i,w,scale(w,seq[i],mod),c*v%p)
             for i,c in zip(B,lamb) if c for w,v in C.items()]
        for x in shape:
            f = (lambda a: moment(a,x)) if W==(1,) else (lambda a:logmoment(a,x,p))
            check(sum(c*f(a) for i,w,a,c in t)%p ==
                  sum(c*f(scale(w,seq[star],mod)) for w,c in C.items())%p,'match')
        terms.append(t)
    terms.append([(star,w,scale(w,seq[star],mod),v) for w,v in C.items()])
    ans = recover(terms,L,mod,p)
    validate(seq,ans,L,mod,W)
    return ans


def rowspace(rows,p):
    return [v for v,t in basis(rows,p).values()]


def orthogonal(rows,p,width):
    E = basis(rows,p)
    dual = []
    for j in range(width):
        if j in E:
            continue
        v = [int(i==j) for i in range(width)]
        for col,(r,t) in reversed(list(E.items())):
            v[col] = -sum(a*b for a,b in zip(v,r))%p
        check(all(sum(a*b for a,b in zip(v,r))%p == 0 for r in rows), 'dual')
        dual.append(v)
    return dual


def schur(A,B,p):
    return rowspace([[a*b%p for a,b in zip(x,y)] for x in A for y in B],p)


def components(U,p):
    # Connected components of the fundamental circuits in systematic form.
    piv = list(basis(U,p))
    V = [x[:] for x in rowspace(U,p)]
    for i in reversed(range(len(V))):
        for j in range(i):
            axpy(V[j],V[j][piv[i]],V[i],p)
    groups = []
    for row in V:
        b = {i for i,a in enumerate(row) if a}
        merged = [g for g in groups if g & b]
        groups = [g for g in groups if not (g & b)] + [b.union(*merged)]
    for b in groups:
        for x in U:
            check(len(basis(U+[[a if i in b else 0 for i,a in enumerate(x)]],p))==len(U),
                  'projection',p,b)
    return groups


def is_hollow(A,p):
    mod = (p,)*len(A[0])
    for ids in combinations_with_replacement(range(len(A)),p):
        if ids[0] != ids[-1] and not any(total([A[i] for i in ids],mod)):
            return False
    return True


def code_check(A,p):
    n = len(A[0])
    mod = (p,)*n
    D,rem = divmod(S(mod),p)
    theta = p-1-rem
    R = D-theta
    def code(d):
        return rowspace([[moment(a,x)%p for a in A] for x in points(mod) if sum(x)<=d],p)
    K = orthogonal(code(D),p,len(A))
    U = K
    if not K:
        return
    prev = 1
    for _ in range(p-2):
        V = schur(U,K,p)
        h = len(components(V,p))
        check(h >= prev and len(V) >= len(U)+len(K)-h,'Kneser',p)
        prev = h
        U = V
    pieces = components(U,p)
    c = code(R)
    check(len(basis(c+U,p))==len(c),'Petrov',p)
    check(len(U)>=(p-1)*len(K)-(p-2)*len(pieces), 'power')
    for J in pieces:
        check(len(basis([[1]+list(A[i]) for i in J],p))>=theta+2, 'piece rank')
    check((theta+2)*len(pieces)<=len(schur(U,code(1),p))<=M(mod,R+1),'stabilizer')
    check(len(A)<=cap_data(p,n)[1], 'hollow bound')


def tiny_caps():
    # A hypothetical cap of exactly m points has these parallel-class counts.
    for n,m,limit in [(2,5,2),(3,10,4),(4,21,9)]:
        dirs = (3**n-1)//2
        pairs = comb(m,2)*(3**(n-1)-1)//2
        patterns = [a for a in combinations_with_replacement(range(limit+1),3)
                    if sum(a)==m]
        if n<4:
            check(dirs*max(sum(comb(x,2) for x in a) for a in patterns)<pairs,'secants')
        else:
            triples = comb(m,3)*(3**(n-2)-1)//2
            s0 = 3*dirs
            s1 = m*dirs
            s2 = 2*pairs+s1
            s3 = 6*triples+6*pairs+s1
            t2 = s2-14*s1+49*s0
            t3 = s3-21*s2+147*s1-343*s0
            check((t2,t3)==(420,-840) and t3+2*t2==0 and t2%24 != 0,'moments')
            for a in patterns:
                v = [x-7 for x in a]
                q = sum(x*x for x in v)
                e = sum(x**3 for x in v)+2*q
                check(e>=0 and (e!=0 or q%24==0),a)
    for n in range(1,5):
        mod = (3,)*n
        x = [(a,b,(a*a+b*b)%3) for a,b in points((3,3))]
        A = (list(points((2,)*n)) if n<=2 else x if n==3 else
             [(a,b,c,d) for a,b,c,d in points(mod) if any((a,b,c,d))
              and (a*a+b*b+c*c-d*d)%3==0])
        check(len(A)==(2,4,9,20)[n-1] and is_hollow(A,3),'cap lower',n)
        check(not brute(A+A,mod,3)[3],'cap doubles')
        short = [add(a,A[0],mod,-1) for a in A[1:]]*2
        check(not any(brute(short,mod,3)[1:]),'eta sharp',n)
    print("Hyperplane moment certificates and sharp ternary witnesses passed")


def hollow_tests():
    for mask in range(1,1<<9):
        A = [a for i,a in enumerate(points((3,3))) if mask>>i & 1]
        cap = all(any(total(xs,(3,3))) for xs in combinations(A,3))
        check(is_hollow(A,3)==cap,'cap equivalence')
        if cap:
            check(len(A)<=4 and all(any(total(xs,(3,3))) for xs in combinations(A+A,3)),
                  'copies')
            code_check(A,3)
    check(not is_hollow([(0,),(1,),(2,)],5),'distinct is weaker')
    for p,n in [(3,1),(3,2),(3,3),(3,4),(5,2),(5,3),(7,2)]:
        A = list(points((2,)*n))
        check(is_hollow(A,p),'cube')
        code_check(A,p)
    # Elliptic quadric and subcaps in F_3^4, plus a cap in F_3^5.
    quad = [(x,y,z,t) for x,y,z,t in points((3,)*4)
            if (x*x+y*y+z*z-t*t)%3 == 0 and any((x,y,z,t))]
    check(len(quad)==20 and is_hollow(quad,3),'quadric')
    for i in range(14,21):
        code_check(quad[:i],3)
    parab = [(x,y,(x*x+y*y)%3) for x,y in points((3,3))]
    A = [x+y for x in parab for y in points((2,2))]
    check(is_hollow(A,3),'product')
    code_check(A,3)
    for p in (2,3,5,7):
        for m in range(2,13):
            randcode = lambda: rowspace([[1]*m]+[[pick(p) for _ in range(m)]
                                                 for _ in range(pick(m))],p)
            for _ in range(5):
                A,B = randcode(), randcode()
                U = schur(A,B,p)
                h = len(components(U,p))
                stab = orthogonal(schur(U,orthogonal(U,p,m),p),p,m)
                check(h==len(stab) and len(U)>=len(A)+len(B)-h,'code test')
    print("Hollow sets, copies, duals, product codes and component tests passed")


def weight_tests():
    for p in P:
        for h in range(1,p):
            W = tuple(range(1,h+1))
            C = weights(p,W)
            check(sum(C.values())%p==1 and
                  all(sum(c*w**j for w,c in C.items())%p==0 for j in range(1,h)),
                  'Vandermonde', p,h)
            if (p-1)%h == 0:
                H = [w for w in range(1,p) if pow(w,h,p)==1]
                check(len(H)==h and all(c*h%p==1 for c in weights(p,H).values()), p,h)
                for j in range(2*p+1):
                    check(sum(pow(w,j,p) for w in H)%p == (h if j%h==0 else 0),p,h,j)
                for n in range(1,13):
                    D = n*(p-1)//p
                    check(sum(layers((p,)*n)[:D+1:h]) <= base_count(p,n), n,h)
        # Truncated single-variable log in the T basis.
        log = {(i,):(-1)**(i-1)*pow(i,-1,p)%p for i in range(1,p)}
        powers = [{(0,):1}]
        for i in range(1,p+1):
            powers.append(mul(powers[-1],log,(p,),p))
        check(not powers[-1],'log')
        for a in range(p):
            x = {}
            for j in range(p):
                x = plus(x,powers[j],p,logmoment((a,),(j,),p))
            check(x==expand((a,),p),'exp log',p,a)
    for p,n,W in [(3,3,(1,2)),(5,2,(1,4)),(5,3,(1,2)),(7,2,(1,2,4))]:
        mod = (p,)*n
        C = weights(p,W)
        D = S(mod)//p
        X = [x for x in points(mod) if sum(x)<=D]
        rows = [[sum(c*moment(scale(w,a,mod),x) for w,c in C.items())%p for x in X]
                for a in points(mod)]
        pred = sum(sum(c*pow(w,sum(x),p) for w,c in C.items())%p!=0 for x in X)
        check(len(basis(rows,p))==pred, 'weighted rank')
    # Nonzero odd T^3 coefficient for signed averaging in characteristic five.
    check((comb(1,3)+comb(4,3))*pow(2,-1,5)%5==2, 'raw parity')
    print("Logarithmic change of variables, weights and exact ranks passed")


def brute(seq,mod,L,W=(1,)):
    # Independent exhaustive/DP oracle. Keep (length, sum) without coefficients.
    z = (0,)*len(mod)
    dp = [{z}]+[set() for _ in range(L)]
    for a in seq:
        for j in range(L,0,-1):
            dp[j].update(add(x,scale(w,a,mod),mod) for w in W for x in dp[j-1])
    return [z in d for d in dp]


def small_exact():
    for p,mod,L,W in [(2,(2,2),4,(1,)), (3,(3,),3,(1,)), (5,(5,),5,(1,2)),
                      (2,(2,4),8,(1,)),(3,(3,3),9,(1,))]:
        h = len(W)
        u = L+S(mod)//h
        check(S(mod)<L*h,'small regime')
        seq = [(0,)*len(mod)]*(L-1)
        for i,q in enumerate(mod):
            seq += [tuple(int(i==j) for j in range(len(mod)))]*((q-1)//h)
        check(len(seq) < u and not brute(seq,mod,L,W)[L], 'small lower')
        for trial in range(4):
            seq = [tuple(pick(q) for q in mod) for _ in range(u)]
            check(brute(seq,mod,L,W)[L],'short regime')
    for p,n in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1)]:
        mod = (p,)*n
        cube = list(points((2,)*n))*(p-1)
        check(not brute(cube,mod,p)[p] and
              not any(brute([x for x in cube if any(x)],mod,p)[1:]), 'eta cube')
    for mod in ((2,2),(3,),(4,),(3,3)):
        m = max(mod)
        B = (m-1)*2**len(mod)
        pts = list(points(mod))
        for seq in combinations_with_replacement(pts,B+1):
            check(brute(seq,mod,m)[m],'tiny EGZ')
        for seq in combinations_with_replacement(pts[1:],B+2-m):
            check(any(brute(seq,mod,m)[1:]), 'tiny eta')
    print("Independent exact tiny thresholds and short-sum tests passed")


def trials(mod,N,p):
    z = (0,)*len(mod)
    cube = list(points((2,)*len(mod)))
    yield [tuple(pick(q) for q in mod) for _ in range(N)]
    yield [cube[(i//(p-1))%len(cube)] for i in range(N)]
    A = list(points(mod))
    yield [A[i%len(A)] for i in range(N)]
    yield [z]*(N-1)+[A[-1]]


def extraction_tests():
    cases = [(p,(p,),p,'plain',(1,)) for p in P]
    cases += [(p,(p,)*n,p,mode,(1,))
              for p,n in [(2,2),(2,3),(2,4),(3,2),(3,3),(3,4),(5,2),(5,3),(7,2)]
              for mode in ('plain','split','prune')]
    cases += [(2,(2,8),8,(1,5),(1,)), (3,(3,)*3,3,'reverse',(1,)), (2,(2,4),4,'split',(1,)),
              (3,(3,9),9,'plain',(1,)), (2,(2,2,4),4,'prune',(1,)),
              (2,(2,)*4,4,'split',(1,)), (3,(3,3),6,'plain',(1,)),
              (2,(2,)*3,6,'plain',(1,)), (3,(3,3),9,'plain',(1,)),
              (3,(3,)*4,3,'plain',(1,2)), (5,(5,)*3,5,'split',(1,4)),
              (5,(5,)*3,5,'plain',(1,2)), (7,(7,7),7,'plain',(1,2,4))]
    for p,mod,L,mode,W in cases:
        b = need(mod,p,L,mode,W)
        Q = pp_part(L,p)
        if W==(1,):
            D,r = divmod(S(mod),Q)
            c = 1+L-Q+2*(Q-1)*M(mod,D)
            check(b<=c and (mode!='plain' or b==c),mode)
            if mode=='split' and D:
                check(b==c-(Q-1-r)*layers(mod)[D],mod)
        for seq in trials(mod,b,L):
            extract(seq,mod,p,L,mode,W)
        if L == max(mod):
            z = (0,)*len(mod)
            seq = [tuple(1+pick(q-1) for q in mod) for _ in range(b-L+1)]
            ans = extract(seq+[z]*(L-1),mod,p,L,mode,W)
            real = [(i,w) for i,w in ans if i<len(seq)]
            check(1<=len(real)<=L, 'padding')
            validate(seq,real,len(real),mod,W)
    print("Constructive field, p-group, weighted, padded and long witnesses:",5*len(cases))


def factors(m):
    if m<1:
        raise ValueError(m)
    out = []
    d = 2
    while d*d <= m:
        while m%d==0:
            out.append(d)
            m //= d
        d += 1
    if m>1:
        out.append(m)
    return out


def tasks(mod):
    # Invariant factors ordered by divisibility.
    if any(b%a for a,b in zip(mod,mod[1:])):
        raise ValueError(mod)
    out = []
    for p in sorted(set(factors(mod[-1]))):
        e = 1
        while mod[-1]%(e*p)==0:
            e *= p
            r = sum(q%e==0 for q in mod)
            out.append((p,r,2*base_count(p,r)))
    return sorted(out,key=lambda item:-item[2])


def cost(jobs):
    ans = 0
    for p,r,c in reversed(jobs):
        ans = ans*p+(p-1)*c
    return ans


def chain_tests():
    for n in range(1,13):
        for m in range(2,101):
            mod = (m,)*n
            jobs = tasks(mod)
            Pmax = max(factors(m))
            b = 2*base_count(Pmax,n)
            check(cost(jobs) <= (m-1)*b and prod(x[0] for x in jobs)==m, 'chain')
            check((cost(jobs)==(m-1)*b) == all(t[2]==b for t in jobs), 'strict')
            for k in (1,2,3,4,6,12):
                # Spend each available prime power of k on one matching layer.
                rem = k
                lengths = []
                for p,r,_ in jobs:
                    t = pp_part(rem,p)
                    lengths.append((p*t,r,2*base_count(p,r,p*t)))
                    rem //= t
                lengths.append((rem,0,1))
                check(prod(j[0] for j in lengths)==m*k and
                      cost(lengths) <= (m*k-1)*max(j[2] for j in lengths), 'allocation')
    for mod in [(2,4,8),(3,9),(2,6,12),(2,2,2,2,2,2,2,2,64),(6,12,60),(4,12,36)]:
        n,m = len(mod),mod[-1]
        jobs = tasks(mod)
        check(cost(jobs)==min(cost(order) for order in permutations(jobs)),mod)
        check(cost(jobs)<2*(m-1)*base_count(max(factors(m)),n), 'strict',mod)
        print("layers",mod,jobs,"upper",cost(jobs)+1)


def chain_extract(seq,mod,jobs,tail=1):
    if not jobs:
        check(all(q==1 for q in mod) and len(seq)>=tail, 'end')
        return list(range(tail))
    p,L = jobs[0]
    active = [i for i,q in enumerate(mod) if q%p==0]
    quo = (p,)*len(active)
    H = tuple(q//p if q%p==0 else q for q in mod)
    b = need(quo,p,L)
    left = list(range(len(seq)))
    blocks = []
    sums = []
    while len(left)>=b:
        proj = [tuple(seq[i][j]%p for j in active) for i in left[:b]]
        take = [left[i] for i,w in extract(proj,quo,p,L)]
        blocked = set(take)
        left = [i for i in left if i not in blocked]
        v = total([seq[i] for i in take],mod)
        check(all(v[i]%p==0 for i in active),'kernel')
        sums.append(tuple(x//p if i in active else x for i,x in enumerate(v)))
        blocks.append(take)
    sel = chain_extract(sums,H,jobs[1:],tail)
    ans = [i for j in sel for i in blocks[j]]
    validate(seq,[(i,1) for i in ans],prod(L for p,L in jobs)*tail,mod)
    return ans


def composite_tests():
    for mod,k in [((4,4),1),((6,6),1),((9,9),1),((12,12),1),((15,15),1),
                  ((6,6,6),1),((2,6),1),((2,4,8),1),((2,6,12),1),
                  ((6,6),2),((4,4),3),((6,6),6)]:
        rem = k
        jobs = []
        N = 1
        unit = 1
        for p,r,c in tasks(mod):
            t = pp_part(rem,p)
            rem //= t
            jobs.append((p,t*p))
            N += unit*(need((p,)*r,p,p*t)-1)
            unit *= p*t
        N += unit*(rem-1)
        if k==1:
            check(N==cost(tasks(mod))+1,'cost')
        m = mod[-1]
        for seq in trials(mod,N,m):
            chain_extract(seq,mod,jobs,rem)
        if k == 1:
            seq = [tuple(pick(q) for q in mod) for _ in range(N+1-m)]
            ans = chain_extract(seq+[(0,)*len(mod)]*(m-1),mod,jobs)
            xs = [seq[i] for i in ans if i<len(seq)]
            check(xs and len(xs)<=m and not any(total(xs,mod)),'eta composite')
    print("Constructive composite, non-homogeneous and prescribed-length chains passed")


def grid_certificates():
    # Coordinate-line inputs: all other moments vanish. Only the needed
    # prefix of each (possibly enormous) sequence has to be materialized.
    for p in P:
        for n in range(1,13):
            mod = (p,)*n
            D,r = divmod(S(mod),p)
            h = p-r
            a = layers(mod)
            b = M(mod,D)
            full = 2*(p-1)*b+1
            keep = min(p,D+1)
            prefix = 2*(p-1)*keep+1
            check(prefix<=full,'line')
            xs = [pick(p) for _ in range(prefix)]
            rows = [[comb(x,j)%p for j in range(keep)] for x in xs]
            ids = list(range(prefix))
            Bs = []
            for _ in range(2*p-2):
                B,ids = peel(rows,ids,p)
                Bs.append(B)
            star = ids[0]
            terms = []
            for B in Bs:
                co = solve([rows[i] for i in B],rows[star],p)
                terms.append([(i,1,(xs[i],),v) for i,v in zip(B,co) if v])
            terms.append([(star,1,(xs[star],),1)])
            ans = recover(terms,p,(p,),p)
            validate([(x,)+(0,)*(n-1) for x in xs],ans,p,mod)
            check((h-1)*D+(p-h+1)*(D+1)>S(mod) and
                  h*D+(p-h)*(D+1)==S(mod),'slack')
            cut = (p-1)//h+1
            check(h*cut>=p,'prune')
            L = layers(mod[1:])
            count = sum(L[D-x] for x in range(cut,p) if 0<=D-x<len(L))
            check(count == M(mod[1:],D-cut)-M(mod[1:],D-p),'prune count')
            if not r:
                check(a[D] == L[D]+count,'reverse')
            old,new = cap_data(p,n)
            check(new<=old<=2*b and (p==2 or n==1 or new<2*b), 'cap')
            if p==2:
                check(old==new==2**n,'binary')
    mod = (2,)*8+(64,)
    check(need(mod,2,64,(8,48)) == 205 and cost(tasks(mod))+1 == 637, 'capacity')
    for p in (2,3,5,7):
        for n in range(1,13):
            mod = (p,)*n
            D,r = divmod(S(mod),p)
            for k in range(1,n+1):
                for t in range(p-r):
                    cut = S(mod[:k])//(p-r-t)+1
                    check((p-r-t)*cut>S(mod[:k]), 'subset')
                    left,right = layers(mod[:k]),layers(mod[k:])
                    vals = [left[j]*right[D-j] for j in range(D+1)
                            if j<len(left) and D-j<len(right)]
                    check(sum(vals)==layers(mod)[D], 'layer convolution')
    print("Compressed line extraction and layer refinements passed on the full grid")


def main():
    check(resource.getrlimit(resource.RLIMIT_AS) == (235_000_000,235_000_000),'limit')
    cutoff_tests()
    gamma_tests()
    cancellation_tests()
    ring_tests()
    tiny_caps()
    hollow_tests()
    weight_tests()
    small_exact()
    extraction_tests()
    chain_tests()
    composite_tests()
    grid_certificates()
    print("PASS: all finite certificates verified")


if __name__ == '__main__':
    main()
