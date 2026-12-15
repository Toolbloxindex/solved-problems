"""Finite exact checks for the branching program and formula results. Python 3.10+ on Linux."""
import resource
limit = min([192_000_000] + [v for v in resource.getrlimit(resource.RLIMIT_AS) if v >= 0])
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations
from math import comb, factorial, prod
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def walsh(values):
    w = list(values)
    step = 1
    while step < len(w):
        for start in range(0, len(w), 2 * step):
            for i in range(start, start + step):
                x, y = w[i], w[i + step]
                w[i], w[i + step] = x + y, x - y
        step *= 2
    return w


def program(layers, final):
    # layers in low to high bit order
    rows = [[x] for x in final]
    for a, b in reversed(layers):
        rows = [list(zip(rows[i], rows[j])) for i, j in zip(a, b)]
        rows = [[v for pair in row for v in pair] for row in rows]
    return rows[0]


def samples(w, trials):
    rng = Random(63200 + w)
    identity = tuple(range(w))
    perms = list(permutations(identity))
    for j in range(trials):
        n = rng.randrange(4, 10)
        final = [rng.choice((-1, 1)) for _ in identity]
        final[:2] = [-1, 1]
        rng.shuffle(final)
        layers = []
        for i in range(n):
            def arbitrary():
                return tuple(rng.choices(identity, k=w))
            def perm():
                return rng.choice(perms)
            a, b = arbitrary(), arbitrary()
            mode = j % 6
            if mode == 1:
                a, b = perm(), perm()
            if mode == 2:
                a = perm()
            if mode == 3:
                # near-identity with a single changed entry
                a = identity
                c = list(a)
                s = rng.randrange(w)
                c[s] = (s + rng.randrange(1, w)) % w
                b = tuple(c)
            if mode == 4:
                # alternating resets and permutations
                a = perm()
                b = (rng.randrange(w),) * w if i % 2 else perm()
            if mode == 5:
                # a rare path, with randomized labels fixing state 0
                a = (0,) * w
                b = (0,) + tuple(rng.sample(identity[1:], w - 1))
                if i == 0:
                    b = (1,) * w
                final = [-1] + [1] * (w - 1)
            layers.append((a, b) if rng.getrandbits(1) else (b, a))
        yield layers, final


def truth(n, pred):
    return [1 if pred(i) else -1 for i in range(1 << n)]

# All log bounds are integer multiples of 2**-72.
Q = 1 << 72


def series(a, b):
    # Q*ln(a/b) for 1<=a/b<=2, internal unit 2**-102.
    scale = Q << 30
    c, d = a-b, a+b
    y = (scale*c)//d
    u, v = c*c, d*d
    h = 0
    for j in range(1, 55, 2):
        h += y//j
        y = y*u//v
    return (2*h) >> 30  # error < 2 final units


# More guard bits for the denominator.
def ln2_bounds():
    a = 2*sum(F(1, j*3**j) for j in range(1, 100, 2))
    b = a + F(3, 3**101)
    return int(a*Q*Q), int(b*Q*Q)+1


LNLO, LNHI = ln2_bounds()
ELO = Q**3//LNHI
EHI = Q**3//LNLO + 1


@lru_cache(maxsize=60000)
def lg(a):
    assert a > 0
    k = a.bit_length()-1
    if a == 1 << k:
        return k*Q, k*Q
    t = series(a, 1 << k)
    bounds = k*Q+t*Q**2//LNHI, k*Q+(t+2)*Q**2//LNLO+1
    assert bounds[1]-bounds[0] <= 6
    return bounds


def eta(num, den):
    if not num:
        return 0, 0
    lo, hi = lg(den)
    a, b = lg(num)
    return num*(lo-b)//den, -(-num*(hi-a)//den)


def check_list():
    # L(j/N) at both grid scales
    def loss(j, N):
        u, v = eta(4*j*j, N*N)
        a, b = eta((N-2*j)**2, N*N)
        return 4*ELO*j//N + u-b, -(-4*EHI*j//N)+v-a
    N = 4096
    m = max((loss(j, N)[1]+1)//2-loss(j, 2*N)[0] for j in range(N//2+1))
    assert 1000*m < 254*Q and 1000*EHI < 1443*Q
    assert 3*EHI+6*lg(3)[1]<14*Q
    print('Parity leaf estimate passed')


def check_lower():
    p,I=F(1,2),F(1)
    gain=0
    for _ in range(45):
        x,y=p.numerator,p.denominator
        h=F(eta(x,y)[0]+eta(y-x,y)[0],Q)
        gain+=4*p*h/I
        p,I=1/(1+p),I/(1-p*p)
    assert gain>F(64547837,10**7)
    print("Read-once lower bound passed")


# a and the Chebyshev coefficients of P in units 1/10**8
UNIT = 10**8
A = 152715113
CO = [59260092,40000000,31655176,28330069,27424076,26626154,17582410,5695983]


def poly():
    # (1-x) P(8*x*x-8*x+1), in ascending powers
    n = 2*len(CO)
    v, w = [0]*n, [1]+[0]*(n-1)
    z = [0]*n
    for idx,c in enumerate(CO):
        z = [x+c*y for x,y in zip(z,w)]
        pad = [0,0]+w
        v,w = w,[(1 if not idx else 2)*(pad[i+2]-8*pad[i+1]+8*pad[i])-v[i]
                 for i in range(n)]
    return [x-y for x,y in zip(z,[0]+z)]


def bernstein(c, depth):
    # Exact enclosures for polynomial with coefficients c / UNIT.
    n = len(c)-1
    scale = factorial(n)
    v = [sum(c[j]*comb(i,j)*(scale//comb(n,j)) for j in range(i+1))
         for i in range(n+1)]
    def rec(b, h, den):
        if not h:
            yield min(b)//den, -(-max(b)//den)
            return
        left, right = [], []
        for j in range(n+1):
            left.append(b[0] << (n-j))
            right.append(b[-1] << (n-j))
            b = [x+y for x,y in zip(b,b[1:])]
        yield from rec(left,h-1,den<<n)
        yield from rec(right[::-1],h-1,den<<n)
    return list(rec(v, depth, scale*UNIT))


def check_rof():
    C = 4*A + sum(x*(-1)**i for i,x in enumerate(CO))
    print("C in units 1e-8", C, flush=True)
    assert C == 646130000 and 15*UNIT < 10*A < 16*UNIT
    c = poly()
    diff = [i*c[i] for i in range(1,len(c))]
    dd = [(i+1)*diff[i+1] for i in range(len(diff)-1)]
    K = 1024
    curv = bernstein(dd,10)
    mixed = bernstein([i*i*c[i] for i in range(1,len(c))],10)
    # When pq >= (K-2)/K, the non-polynomial part of D_pq is >= -13.
    assert max(y for _,y in mixed[-2:]) < -13
    # Lower bound for P
    pc = []
    for z in c[:-1]:
        pc.append(z+(pc[-1] if pc else 0))
    assert min(u for u,_ in bernstein(pc,7)) >= -1

    @lru_cache(maxsize=60000)
    def val(i,D):
        # R = x log x - (a-x)(1-x)log(1-x)/x + (1-x)P
        if not i:
            return c[0]*Q//UNIT+A*ELO//UNIT
        if i==D:
            return 0
        if i%2==0:
            return val(i//2,D//2)
        r = 0
        for z in reversed(c):
            r=z*Q+(r*i)//D
        u = lg(i)[0]-(D.bit_length()-1)*Q
        v = (D.bit_length()-1)*Q-lg(D-i)[1]
        return r//UNIT + i*u//D + (A*D-UNIT*i)*(D-i)*v//(UNIT*i*D)

    def curvature(a,b,d):
        arr = curv[a*K//d: min(K,b*K//d+1)]
        return max(max(-l,r) for l,r in arr)

    hist = {}
    todo = [(0,0,1)]
    while todo:
        i,j,D=todo.pop()
        hist[D] = hist.get(D,0)+1
        if i*j*K >= (K-2)*D*D:
            continue
        if D > 2**24:
            raise AssertionError((i,j,D))
        common = 10+curvature(i*j,(i+1)*(j+1),D*D)

        def error(s):
            # upper bound times Q for linear interpolation error
            e = common + curvature(s,s+1,D)
            if s:
                e += (2*D+s-1)//s
            if s==D-1:
                return Q*e//(2*D*D)+1
            return Q*e//(8*D*D)+1 + (0 if s else Q//D+1)

        err = error(i)+error(j)+64*(D*D+1)
        if i==j==D-1 or any(val(x,D)+val(y,D)-val(x*y,D*D) <= err
                             for x in range(i,min(i+2,D))
                             for y in range(j,min(j+2,D))):
            todo.extend((x,y,2*D) for x in (2*i,2*i+1) for y in (2*j,2*j+1) if x<=y)
    assert (sum(hist.values()),max(hist)) == (8814,32768)
    print("ROF boxes",sum(hist.values()),max(hist),flush=True)


def bits(v):
    while v:
        t = v & -v
        yield t
        v -= t


def stats(v):
    N = len(v)
    w = walsh(v)
    assert sum(x*x for x in w)==N*N
    D = sum(t.bit_count()*x*x for t,x in enumerate(w))
    # Count both orientations via counts on each bit.
    assert D == N*sum(v[j]!=v[j^i] for i in bits(N-1) for j in range(N))
    H = sum(x*x*(2*(N.bit_length()-1)*Q-2*lg(abs(x))[0]) for x in w if x)
    return H,D


@lru_cache(maxsize=40000)
def root_up(x, n):
    # ceil Q*x**(1/n), x a nonnegative rational
    if not x:
        return 0
    z=x.numerator*Q**n
    den=x.denominator
    m=z//den
    r=1 << ((m.bit_length()+n-1)//n)
    while True:
        t=((n-1)*r + m//r**(n-1))//n
        if t>=r:
            break
        r=t
    if r**n*den < z:
        r+=1
    assert (r-1)**n*den < z <= r**n*den
    return r


def program_test(layers,final):
    w,n=len(final),len(layers)
    v=program(layers,final)
    H,D=stats(v)
    assert H==0 if D==0 else H < (4 if w==2 else 48)*D*Q
    if D==0:
        return 0
    event=[int(t==1) for t in v]
    if 2*sum(event)>len(event):
        event=[1-t for t in event]
    q=F(sum(event),len(event))
    final=[int(t==1) if event[0]==int(v[0]==1) else int(t==-1) for t in final]
    rows=[final]
    for a,b in reversed(layers):
        rows.append([rows[-1][i]+rows[-1][j] for i,j in zip(a,b)])
    assert F(rows[-1][0],1<<n)==q
    dist=[1]+[0]*(w-1)
    diag, var, mixed = {}, 0, 0
    for i,(a,b) in enumerate(layers):
        nxt=[0]*w
        old,child=rows[n-i],rows[n-i-1]
        for s,c in enumerate(dist):
            nxt[a[s]]+=c
            nxt[b[s]]+=c
            diff=abs(child[a[s]]-child[b[s]])
            if not (c and diff):
                continue
            j=n-i-(old[s].bit_length()-1)  # m in [2^-j, 2^(1-j))
            u,d=F(c,1<<i),F(diff,1<<(n-i))
            e,h=diag.get(j,(0,0))
            diag[j]=(e+u*u*d,h+u*d*d)
            var+=u*d*d
            mixed+=root_up(u**4*d**5,3)
        dist=nxt
    assert var==q*(1-q)
    for j,(g,t) in diag.items():
        assert g<=2*q*q*(1<<j) and t<=8*q/(1<<j)
    q43=root_up(q**4,3)-1
    assert mixed<=32*q43
    sums=[0]*(n+1)
    for mask,x in enumerate(walsh(event)):
        if mask and x:
            sums[mask.bit_count()]+=root_up(F(abs(x),1<<n)**5,3)
    assert all(v**3<=q43**3*(32**3*w**2)**j for j,v in enumerate(sums))
    return H//D


def check_robp():
    for w in (2,3,4):
        best=max(program_test(*args) for args in samples(w,6000))
        assert 3867*Q < 1000*best < 3868*Q
        print('Width',w,'6000 programs passed',flush=True)
    rng=Random(620)
    for _ in range(2500):
        n=rng.randrange(2,8)
        labels=list(range(n))*rng.randrange(2,5)
        rng.shuffle(labels)
        rows=[(i,rng.randrange(4),rng.randrange(4)) for i in labels]
        def run(x):
            s=0
            for i,a,b in rows:
                s=((b if x>>i&1 else a)>>s)&1
            return s
        H,D=stats(truth(n,run))
        assert (not D and not H) or H<4*Q*D
    for n in range(4,17,2):
        v=truth(n,lambda x: all((x>>i)&3 for i in range(0,n,2)))
        H,D=stats(v)
        if n==16:
            lo=sum(eta(x*x,1<<(2*n))[0] for x in walsh(v))
            assert 1000*lo*(1<<(2*n))>4329*Q*D and 1000*H<4330*Q*D
        for p in (lambda x:x.bit_count()%3==0,
                  lambda x:sum((x>>i)&3==3 for i in range(0,n,2))%2,
                  lambda x:any(all((x>>((i+j)%n))&3 for j in (0,2))
                               for i in range(0,n,2))):
            H,D=stats(truth(n,p))
            assert H<=7*Q*D
    print('Repeated reads and adversarial families passed', flush=True)


# A clause is false on x exactly if (x xor sign) & mask == 0.
def change(x,m,y):
    return x^((x^y)&m)


def union(masks):
    z=0
    for m in masks:
        z|=m
    return z


def adjacent(g,U,seeds,take):
    # Scans each variable only once in the current CNF.
    U |= union(g[j][0] for j in seeds)
    selected=set(seeds)
    seen=0
    h=0
    out=[]
    while U & ~seen:
        i=next(bits(U & ~seen))
        seen |= i
        for j,(m,_) in enumerate(g):
            if m&i and j not in selected:
                if take(h,j):
                    out.append(h)
                    U |= m
                    selected.add(j)
                h+=1
    return U, selected, tuple(out)


def short(g,U,B,x,cut):
    return next(((m&~U,c) for m,c in g
                 if (m&~U).bit_count()<=cut and not ((c^x)&m&~B)),None)


def positions(m,z):
    return tuple(i for i,t in enumerate(bits(m)) if z&t)


def recover(m,loc):
    v=list(bits(m))
    return sum(v[i] for i in loc)


def full_encode(data,R,S,x,cut,counters):
    forms,tables,mask=data
    H=S
    U=held=y=spent=0
    locs=[]
    gates=[]
    restore=[]
    seen=0
    old=x
    def mark(m):
        nonlocal seen
        for t in bits(m&~seen):
            if t&S:
                locs.append(seen.bit_count())
                restore.append(t&x!=0)
            seen|=t
    while H:
        candidates=((i,z) for i,t in enumerate(tables) for z in t if not ((z^x)&~H))
        ans=next(candidates,None)
        if ans is None:
            return False
        i,z=ans
        g=forms[i]
        before=U
        selected=set()
        seeds=set()
        for j,(m,c) in enumerate(g):
            if ((m&~U).bit_count()>cut and (m&H&~U) and not ((x^c)&m&~H)):
                if not (m&U):
                    seeds.add(j)
                selected.add(j)
                U|=m
        test,found,neigh=adjacent(g,before,seeds,lambda h,j:j in selected)
        assert test==U and found==selected
        mark(U)
        held |= U
        history=[]
        while (item:=short(g,U,R&~held,z,cut)) is not None:
            m,c=item
            batch=m&R&~held
            assert batch
            history.append(positions(m,batch))
            mark(batch)
            held |= batch
            spent |= batch
            old=change(old,batch&~S,c)
        if not (H&held):
            assert all(t in tables[i] for t in range(mask+1) if not ((t^x)&~H))
            return False
        y=change(y,H&held,z)
        H &= ~held
        gates.append((i,tuple(sorted(seeds)),neigh,tuple(sorted(selected)),history))
    y=change(x,S,y)
    assert len(locs)==S.bit_count()
    counters[0]+=1
    counters[1]+=sum(len(g[1]) for g in gates)
    counters[2]+=sum(len(g[2]) for g in gates)
    counters[3]+=(len(set(g[0] for g in gates))<len(gates))
    counters[4]+=(spent&~S).bit_count()

    # Invert the restriction compression. Only gate indices and long clause
    # sets, per-clause position lists, original query bits and y|S are used.
    small=R&~(spent&~S)
    work=old
    fixed=long=0
    for i,_,_,selected,history in gates:
        g=forms[i]
        long |= union(g[j][0] for j in selected)
        tmp=change(work,S&~fixed,y)
        fixed |= long
        for pos in history:
            m,c=short(g,long,small&~fixed,tmp,cut)
            batch=recover(m,pos)
            assert batch and not batch&fixed and not batch&small&~S
            small |= batch
            tmp=change(tmp,batch&~S,x)
            work=change(work,batch&~S,x)
            fixed |= batch
        assert short(g,long,small&~fixed,tmp,cut) is None
    assert (small,work)==(R,x)

    # Invert the main code without the gate names, selected sets or histories.
    work=y
    U=held=decoded=listed=0
    count=0
    for expected,seeds,neigh,_,_ in gates:
        i=next(j for j,t in enumerate(tables) if work in t)
        assert i==expected
        g=forms[i]
        U,_,_=adjacent(g,U,seeds,lambda h,j:h in neigh)
        pending=[]
        def read(m):
            nonlocal decoded,listed,count
            for t in bits(m&~listed):
                if listed.bit_count() in locs:
                    decoded |= t
                    pending.append((t,restore[count]))
                    count+=1
                listed |= t
        read(U)
        held |= U
        while (item:=short(g,U,R&~held,work,cut)) is not None:
            m,_=item
            batch=m&R&~held
            assert batch
            read(batch)
            held |= batch
        assert pending
        for t,b in pending:
            work=change(work,t,t if b else 0)
    assert work==x and decoded==S
    return True


def check_formulas():
    rng=Random(6321)
    counters=[0]*5
    def run(forms,n,cut,exhaustive):
        N=1<<n
        t=[{x for x in range(N) if all((x^c)&m for m,c in g)} for g in forms]
        data=(forms,t,N-1)
        v=truth(n,lambda x:any(x in h for h in t))
        H,D=stats(v)
        assert H<=7*Q*D
        for S in range(1,N):
            trials=[r for r in range(N) if r&S==S] if exhaustive else [rng.randrange(N)|S]
            for R in trials:
                hit=sum(full_encode(data,R,S,x,cut,counters) for x in range(N))
                assert hit>=abs(walsh(v)[S])
    clauses=[(m,c) for m in range(1,4) for c in range(4) if not c&~m]
    gates=list(product(clauses,repeat=2))
    for g,h in product(gates,repeat=2):
        run((g,h),2,1,True)
    for it in range(120):
        n=3 if it<60 else 5
        def clause():
            m=rng.randrange(1,1<<n)
            return m,rng.randrange(1<<n)&m
        forms=[[clause() for j in range(rng.randrange(1,6))]
               for i in range(rng.randrange(1,6))]
        run(forms,n,1+it%3,n==3)
    print("Depth 3 full codes, seeds, links, revisits, deleted stars",counters,flush=True)
    assert min(counters)>0


def subsets(m):
    s=m
    while True:
        yield s
        if not s:
            return
        s=(s-1)&m


def check_degree():
    # Exhaust all three-bit functions, then rank two quadratic thresholds.
    rng=Random(1703)
    for it in range(-256,1250):
        n = 3 if it<0 else 7
        if it<0:
            f=truth(n,lambda x: ((it+256)>>x)&1)
        else:
            a,b=([rng.randrange(-5,6) for i in range(n)] for _ in range(2))
            z=[rng.randrange(-6,7) for _ in range(6)]
            def pred(x):
                i,j=(sum(w[s]*(1-2*(x>>s&1)) for s in range(n)) for w in (a,b))
                return sum(c*y for c,y in zip(z,[i*i,i*j,j*j,i,j,1]))>=0
            f=truth(n,pred)
        H,D=stats(f)
        assert H<=4*Q*D
        N=1<<n
        w=walsh(f)
        degree=max(i.bit_count() for i,x in enumerate(w) if x)
        if degree:
            assert sum(abs(x)*F(1,12*degree**3)**i.bit_count()
                       for i,x in enumerate(w) if i)<=N
        # Probe the random projection identity on one predecessor subset.
        i=1<<rng.randrange(n)
        R=rng.randrange(N)&~i
        der=[(a-f[x^i])//2 if not x&i else 0 for x,a in enumerate(f)]
        sums={}
        for x,v in enumerate(der):
            sums[x&~R]=sums.get(x&~R,0)+v
        assert sum(u*u for u in sums.values())*(2*N)==(
            sum(v*v for j,v in enumerate(w) if i&j and not j&R)<<R.bit_count())
    print('Degree and projection checks passed', flush=True)


def zeta(s):
    return prod(F(1,8*i) for i in bits(s))


@lru_cache(maxsize=2000)
def uniform(g,R):
    # g indexed by the submasks of R in increasing order
    co=dict(zip(reversed(list(subsets(R))),[F(v,len(g)) for v in walsh(g)]))
    b=sum(u*u for s,u in co.items() if s)
    m=co[0]
    r=round(m)
    assert (m-r)**2<=abs(m)*(1-abs(m))<=b
    assert sum((v-r)**2 for v in g)<=2*b*len(g)
    u=0
    lhs=0
    v=0
    for s,x in co.items():
        if s and x:
            u+=root_up(abs(x)**3*zeta(s)**2,2)
            lhs+=x*x*F(1,3**s.bit_count())
            v+=root_up(abs(x)**11*zeta(s)**2/3**(4*s.bit_count()),6)
    assert u<=Q and lhs**2<=(2*b)**3 and v<=2*b*Q
    return co,b


@lru_cache(maxsize=20000)
def product_co(g,p):
    N=len(g)
    wt=[prod(u if s&(1<<i) else 1-u for i,u in enumerate(p)) for s in range(N)]
    co=[]
    for s in range(N):
        # Walsh convention + for bit 0, - for bit 1
        co.append(sum(F(g[x]*(-1)**((x&s).bit_count()),1<<s.bit_count())*
                      prod((u if x&(1<<i) else 1-u)
                           for i,u in enumerate(p) if not s&(1<<i))
                      for x in range(N)))
    var=sum(u*v*v for u,v in zip(wt,g))-co[0]**2
    t=[prod(4*u*(1-u) for i,u in enumerate(p) if s&(1<<i)) for s in range(N)]
    assert sum(x*x*y for x,y in zip(co[1:],t[1:]))==var
    return co,t,var


@lru_cache(maxsize=6000)
def derivative(g,p):
    # Check all free sets with positive probability, aggregating exactly.
    c,t,var=product_co(g,p)
    N=len(g)
    u=[2*min(v,1-v) for v in p]
    M=sum(1<<j for j,v in enumerate(p) if v>F(1,2))
    masses=[0]*N
    av=[0]*N
    energy=[0]*N
    conditional_lower=[0]*N
    eb=0
    for R in range(N):
        wt=prod(v if R&(1<<i) else 1-v for i,v in enumerate(u))
        if not wt:
            continue
        y=tuple(g[(M&~R)|s] for s in reversed(list(subsets(R))))
        spec,b=uniform(y,R)
        eb+=wt*b
        for s,x in spec.items():
            masses[s]+=wt
            av[s]+=wt*x
            energy[s]+=wt*x*x
            conditional_lower[s]+=wt*max(0,root_up(abs(x)**11,6)-1)
    assert eb<=var and sum(energy[1:])==eb
    lhs=0
    for s,x in enumerate(c):
        r=s.bit_count()
        assert masses[s]==prod(v for i,v in enumerate(u) if (s>>i)&1)
        assert av[s]==masses[s]*x and energy[s]>=masses[s]*x*x
        # Equality of second moments certifies a constant conditional coefficient.
        if energy[s]>masses[s]*x*x:
            assert conditional_lower[s]>=masses[s]*root_up(abs(x)**11,6)
        assert masses[s]**3*72**r >= t[s]**3*9**r
        if s and x:
            lhs+=root_up(abs(x)**11*zeta(s)**2*t[s]**6/72**(2*r),6)
    assert lhs<=2*var*Q
    return c,var


def symbolic_masks():
    # Compare polynomials in independent rare probabilities y_i. A monomial
    # is indexed by its support. "rare" records which outside values are rare.
    cases=0
    for n in range(1,7):
        M=(1<<n)-1
        for T in range(1,M+1):
            for rare in subsets(M^T):
                # The free mask R contains T and all rare outside values.
                base=T|rare
                coef=[0]*(M+1)
                for extra in subsets(M^base):
                    R=base|extra
                    # Product of 2*y for each free bit, with half weights
                    # only on R minus T, and 1-2*y on all fixed bits.
                    for j in subsets(M^R):
                        coef[R|j]+=(1<<T.bit_count())*(-2)**j.bit_count()
                target=[0]*(M+1)
                for j in subsets(M^base):
                    target[base|j]=(1<<T.bit_count())*(-1)**j.bit_count()
                assert coef==target
                cases+=1
    assert cases==sum(3**n-2**n for n in range(1,7))
    print("Symbolic free-mask expansions",cases,flush=True)


def check_transfer():
    # Polynomial identity for both orientations of a rare sign with mass y.
    # u^3 * 72 - t^3 * 9 = 576*y^4*(3-3*y+y^2).
    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                r[i+j]+=x*y
        return r
    a,b=[0,2],[0,4,-4]
    lhs=mul(mul(a,a),a)+[0]*3
    rhs=mul(mul(b,b),b)
    assert [72*x-9*y for x,y in zip(lhs,rhs)]==[0]*4+[1728,-1728,576]
    symbolic_masks()
    assert 8*9==72 and 72*2**3==576
    for r in range(1,129):
        assert (2**r)**3*3**(2*r)==72**r
        assert (r+1)<=2**r and r+1<=2*r
    bias=[F(i,8) for i in (1,2,4,6,7)]
    count=0
    for n in range(1,4):
        N=1<<n
        # One bit is negative on 1, hence g=(f0-f1)/2.
        for f in product((-1,1),repeat=N):
            gs=[tuple((f[x]-f[x|i])//2 for x in range(N) if not x&i)
                for i in bits(N-1)]
            for p in product(bias,repeat=n):
                c,t,V=product_co(f,p)
                P=[x*x*z for x,z in zip(c,t)]
                I=sum(s.bit_count()*x for s,x in enumerate(P))
                W=sum(x for s,x in enumerate(P) if s.bit_count()>=2)
                J=0
                for j,g in enumerate(gs):
                    i=1<<j
                    co,b=derivative(g,p[:j]+p[j+1:])
                    for h,u in enumerate(co):
                        s=(h&(i-1))|i|((h&~(i-1))<<1)
                        assert c[s]==u
                    Ai=sum(x for s,x in enumerate(P) if s&i and s!=i)
                    assert t[i]*b==Ai
                    J+=Ai
                    if P[i]:
                        x=abs(c[i])
                        assert P[i]*(lg(x.denominator)[1]-lg(x.numerator)[0])<=ELO*Ai
                assert J-W==I-V and J>=2*W
                H=0
                cost=0
                for s in range(1,N):
                    if P[s]:
                        x=abs(c[s])
                        H+=2*P[s]*(lg(x.denominator)[1]-lg(x.numerator)[0])
                        d=s.bit_count()
                        cost+=P[s]*(d-1)*lg(zeta(s).denominator)[0]/d
                assert H<=4*ELO*(I-V)+4*((I-V)*lg(576)[0]+cost)
                count+=1
        product_co.cache_clear()
    assert count==32420
    print('Product cubes', count, 'derivative cases',derivative.cache_info().misses,flush=True)


def main():
    check_list()
    check_lower()
    check_rof()
    check_robp()
    check_formulas()
    check_degree()
    lg.cache_clear()
    root_up.cache_clear()
    check_transfer()
    print('PASS 0 failures. Peak RSS (KiB)',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main()
