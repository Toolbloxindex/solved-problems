"""Exact LP. The columns are spanning trees with two-colored complements."""
from fractions import Fraction
from math import lcm


def rows(graph,k,core=None):
    n,E,h,x,y = graph
    if core is None:
        o,T,A = h,{h},{h,x,y}
    else:
        o,T,A = core
    u = (1<<n)-1
    out = []
    for I in range(1,u):
        if any((I>>a&1)<(I>>b&1) for a,b in E):
            continue
        c = tuple(i for i,(a,b) in enumerate(E) if (I>>a ^ I>>b)&1)
        for sign,S,avoid in [(1,I,T),(-1,u^I,A)]:
            j = 2*int(not (S>>o)&1)+(k-2)*int(not any(S>>v&1 for v in avoid))
            if j:
                out.append((c,sign,j,S))
    return out


def price(n,E,R,mass):
    load = [[0,0] for _ in E]
    for (c,sign,_,_),z in zip(R,mass):
        for i in c:
            load[i][sign<0] += z
    comp = list(range(n))
    action = [1 if a>=b else -1 for a,b in load]
    for i in sorted(range(len(E)),key=lambda i:max(load[i])):
        a,b = map(comp.__getitem__,E[i])
        if a!=b:
            comp = [a if x==b else x for x in comp]
            action[i] = 0
    assert len(set(comp))==1
    return tuple(action)


def payoff(R,col):
    return tuple(sum(col[i]==s for i in c)-j+1 for c,s,j,_ in R)


def value(m,x):
    r = m.eval(x)
    return Fraction(r.numerator_as_long(),r.denominator_as_long())


def solve(n,E,R):
    import z3
    assert R
    d = z3.Optimize()
    z = [z3.Real('x%d'%i) for i in range(len(R))]
    v = z3.Real('v')
    d.add(z3.Sum(z)==1,*[a>=0 for a in z])
    d.minimize(v)
    cols = {}
    mass = [1]*len(R)
    while True:
        col = price(n,E,R,mass)
        g = payoff(R,col)
        if cols and sum(a*b for a,b in zip(mass,g))==opt:
            break
        assert g not in cols
        cols[g] = col
        d.add(z3.Sum([a*b for a,b in zip(z,g) if b])<=v)
        assert d.check()==z3.sat
        m = d.model()
        mass = [value(m,a) for a in z]
        opt = value(m,v)
    p = z3.Solver()
    weights = [z3.Real('p%d'%i) for i in range(len(cols))]
    p.add(z3.Sum(weights)==1,*[a>=0 for a in weights])
    for g in zip(*cols):
        p.add(z3.Sum([a*b for a,b in zip(weights,g) if b])>=z3.RealVal(str(opt)))
    assert p.check()==z3.sat
    m = p.model()
    return dict(opt=str(opt),dual={str(i):str(a) for i,a in enumerate(mass) if a},
                primal=[[list(col),str(a)] for col,w in zip(cols.values(),weights) if (a:=value(m,w))])


def verify(n,E,R,cert):
    opt = Fraction(cert['opt'])
    y = [Fraction(cert['dual'].get(str(i),0)) for i in range(len(R))]
    assert min(y)>=0 and sum(y)==1
    # Independent evaluation of the minimum tree by Prim's algorithm.
    w = [max(sum(z for (c,s,_,_),z in zip(R,y) if i in c and sign==s)
             for sign in (1,-1)) for i in range(len(E))]
    U = {0}
    b = sum(w)
    while len(U)<n:
        cost,a,c = min((z,a,c) for (a,c),z in zip(E,w) if (a in U)!=(c in U))
        U.update((a,c))
        b -= cost
    assert b-sum(z*(j-1) for z,(_,_,j,_) in zip(y,R))==opt
    gains = [0]*len(R)
    total = 0
    for col,f in cert['primal']:
        a = Fraction(f)
        assert a>0 and len(col)==len(E) and set(col)<={-1,0,1} and col.count(0)==n-1
        total += a
        U = {0}
        for _ in range(n):
            for (u,v),z in zip(E,col):
                if z==0 and (u in U or v in U):
                    U.update((u,v))
        assert len(U)==n
        for i,(c,s,j,_) in enumerate(R):
            gains[i] += a*(1-j+sum(col[e]==s for e in c))
    assert total==1 and min(gains)==opt
    return opt


def contract_mixed(G):
    n,E,h,x,y = G
    for u in range(n):
        inc = [(a,b) for a,b in E if u in (a,b)]
        if len(inc)==2 and sum(a==u for a,b in inc)==1:
            v, = [b if a==u else a for a,b in inc if (a==u)==(u==h)]
            f = lambda i: (v if i==u else i)-int((v if i==u else i)>u)
            return contract_mixed((n-1,[(f(a),f(b)) for a,b in E if f(a)!=f(b)],f(h),f(x),f(y)))
    return G


def cores(graph):
    n,E,h,x,y = graph
    prv = [[a for a,b in E if b==v] for v in range(n)]
    nxt = [[b for a,b in E if a==v] for v in range(n)]
    sinks = {v for v in {x,y}-{h} if not nxt[v] and len(prv[v])==2}
    src = {h} if h not in {x,y} and not prv[h] and len(nxt[h])==2 else set()
    drop = sinks|src
    if not drop:
        return
    assert not any(a in drop and b in drop for a,b in E)
    keep = sorted(set(range(n))-drop)
    f = keep.index
    T = [f(v) for v in (nxt[h] if src else [h])]
    A = [f(v) for u in sorted({x,y}) for v in (prv[u] if u in sinks else [u])]
    M = A+(T if src else [])
    end = set(A) if src else set(A+T)
    for o in sorted(set(T)):
        yield (len(keep),[(f(a),f(b)) for a,b in E if a in keep and b in keep],o,None,None),(o,set(T),end),M
