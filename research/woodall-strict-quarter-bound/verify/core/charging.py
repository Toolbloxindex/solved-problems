"""Finite exact audits of the local counting proof."""
from collections import Counter
from itertools import product
from random import Random
from local import inspect,member
from reserve import contract_mixed,solve,verify
from hunt import gen


def out_reach(G):
    n,E,h,x,y = G
    U = {h}
    for _ in range(n):
        U.update(b for a,b in E if a in U)
    return bool(U&{x,y})


def classify(G,D,t):
    n,E,h,x,y = G
    if not any(len(C)<4 and member(I,h) and not member(I,x) and not member(I,y) for I,C in D):
        return "large", (x,y)
    if out_reach(G) and sum(h in e for e in E)>2:
        return "path", (x,y)
    split = [v for v in set(range(n)).difference([h,x,y])
             if sum(a==v for a,b in E)==2 and sum(b==v for a,b in E)==1]
    small = []
    for I,C in D:
        if member(I,h) and not member(I,x) and not member(I,y):
            free = sum(sum(E[i][0]==v for i in C)==2 for v in split)
            if len(C)-free<=3:
                small.append(C)
    if sum(h in e for e in E)>2 and small and set.intersection(*(set(c) for c in small)):
        return "common", (x,y)
    for o in (x,y):
        if all(len(C)>=4*(max(j1,j2)-1)
               for C,I,j1,j2 in patterns(G,D,t//4+1,(h,o))):
            return "other", (h,o)
    high = [c for I,c in D if not member(I,h) or member(I,x)*member(I,y)]
    if not high:
        return "two", None
    if all(any(E.count(E[i])>=t//4+1 for i in c) for c in high):
        return "parallel", None
    return "outside", (x,y)


def patterns(G,D,k,roots):
    n,E,h,x,y = G
    for I,C in D:
        j1 = sum(not member(I,v) for v in roots)+(k-2)*(1-member(I,h))
        j2 = sum(member(I,v) for v in roots)+(k-2)*int(all(member(I,v) for v in [h,x,y]))
        yield C,I,j1,j2


def staff(G,D,k,roots):
    n = G[0]
    return [(C,z,j,I if z==1 else (1<<n)-1-I)
            for C,I,r,b in patterns(G,D,k,roots) for z,j in [(1,r),(-1,b)] if j]


def laminar_sample(R,rng):
    order = list(range(len(R)))
    rng.shuffle(order)
    P = []
    for i in order:
        C,z,j,U = R[i]
        if j>=2 and all(z!=zz or not (U&V and U&~V and V&~U) for _,zz,_,V,_ in P):
            P.append((C,z,j,U,rng.randrange(1,6)))
    return P


def check(G,t,roots,P):
    if not P:
        return
    n,E,h,x,y = G
    r,s = [[sum(m for C,z,j,U,m in P if a==z and i in C) for i in range(len(E))]
           for a in [1,-1]]
    w = list(map(max,r,s))
    M = max(w)
    phi = [sum(m for C,z,j,U,m in P if member(U,v)) for v in range(n)]
    assert all(abs(r[i]-s[i])==abs(phi[a]-phi[b]) for i,(a,b) in enumerate(E))
    cost = sum((j-1)*m for C,z,j,U,m in P)
    paid = 0
    inc = [[i for i,e in enumerate(E) if v in e] for v in range(n)]
    loss = 0
    for C,z,j,U,m in P:
        A = {v for v in range(n) if v not in [h,x,y] and len(inc[v])==3 and member(U,v)
             and sum(E[i][z<0]==v for i in inc[v])==2 and sum(i in C for i in inc[v])==2}
        V = U-sum(1<<v for v in A)
        assert V and all(z*(member(V,a)-member(V,b))>=0 for a,b in E)
        d = sum(member(V,a)!=member(V,b) for a,b in E)
        assert d==len(C)-len(A)
        paid += len(A)*m
        loss += max(4*(j-1)-d,0)*m
    H = 0
    private = 0
    for v in set(range(n)).difference([h,x,y]):
        if len(inc[v])!=3:
            continue
        H += min(w[i] for i in inc[v])
        sign = 1 if sum(E[i][0]==v for i in inc[v])==2 else -1
        L = r if sign==1 else s
        pair = [i for i in inc[v] if E[i][sign<0]==v]
        e = min(pair,key=L.__getitem__)
        private += max(0,min(w[i] for i in inc[v])-L[e])
    D0 = sum(abs(a-b) for a,b in zip(r,s))
    assert H<=paid+private and private<=D0
    assert 4*cost<=sum(r)+sum(s)-paid+loss
    B = 0
    terminals = 0
    for l in range(1,M+1):
        parent = list(range(n))
        for (a,b),c in zip(E,w):
            if c<l:
                p,q = parent[a],parent[b]
                parent = [p if v==q else v for v in parent]
        N = len(set(parent))
        mh = sum(c>=l for c in w)
        B += mh-N+1
        if N>1:
            for a in set(parent):
                Z = {v for v,p in enumerate(parent) if p==a}
                d = sum((u in Z)!=(v in Z) for u,v in E)
                if Z.intersection([h,x,y]):
                    terminals += max(0,4-d)
                elif d<4:
                    assert d==3 and len(Z)==1
    assert 4*B>=2*sum(w)-H-terminals+2*M
    assert B>cost


def audit():
    rng = Random(197)
    outcome = Counter()
    seen = set()
    lp = Counter()
    for t,i in product((8,12),range(1800)):
        G = gen(t,i)
        if not G or not inspect(G,t):
            continue
        J = contract_mixed(G)
        if J[0]==1:
            outcome[t,"trivial"]+=1
            continue
        D,tags = inspect(J,t)
        how,roots = classify(J,D,t)
        outcome[t,how] += 1
        if roots is None or how=="outside":
            continue
        R = staff(J,D,t//4+1,roots)
        if R:
            for _ in range(3):
                check(J,t,roots,laminar_sample(R,rng))
            if lp[t,how]<8 and repr((J,t)) not in seen:
                cert = solve(*J[:2],R)
                assert verify(*J[:2],R,cert)>0,(J,how,R,cert)
                lp[t,how]+=1
                seen.add(repr((J,t)))
    print("Sufficient tests",sorted(outcome.items()))
    print("Additional exact optima checked",sorted(lp.items()))


if __name__=="__main__":
    audit()
