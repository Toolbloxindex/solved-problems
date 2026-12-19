"""Small deterministic tests of the finite proof, with an independent conflict check."""
from collections import Counter
from itertools import combinations

assert __debug__
stats = Counter()

def edge(u,v):
    assert u!=v
    return (min(u,v),max(u,v))

def components(G,vertices):
    todo = set(vertices)
    while todo:
        root = min(todo)
        todo.remove(root)
        stack,part = [root],{root}
        while stack:
            a = stack.pop()
            for b in G[a] & todo:
                todo.remove(b)
                stack.append(b)
                part.add(b)
        yield part

def matching(A,U,k):
    if not k:
        return []
    if len(U)<2*k:
        return None
    x = max(sorted(U),key=lambda e:len(A[e]&U))
    if not A[x]&U:
        return None
    for y in sorted(A[x]&U, key=lambda e:(-sum(f[0]==e[0] for f in U),e)):
        z = matching(A,U-{x,y},k-1)
        if z is not None:
            return [(x,y)]+z
    return matching(A,U-{x},k)

def test(E,root=None):
    G = {}
    for u,v in sorted(E):
        assert u<v
        G.setdefault(u,set()).add(v)
        G.setdefault(v,set()).add(u)
    d = len(G[min(G)])
    assert d>=5 and all(len(G[x])==d for x in G)
    assert len(list(components(G,G)))==1
    D = 2*d*(d-1)
    K = D-d+1
    def star(x):
        return {edge(x,y) for y in G[x]}
    Q = {e:set().union(*(star(y) for u in e for y in G[u]))-{e} for e in E}
    assert max(map(len,Q.values()))<=D
    v,C = min(G),set()
    for u in sorted(G):
        ball = {u}|G[u]|set().union(*(G[w] for w in G[u]))
        for F in components(G,G.keys()-ball):
            if len(F)>len(C):
                v,C = u,F
    if root is not None:
        v = root
        ball = {v}|G[v]|set().union(*(G[w] for w in G[v]))
        C, = components(G,G.keys()-ball)
        stats["prescribed root"]+=1
    W = G[v]
    X = set().union(*(G[w] for w in W))-W-{v}
    outside = G.keys()-W-X-{v}
    T = {x for x in X if G[x]&C}
    assert bool(T)==bool(C)
    for a in (G.keys() if root is None else outside)-C-set().union(*(G[u] for u in C)):
        if all(G[w].isdisjoint(C) for w in G[a]):
            assert T<=G[a]|set().union(*(G[w] for w in G[a]))
    R0 = star(v)
    order = sorted(W,key=lambda w:(D-len(Q[edge(v,w)]),w))
    q = [D-len(Q[edge(v,w)]) for w in order]
    c = sum(len(W&G[w]) for w in W)//2
    for i,w in enumerate(order):
        if W&G[w]:
            assert q[i]>=d
        else:
            A = G[w]-{v}
            assert q[i]==c+sum(len(W&G[x])-1 for x in A)+sum(len(A&G[x]) for x in A)//2
    s = max([0]+[j-q[j-1] for j in range(1,d+1)])
    P = {}
    if s:
        j = next(j for j in range(1,d+1) if j-q[j-1]==s)
        lows = set(order[:j])
        assert all(not W&G[w] for w in lows)
        if j==d:
            h = min(W&G[min(T)]) if T else min(W)
        elif j<=2:
            h = min(w for w in W-lows if not W&G[w])
        else:
            h = min(W-lows)
        R = (W if j<=2 else lows)-{h}
        banned = set()
        if C:
            if G[h]&T:
                t = min(G[h]&T)
            else:
                t = min(T)
                assert T<=G[h]|set().union(*(G[w] for w in G[h]))
                z = min(G[h]&G[t])
                assert z not in R
                banned.add(z)
                stats["two-step access"]+=1
            banned.add(t)
        B = {edge(w,x) for w in R for x in (G[w]&X)-banned}
        M = matching({e:B-Q[e]-{e} for e in B},B,s)
        assert M is not None
        for color,(e,f) in enumerate(M,1):
            P[e]=P[f]=color
        stats["positive savings"]+=1
        stats["low rows "+str(j)]+=1
    S = set(R0)
    seq = []
    def append(e):
        assert e not in S and e not in P
        assert len(Q[e]-S)<K
        S.add(e)
        seq.append(e)
    for e in sorted(set().union(*(star(w) for w in W))-S-P.keys()):
        append(e)
    # Spread through the clean component containing the root.
    clean = G.keys()-{x for e in P for x in e}
    active = next(part for part in components(G,clean) if v in part)
    seen,stack = {v},[v]
    while stack:
        u = stack.pop()
        assert star(u)<=S
        for w in sorted(G[u]):
            for e in sorted(star(w)-S-P.keys()):
                append(e)
            if w in clean-seen:
                seen.add(w)
                stack.append(w)
    assert seen==active and C<=seen
    if outside-C:
        stats["secondary exterior"]+=1
    U = {x for x in G if star(x)<=S|P.keys()}
    assert all(x in U or G[x]&U for x in G)
    residual = E-S-P.keys()
    if residual:
        stats["residual edges"]+=len(residual)
    for e in residual:
        assert len(Q[e]-S)<=D-(4*d-4)+len(P)
    for e in sorted(residual):
        append(e)
    colors = dict(P)
    palette = set(range(1,K+1))
    def available(e):
        return palette-{colors[f] for f in Q[e] if f in colors}
    for e in reversed(seq):
        colors[e]=min(available(e))
    for i,w in enumerate(order):
        e = edge(v,w)
        L = available(e)
        assert len(L)>=q[i]+s-i>=1
        colors[e]=min(L)
    assert colors.keys()==E and set(colors.values())<=palette
    # Rebuild conflicts by testing the endpoint condition directly.
    for e,f in combinations(sorted(E),2):
        hit = any(u==w or u in G[w] for u in e for w in f)
        assert hit==(f in Q[e]) and (not hit or colors[e]!=colors[f])
    stats["connected graphs"]+=1
    stats["edges colored"]+=len(E)

def switch(E,n,steps):
    # Deterministic two-edge switches, integer recurrence only.
    state = n+steps
    def pick(k):
        nonlocal state
        state = (state*48271)%2147483647
        return state%k
    E = set(E)
    for _ in range(steps):
        pairs = sorted(E)
        a,b = pairs[pick(len(E))]
        c,d = pairs[pick(len(E))]
        if len({a,b,c,d})<4:
            continue
        if pick(2):
            c,d = d,c
        add = {edge(a,c),edge(b,d)}
        if not E&add:
            E = (E-{edge(a,b),edge(c,d)})|add
    return E

for d in range(5,9):
    test(set(combinations(range(d+1),2)))
    test({(u,v) for u in range(d) for v in range(d,d+d)})
    for n in (2*d+2,4*d,8*d):
        E = {edge(i,(i+j)%n) for i in range(n) for j in range(1,d//2+1)}
        if d%2:
            E.update((i,i+n//2) for i in range(n//2))
        for t in (0,1,3,n//2,n,2*n,4*n):
            test(switch(E,n,t))
    # Three complete bipartite pieces, connected across sparse cuts.
    E = {(a+2*d*i,d+b+2*d*i) for i in range(3) for a in range(d) for b in range(d)}
    for i in range(2):
        a,b = 2*d*i+1,2*d*i+2*d
        E -= {(a,a+d),(b,b+d)}
        E |= {(a,b+d),(a+d,b)}
    test(E)

# Affine incidence graph over the integers modulo 5 and 7. No 4-cycles.
for p in (5,7):
    test({(x*p+(a*x+b)%p,p*p+a*p+b) for a in range(p) for b in range(p)
          for x in range(p)})
for d in range(5,9):
    for n in (d*d,2*d*d):
        for seed in range(4):
            E = {(i,n+(i+j)%n) for i in range(n) for j in range(d)}
            state = seed+1
            L = sorted(E)
            for _ in range(10*len(L)):
                state = (state*48271)%2147483647
                i = state%len(L)
                state = (state*48271)%2147483647
                j = state%len(L)
                a,b = L[i]
                c,f = L[j]
                if (a,f) not in E and (c,b) not in E:
                    E -= {L[i],L[j]}
                    L[i],L[j] = (a,f),(c,b)
                    E |= {L[i],L[j]}
            test(E)

# Prescribed roots only require the distance property, checked above.
for j in (1,2,3):
    E = {(0,i) for i in range(1,6)}
    for i in range(1,6):
        E |= {(i,6+4*min(i-1,j)+k) for k in range(4)}
    X = set(range(6,6+4*(j+1)))
    stubs = [x for x in sorted(X) for _ in range(5-sum(v==x for _,v in E))]
    n = len(stubs)
    E |= {(x,30+k) for k,x in enumerate(stubs)}
    E |= {edge(30+i,30+(i+a)%n) for i in range(n) for a in (1,2)}
    test(E,0)

E = {(0,i) for i in range(1,7)}
groups = {i:list(range(7+5*(i-1),7+5*i)) for i in range(1,7)}
for i in groups:
    E |= {(i,x) for x in groups[i]}
for i,j in [(1,6),(2,3),(4,5)]:
    E |= {(x,y) for x in groups[i] for y in groups[j]}
E |= set(combinations(range(37,44),2))
E -= {(7,32),(8,33),(37,38)}
E |= {(32,33),(7,37),(8,38)}
test(E,0)
assert stats["residual edges"] and stats["two-step access"]
assert all(stats["low rows "+str(j)] for j in range(1,9))
print("Constructive tests",dict(sorted(stats.items())))
