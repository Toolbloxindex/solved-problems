"""Constructive checks. All tie breaking uses integer labels."""
from collections import Counter
from itertools import combinations
assert __debug__
stats=Counter()

def edge(x,y):
    assert x!=y
    return (min(x,y),max(x,y))

def graph(E):
    G={}
    for x,y in E:
        assert x<y
        G.setdefault(x,set()).add(y)
        G.setdefault(y,set()).add(x)
    return G

def see(G,e,f):
    return any(x==y or y in G[x] for x in e for y in f)

def check(G,E,C,K):
    assert E==C.keys()
    assert all(0<=c<K for c in C.values())
    # Independent endpoint test within each color.
    groups={}
    for e,c in C.items():
        groups.setdefault(c,[]).append(e)
    for group in groups.values():
        for e,f in combinations(group,2):
            assert not see(G,e,f)
    stats['colored edges']+=len(E)

def bip(E,a,b):
    # A has negative labels. The initial degrees can be below either cap.
    assert a>=b>=2
    G=graph(E)
    assert all(x<0<=y and len(G[x])<=a and len(G[y])<=b for x,y in E)
    cols=[[] for i in range(b)]
    for y in G:
        if y>=0:
            rows=sorted(G[y])
            cols[0].append((rows[0],y))
            if len(rows)>1:
                cols[-1].append((rows[-1],y))
                for i,x in enumerate(rows[1:-1],1):
                    cols[i].append((x,y))
    C={}
    offset=0
    for i,edges in enumerate(cols):
        H={e:set() for e in edges}
        for e,f in combinations(edges,2):
            if see(G,e,f):
                H[e].add(f)
                H[f].add(e)
        if i==0 or i==b-1:
            order=sorted(edges,reverse=bool(i))
            size=a
        else:
            size=2*a-2
            left=set(edges)
            order=[]
            while left:
                e=min(left,key=lambda f:(len(H[f]&left),f))
                assert len(H[e]&left)<size
                order.append(e)
                left.remove(e)
            order.reverse()
        for e in order:
            used={C[f] for f in H[e] if f in C}
            C[e]=next(c for c in range(offset,offset+size) if c not in used)
        offset+=size
    assert offset==2*a*b-2*a-2*b+4
    check(G,E,C,offset)
    stats['bipartite']+=1

def pack(d):
    # Rows w=1,...,d, each with a private point in each of m columns.
    # Join the points of each column into a clique.
    m=d-1
    def point(w,j):return d+1+(w-1)*m+j
    rows=range(1,d+1)
    E={(0,w) for w in rows}
    E.update((w,point(w,j)) for w in rows for j in range(m))
    for j in range(m):
        E.update(combinations([point(w,j) for w in rows],2))
    G=graph(E)
    assert all(len(N)==d for N in G.values())
    D=2*d*m
    K=D-d
    roots={(0,w) for w in rows}
    def Q(e):
        a,b=e
        return {edge(u,v) for u in G[a]|G[b] for v in G[u]}-{e}
    assert all(len(Q(e))==D for e in roots)
    if d==4:
        indices=[range(1,4),range(2,5),range(1,3)]
    else:
        indices=[range(1,d),range(d-3,d+1)]
    P={}
    for c,I in enumerate(indices):
        for w in I:
            e=w,point(w,(w-1+c)%m)
            assert e not in P
            P[e]=c
    assert len(P)-len(indices)==d+1
    if d>=5:assert max(sum(w in e for e in P) for w in rows)<=m//2
    C=dict(P)
    for w in rows:
        free=[j for j in range(m) if (w,point(w,j)) not in P]
        if not free:
            assert d==4
            continue
        # The two edges can use any two distinct columns.
        pair=[edge(point(w,j),point(1+w%d,j)) for j in range(2)]
        assert not see(G,*pair) and not set(pair)&C.keys()
        used={C[f] for e in pair for f in Q(e) if f in C}
        c=next(i for i in range(K) if i not in used)
        C.update(dict.fromkeys(pair,c))
    S=set(roots)
    order=[]
    for group in (sorted(e for e in E if 1<=e[0]<=d),sorted(e for e in E if e[0]>d)):
        for e in group:
            if e in C:continue
            outside=Q(e)-S
            cost=len(outside-C.keys())+len({C[f] for f in outside if f in C})
            assert cost<K
            S.add(e)
            order.append(e)
    assert S|C.keys()==E
    for e in order[::-1]+sorted(roots):
        used={C[f] for f in Q(e) if f in C}
        C[e]=next(i for i in range(K) if i not in used)
    check(G,E,C,K)
    stats['reserved stars with larger classes']+=1

def perfect_code(d):
    # Two independent roots. Their neighborhoods form a crown graph.
    A=list(range(1,1+d))
    B=list(range(1+d,1+2*d))
    E={(0,x) for x in A}|{(y,1+2*d) for y in B}
    E.update((x,y) for x in A for y in B if y-x!=d)
    G=graph(E)
    C={}
    base=2*(d-1)*(d-2)+1
    K=base+2*d-1
    for e in sorted(E,key=lambda e:(0 in e or 1+2*d in e,e)):
        used={C[f] for f in C if see(G,e,f)}
        palette=range(base,K) if 0 in e or 1+2*d in e else range(base)
        C[e]=next(i for i in palette if i not in used)
    check(G,E,C,K)
    stats['perfect codes']+=1

def suite():
    for mask in range(1<<16):
        bip({(-1-i//4,i%4) for i in range(16) if mask>>i&1},4,4)
    for a,b in [(4,4),(5,4),(5,5),(6,4),(7,6),(8,8),(10,4),(12,9)]:
        bip({(-x-1,y) for x in range(b) for y in range(a)},a,b)
        for t in (3,7):
            pairs=[(-x-t0*b-1,y+t0*a) for t0 in range(t) for x in range(b) for y in range(a)]
            E=set(pairs)
            state=101
            for _ in range(12*len(E)):
                state=state*48271%2147483647
                i=state%len(E)
                state=state*48271%2147483647
                j=state%len(E)
                x,y=pairs[i]
                u,v=pairs[j]
                if (x,v) not in E and (u,y) not in E:
                    E.remove(pairs[i])
                    E.remove(pairs[j])
                    pairs[i],pairs[j]=(x,v),(u,y)
                    E.update([pairs[i],pairs[j]])
            bip(E,a,b)
            bip(set(pairs[::2]),a,b)
    for p in (5,7,11):
        bip({(-1-x*p-(s*x+t)%p,s*p+t) for s in range(p) for x in range(p) for t in range(p)},p,p)
    for d in (4,5,6,7,8,17,18,19,20,23,33):
        perfect_code(d)
        pack(d)
    print("Constructive suite",dict(stats))
if __name__=='__main__':suite()
