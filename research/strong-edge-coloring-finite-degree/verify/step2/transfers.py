"""Minimum number of single connected two-color interchanges on a fixed exterior."""
from itertools import combinations
assert __debug__

def demo(d):
    m=d-1
    K=2*d*d-3*d
    G={}
    C={}
    parts={}
    blank={}
    swaps=[]
    def link(a,b):
        G.setdefault(a,set()).add(b)
        G.setdefault(b,set()).add(a)
        return a,b
    def see(e,f):
        return any(x==y or y in G[x] for x in e for y in f)
    def verify():
        colors={}
        for e,c in C.items():
            assert 0<=c<K
            assert all(not see(e,f) for f in colors.setdefault(c,[]))
            colors[c].append(e)
    r=2*m*m
    blank[link((0,),(1,))]=r
    for s in (0,1):
        block=set(range(s*m*m,(s+1)*m*m))
        for i in range(m):
            row=(s,i)
            blank[link((s,),row)]=(1-s)*m*m+i
            U=sorted(block)[i*m:i*m+m]
            levels=[U[-1]]+sorted(block-set(U))+list(range(r,K))
            sub=[]
            first=[]
            outside=[]
            for j in range(m):
                x=row+(j,)
                sub.append(link(row,x))
                blank[sub[-1]]=U[j]
                for h in range(m):
                    y=x+(h,)
                    f=link(x,y)
                    C[f]=levels[j*m+h]
                    first.append(f)
                    outside.append(f)
                    for k in range(m):
                        f=link(y,y+(k,))
                        C[f]=(1-s)*m*m+h*m+k
                        outside.append(f)
            parts[row]=outside
            swaps.append((first[0],first[m]))
            for e in sub:
                assert set(range(K))-{C[f] for f in outside if see(e,f)}==set(U[:-1])
            assert all(see(e,f) for e,f in combinations(sub,2))
    verify()
    # Colored edge endpoints in different parts are disjoint and nonadjacent.
    endpoints=[{v for e in out for v in e} for out in parts.values()]
    assert all(not a&b and all(G[x].isdisjoint(b) for x in a)
               for a,b in combinations(endpoints,2))
    assert len(swaps)==2*m
    for e,f in swaps:
        assert C[e]!=C[f] and not see(e,f)
        assert not any(see(g,e) for g in C if g!=e and C[g] in (C[e],C[f]))
        C[e]=C[f]
    C.update(blank)
    assert 2*len(C)==sum(map(len,G.values())) and max(map(len,G.values()))==d
    verify()
for d in range(4,8):demo(d)
print('Edge-centered balls, exact exterior interchange counts 6, 8, 10, 12 OK')
