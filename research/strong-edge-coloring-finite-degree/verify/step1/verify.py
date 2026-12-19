"""Finite case checks, rational inequalities and direct conflict witnesses."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import factorial

assert __debug__

# The direct inequalities for matching size s reduce to these lower bounds.
# Verify the borderline degrees and the classification used in the proof.
exceptions = set()
for m in range(4, 101):
    d = m + 1
    assert (m-1)**2 > 2*m and (m-1)*(m-2) > m
    assert 2*m-3 > m and (m-2)**2-2 > 0
    assert 4*d-4-2*d >= d
    if m >= 5:
        assert m*m//2 > 2*m
    for j in range(3, d+1):
        for s in range(1, j+1):
            b = j-s
            r = min(j,m)
            private = r*(m-b)-int(j<d)
            distinct = (r*(2*m-b) - (3 if j<d else 1) + 1)//2
            if private < 2*s or distinct < 2*m+s:
                exceptions.add((m if j<d else 0,j if j<d else 0,s))
                continue
            if j<d and j>=4:
                assert j*(m-j+s)-1-2*s == j*(m-j)+(j-2)*s-1
                assert (j-2)*(2*m+s)-j*j-2 == (j-4)*(j+1)+(j-2)*(2*(m-j)+s-1)
            if j==d:
                assert m*(s-1)-2*s == (m-4)*(s-1)+2*(s-2)
                assert m*(m-5)+(m-2)*s == (m-4)*(m+1)+(m-2)*(s-2)
assert exceptions == {(4,3,1),(4,3,2),(0,0,1)}
print("Matching inequalities through m=100 and exception classes OK")

# In the case m=4, j=5, s=1, n=8 we can drop all outside
# information except one banned point in the fifth row.
count = filtered = 0
masks = range(1,16)
size = [x.bit_count() for x in range(16)]
for xs in combinations_with_replacement(masks,8):
    count += 1
    for bit in (1,2,4,8):
        row = [size[x] for x in xs if x & bit]
        # A missing occurrence would be t, which hits the omitted row.
        if len(row) not in (3,4) or sum(r-1 for r in row)+4-len(row)>4:
            break
    else:
        filtered += 1
        # Every incomparable pair of masks would need an edge.
        assert any(size[x]+sum(bool(x & ~y and y & ~x) for y in xs)>5 for x in xs)
assert count == 319770 and filtered > 0
print("Four-row mask multisets checked", count, "passing row bounds", filtered)

# Smallest constants for the explicit local lemma argument.
base = 240
a, b = Q(21,1280), Q(125,64)
assert Q(159,80)-Q(2,base**2) >= Q(1987,1000)
assert Q(2,1) / Q(1987,1000) <= Q(101,100)
assert Q(2,25)*base-10 > 0  # also 240 > 125
# Taylor through 5 gives a lower bound. After term 6 the ratio is at most 1/7.
lo = sum(Q(1,factorial(i)) for i in range(6))
hi = lo + Q(7,6*factorial(6))
assert Q(8,3)<lo==Q(163,60) and hi < Q(68,25) < 3
assert (1-1/lo)*Q(100,101)>Q(5,8)
missing = Q(1987,1000)**2/2-Q(3,2)-Q(5,base)
assert missing*Q(99,100)*Q(25,68)/2 > Q(82,1000)
assert Q(82-42,1000) == Q(1,25)
assert a==Q(42,1000)*Q(25,64) and b==5*Q(25,64)
assert a-Q(1,80)==Q(1,256) and (2-b)*base >= 2
assert base>=125 and base*a>2*b
assert (Q(base,25)+5)**2/4 > 52
assert Q(base**2,256**2)/(2*(a-b/base))>52
assert Q(8,3)**52 > 12*(2*base**2)**4
# The integer rounding at the junction is covered by the first bound below 240.
assert all(2*d*d-3*d+1 <= 159*d*d//80 for d in range(5,base))
assert [min(2*d*d-3*d+1,159*d*d//80) for d in (5,6,7)]==[36,55,78]
print("Exact LLL and rounding inequalities OK")

def conflict_graph(edges):
    adj = {}
    for u,v in edges:
        assert u!=v and v not in adj.get(u,set())
        adj.setdefault(u,set()).add(v)
        adj.setdefault(v,set()).add(u)
    g = {e:set() for e in edges}
    for e,f in combinations(edges,2):
        if any(u==v or u in adj[v] for u in e for v in f):
            g[e].add(f)
            g[f].add(e)
    return adj,g

def lists(edges,pre,k=20):
    adj,g = conflict_graph(edges)
    assert max(map(len,adj.values()))<=4
    assert set(pre.values())<=set(range(1,k+1))
    assert all(pre[e]!=pre[f] for e in pre for f in g[e] if f in pre)
    return g,{e:set(range(1,k+1))-{pre[f] for f in g[e] if f in pre}
              for e in edges if e not in pre}

# Four independent obstructions in a tree. The names specify the path from the root.
edges,pre = [],{}
for i in range(4):
    row = (i,)
    edges.append(((),row))
    pool = sorted(set(range(1,21))-{2*i+1,2*i+2})
    for j in range(3):
        x = row+(j,)
        edges.append((row,x))
        for h in range(3):
            y = x+(h,)
            pre[x,y]=pool[3*j+h]
            for k in range(3):
                pre[y,y+(k,)]=pool[9+3*h+k]
g,L = lists(edges+list(pre),pre)
for i in range(4):
    row = [((i,),(i,j)) for j in range(3)]
    assert all(L[e]=={2*i+1,2*i+2} and len(g[e])==24 for e in row)
    assert all(f in g[e] for e,f in combinations(row,2))
    assert all(len(g[e].intersection(L))==6 for e in row)
for a,b in combinations(range(1,21),2):
    assert sum({a,b}.isdisjoint({2*i+1,2*i+2}) for i in range(4))>=2
small = {e:color-2*int(color>2*e[0][0]+2) for e,color in pre.items()}
_,L18 = lists(edges+list(small),small,18)
assert all(not L18[e] for e in edges if len(e[0])==1)
print("Tree precoloring OK with four disjoint missing pairs")

# Core K(2,3) with all incident branches colored to depth two.
edges = [(i,j) for i in range(2) for j in range(2,5)]
pre = {}
for i in range(5):
    for k in range(1 if i<2 else 2):
        x = (i,k)
        pre[i,x] = i+1 if i<2 else 3+2*(i-2)+k
        for h in range(3):
            pre[x,(i,k,h)] = 9+h if i<2 else 12+3*k+h
g,L = lists(edges+list(pre),pre)
assert all(f in g[e] for e,f in combinations(edges,2))
assert all(L[e]=={18,19,20} for e in edges)
print("K(2,3) precoloring OK")

# A bare four-cycle with all edges at its vertices left blank.
cycle = [(i,(i+1)%4) for i in range(4)]
rays = [(i,(i,k)) for i in range(4) for k in range(2)]
g = conflict_graph(cycle+rays)[1]
assert [len(g[e]) for e in cycle+rays]==[11]*4+[9]*8
branches = [(x,(x,h)) for _,x in rays for h in range(3)]
leaves = [(x,(x,h)) for _,x in branches for h in range(3)]
whole = conflict_graph(cycle+rays+branches+leaves)[1]
assert [len(whole[e]) for e in cycle+rays]==[23]*4+[24]*8
assert all(g[e]==whole[e].intersection(cycle+rays) for e in cycle+rays)
for group in [cycle]+[rays[i:i+2] for i in range(0,8,2)]:
    for e,f in combinations(group,2):
        assert f in g[e] and g[e]-{f}==g[f]-{e}
assert sum(map(len,g.values()))==2*58
assert 4*7+8*4 >= 58 and sum(range(4,8))+4*(3+4)<58
# These lists satisfy the sizes, independent of realizability.
L = {e:set(range(1,9)) for e in cycle}
L.update({e:set(range(1,6)) if e[0]<2 else set(range(6,11)) for e in rays})
assert all(L[e].isdisjoint(L[f]) or f in g[e] for e,f in combinations(rays,2))
assert all(len(L[e])==5 for e in rays)
print("Four-cycle list obstruction and polynomial degree shortfall OK")

for d in range(3,15):
    sizes = [d//2+(d%2)*(i<2) for i in range(5)]
    edges = [((i,u),((i+1)%5,v)) for i in range(5)
             for u in range(sizes[i]) for v in range(sizes[(i+1)%5])]
    adj,g = conflict_graph(edges)
    assert len(edges)==d*d+(d//2)**2 and max(map(len,adj.values()))==d
    assert all(len(x)==len(edges)-1 for x in g.values())
    edges = [(i,d+j) for i in range(d) for j in range(d)]
    assert all(len(x)==d*d-1 for x in conflict_graph(edges)[1].values())
print("Extremal construction checks OK")
