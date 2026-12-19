"""Small independent checks of reductions and probabilistic ingredients."""
from fractions import Fraction as F
from itertools import combinations,product
from math import factorial
from pathlib import Path
import ast
assert __debug__
assert F(2718,1000)<sum(F(1,factorial(i)) for i in range(8))<3
for d in range(4,8):
    K=2*d*d-3*d
    for t in range(1,d):
        assert (d-2)*d+(t-2)*(d-1)+t-1<K
        cap=t*(d-1)
        n=K-t
        assert n+1>2*cap or (n+1==2*cap and cap**2>t*(d-1)**2)
    assert 2*d-3+(d-3)==3*(d-2)
    assert 3*d-4>=4*(d-3)
    # A two-level tree ball with an arbitrary exterior, at D-d.
    m=d-1
    assert K-2*m*m==m-1
    assert K>=d*(m-1)
    assert d-2>=2
    # Stronger targets at a degree d-1 vertex, before any star edge.
    D=2*d*m
    assert [(K-i)-(D-d-(d-2)) for i in range(3)]==[d-2,d-3,d-4]
print('Cut, clique and tree inequalities OK')

def local(d):
    # Graphs in this test are regular. Count inside the entire conflict graph
    # and also after deleting an arbitrary deterministic part of each neighborhood.
    m=d-1
    graphs=[({(u,v) for u in range(d) for v in range(d,2*d)},True),
            (set(combinations(range(d+1),2)),False),
            ({(x*d+(a*x+b)%d,d*d+a*d+b) for a,b,x in product(range(d),repeat=3)},True)]
    if not d%2:
        q=d//2
        graphs.append(({tuple(sorted((i*q+x,(i+1)%5*q+y))) for i in range(5)
                        for x,y in product(range(q),repeat=2)},False))
    for edges,bip in graphs:
        g={}
        for u,v in edges:
            g.setdefault(u,set()).add(v)
            g.setdefault(v,set()).add(u)
        def sees(e,f):
            return any(a==b or a in g[b] for a in e for b in f)
        Q={e:{f for f in edges if e!=f and sees(e,f)} for e in edges}
        for e in sorted(edges)[:3]:
            u,v=e
            X=(g[u]|g[v])-{u,v}
            I=sum(x in X and y in X for x,y in edges)
            assert len(Q[e])==d*len(X)-I
            for step in (1,2,3):
                N=set(sorted(Q[e])[::step])
                c=len(N)
                h=max(2*d*m-len(Q[f]) for f in N)
                M=len(Q[e])-c
                A=(2 if bip else 4)*d*d
                R={x:{y for y in g[x]-X if tuple(sorted((x,y))) in N} for x in X}
                t={y:sum(y in R[x] for x in X) for y in g.keys()-X}
                B=sum(z*(len(g[y]&X)-1) for y,z in t.items())
                B0=sum(z*(z-1) for z in t.values())
                C=sum(map(len,R.values()))
                assert B*B<=A*(B+C*h)
                assert B>=B0>=B-M*d
                assert sum(len(Q[f]&N) for f in N)*2*C*A*m<=(
                    4*I*d*d*C*A*m+6*d*(C+B)*C*A*m-2*(C+B)**2*A*m
                    -2*B0**2*C*m-C**3*A)
for d in range(4,8):local(d)
print('Direct neighborhood counts OK')

# Degree moment inequality for every labeled graph of order six.
n=6
pairs=list(combinations(range(n),2))
for mask in range(1<<len(pairs)):
    deg=[0]*n
    for i,(a,b) in enumerate(pairs):
        if (mask>>i)&1:
            deg[a]+=1
            deg[b]+=1
    M=mask.bit_count()
    assert sum(x*x for x in deg)*(n-1)<=M*(n-2)*(n-1)+2*M*M
# Check the insertion envelope at its linear endpoints.
def weight(s,x):
    a,b=[(380,150),(480,145),(550,135)][min(s,4)-2]
    return (a+b*x)/1000
for x in [F(0),F(212,100)]:
    for s in (2,3,4):
        assert weight(s,x)<= [F(70,100),F(79,100),F(84,100)][s-2]
        assert weight(s,x)<=weight(s+1,x)
        assert (s-1)*weight(s+1,x)<=(s+1)*weight(s,x)
        assert 2*weight(s+1,x)<=3*weight(2,x)
# Two independent batches. The earlier palette blocks both first occupants
# via a common external competitor in the finite 3-vertex path test.
for k in range(2,7):
    total=hits=0
    for first in product(range(k),repeat=3):
        for second in product(range(k),repeat=3):
            total+=1
            # A deliberately simple all-conflicts-discarded rule.
            left,mid,right=first
            keep1=left!=mid
            keep2=right!=mid
            keep0=keep1 and keep2
            left2,mid2,right2=second
            hits+=int((keep1 and keep2 and left==right) or
                      (not keep1 and not keep2 and not keep0 and left2==right2!=mid2))
    assert F(hits,total)==F(k-1,k*k)*(1+F(1,k*k))
print('Moment and insertion checks, two-round path enumeration OK')

# Verify benchmark table rows for d in {4..240}.
BENCHMARK_ROWS = [
    (4, 21, 21, 20), (5, 37, 36, 34), (6, 57, 55, 52), (7, 84, 78, 74),
    (8, 112, 105, 100), (9, 144, 136, 130), (10, 180, 171, 164),
    (12, 264, 253, 244), (17, 544, 527, 514), (18, 612, 594, 580),
    (19, 684, 665, 650), (20, 760, 740, 724), (25, 1200, 1175, 1154),
    (33, 2112, 2079, 2050), (34, 2244, 2207, 2180), (39, 2964, 2905, 2889),
    (100, 19800, 19100, 19000), (240, 114720, 110016, 109440),
]
for d, external, new, bip in BENCHMARK_ROWS:
    D = 2 * d * (d - 1)
    assert external == {4: 21, 5: 37, 6: 57}.get(d, D)
    assert new == (21 if d == 4 else min(D - d + int(d < 17), 191 * d * d // 100))
    assert bip == min(D - 2 * d + 4, 19 * d * d // 10)
assert 2 * 4 * 5 - 2 * 4 - 2 * 5 + 4 == 26
print('Benchmark table arithmetic OK')
