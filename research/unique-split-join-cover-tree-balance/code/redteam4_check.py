#!/usr/bin/env python3
"""Independent color-word oracle: choose positions of the two side chains.
No graph builder, ideals recurrence, or topological-sort routine is imported.
The base color is the spine plus the endpoint grafts; each internal T order
has exactly the same accepted color words. Work from the theorem's labels.
"""
import csv
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from pathlib import Path


def recount(B, sizes, forks=(False,)*4, slot_test=False):
    a,u,l,d = sizes
    n = B+1+sum(sizes)
    groups = []
    k = B+1
    for size, fork, at_start in zip(sizes, forks, (True, False, True, False)):
        order = tuple(range(k,k+size)); k += size
        if not fork:
            groups.append([order]); continue
        assert size >= 3
        j = 0 if at_start else size-3
        low, high, iso = order[j:j+3]
        groups.append([order[:j]+t+order[j+3:] for t in
                       ((iso,low,high),(low,iso,high),(low,high,iso))])
    colors = [A+tuple(range(B+1))+D for A,D in product(groups[0],groups[3])]
    layouts = list(product(colors,groups[1],groups[2]))
    p = [[0]*n for _ in range(n)]
    E = words = 0
    q = [0]*(a+2)
    qX = [0]*(a+u+2)
    universe = tuple(range(n))
    for U in combinations(universe,u):
        others = tuple(i for i in universe if i not in U)
        for L in combinations(others,l):
            base = tuple(i for i in others if i not in L)
            if U[0] < base[a] or L[-1] > base[a+B]:
                continue
            words += 1
            if slot_test:
                assert l == 1
                q[sum(i < L[0] for i in base[:a+1])] += 1
                qX[sum(i < L[0] for i in base[:a+1]+U)] += 1
            for layout in layouts:
                order = [None]*n
                for places, labels in zip((base,U,L),layout):
                    for i,v in zip(places,labels):
                        order[i] = v
                E += 1
                for i,j in combinations(order,2):
                    p[i][j] += 1
    assert E == words*len(layouts)
    assert all(p[i][j]+p[j][i]==E for i,j in combinations(range(n),2))
    delta = max(F(min(p[i][j],p[j][i]),E) for i,j in combinations(range(n),2))
    assert delta > F(1,3)
    return E,p,delta,q,qX


ROOT = Path(__file__).resolve().parents[1]
expected = ({(a,1,1,d) for a,d in product(range(2),repeat=2)} |
            {(a,4,1,0) for a in range(3)} | {(0,1,4,d) for d in range(3)} |
            {(0,4,4,0)})
with (ROOT/'data/stage4-residual.csv').open(newline='') as f:
    for r in csv.DictReader(f):
        sizes = tuple(int(r[k]) for k in ('a','u','l','d'))
        expected.remove(sizes)
        E,p,delta,_,_ = recount(2,sizes,(False,sizes[1]==4,sizes[2]==4,False))
        x,y = int(r['x']),int(r['y'])
        assert (E,p[x][y],p[y][x],delta) == (int(r['extensions']),int(r['x_before_y']),
                                           int(r['y_before_x']),F(r['delta']))
        assert E < 3*p[x][y] < 2*E
        print(f'residual {sizes}: witness ({x},{y})={p[x][y]}/{E}; delta={delta}')
assert not expected

for B,sizes,forks in [
    (1,(1,1,1,0),(False,False,False,False)),
    (1,(3,3,1,3),(True,True,False,True)),
    (1,(2,3,1,0),(False,True,False,False)),
    (2,(2,4,1,0),(False,True,False,False)),
    (2,(3,1,1,3),(True,False,False,True)),
    (3,(3,1,1,3),(True,False,False,True)),
    (3,(6,1,1,4),(True,False,False,True)),
    (9,(3,1,1,3),(True,False,False,True)),
]:
    E,p,delta,q,qX = recount(B,sizes,forks,slot_test=True)
    a,u,l,d = sizes
    if B == 1:
        assert qX[0] == qX[1] == qX[2] and qX[3] > 0
        assert list(reversed(sorted(qX))) == qX
        print(f'B=1 {sizes}: X slot masses {qX} (word counts); delta={delta}')
    elif B == 2:
        assert q[0] == q[1] == q[2] and q[-1] > 0
        assert list(reversed(sorted(q[:-1]))) == q[:-1]
        print(f'B=2 {sizes}: A,s slot masses {q} (word counts); delta={delta}')
    else:
        M,N = a+B+1,d+B+1
        assert E == (M*N+B)* (3 if forks[0] else 1) * (3 if forks[-1] else 1)
        y = B+1+a+u
        for rank,v in enumerate(range(B+1),a+1):
            assert F(p[y][v],E)==F(N*rank+max(0,rank-a-1),M*N+B)
        if forks[0]:
            lo,hi,iso = range(B+1,B+4)
            assert [F(p[y][v],E) for v in (lo,iso,hi)] == [F(j*N,3*(M*N+B)) for j in (4,6,8)]
        print(f'B={B} {sizes}: n={B+1+sum(sizes)}, extensions={E}; gaps and real-T counts match; delta={delta}')

# In beta(2,10), k-th raw moment is (2)_k / (12)_k.
# Independently expand the binomial count of R-threshold successes among 4 draws.
def mom(k):
    return F(prod(range(2,2+k)),prod(range(12,12+k)))
def exactly(j):
    return comb(4,j)*sum((-1)**i*comb(4-j,i)*mom(j+i) for i in range(5-j))
cut = F(2,3)*exactly(1)+sum(exactly(j) for j in range(2,5))
assert cut == F(302,819) > F(1,3)
print(f'independent binomial/beta moment cutoff {cut}')

# Scope test for Ma CP80: the induced five-point subdivided N is prime.
less = {(0,1),(1,2),(0,2),(0,3),(4,2)}  # s,v1,t,x,y
witnesses = 0
for k in (2,3,4):
    for block in combinations(range(5),k):
        assert any(len({(int((v,b) in less)-int((b,v) in less)) for b in block}) > 1
                   for v in set(range(5))-set(block))
        witnesses += 1
print(f'CP80 scope test: all {witnesses} candidate proper nonsingleton modules fail in the subdivided N')
