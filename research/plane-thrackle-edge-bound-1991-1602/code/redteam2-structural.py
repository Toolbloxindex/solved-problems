#!/usr/bin/env python3
"""Exact arithmetic and independent finite fixtures for CURVATURE-BOUND.md."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product


def ck(u, q, a, b):
    slack = 9*u + F(a, 3) - q
    return 23*slack - u - F(5*b, 3)

# Enumerate all six midpoint occupancy choices and high-degree endpoint
# subsets. A gap has either a long opposite or a decagon; independently
# overapproximate all other geometric feasibility to try to falsify (6).
minimum, eq = None, 0
for high, run2, gap in product(range(64), range(8), product(range(3), repeat=3)):
    # gap: 0 = midpoint degree >=3, 1 = degree two and opposite long,
    # 2 = degree two and opposite decagon
    highpairs = [(high >> (2*i)) & 3 for i in range(3)]
    if any(k == 2 and h != 3 for h, k in zip(highpairs, gap)):
        continue
    if high == 0 and run2 == 7 and gap == (1, 1, 1):
        continue  # precisely the good case
    q = run2.bit_count() + sum(F(k, 2) for k in gap)
    # All face charges occur at distinct gaps, with state 1 and no high endpoints.
    b = sum(h == 0 and k == 1 for h, k in zip(highpairs, gap))
    v = ck(F(1, 2), q, high.bit_count(), b)
    assert v >= 0
    minimum = v if minimum is None else min(minimum, v)
    eq += not v
assert minimum == 0 and eq == 3
print('Saturated nongood: exact minimum residual 0, three maximizing placements of one adjacent high-degree pair')

# Nonsaturated, including the onset of the large-length estimates. For the
# affine estimates at and after 18, the slopes of the residual are positive.
for d, u, q in [(12,F(3,2),12), (12,F(5,4),8), (12,F(1),8),
                (12,F(3,4),6), (14,F(5,3),14), (16,F(2),16)]:
    assert ck(u, q, 0, d//2) > 0
for slope, const in [(F(1, 3),-3),(F(3, 4),-10),(F(1, 3),-2)]:
    assert ck(18*slope+const, 18, 0, 9) > 0
    assert ck(2*slope, 2, 0, 1) > 0
for chi, first, values in [(1,100,(123,122)), (2,130,(159,158))]:
    start = 6 if chi == 1 else 11
    hits = []
    for n in range(start, first + 1):
        old, new = F(87*n-90*chi,70), F(1991*n-2058*chi,1602)
        assert old-new == F(n-30*chi,28035)
        if min(old,new).__floor__() < old.__floor__():
            hits.append((n, (old.__floor__(), new.__floor__())))
    assert hits == [(first, values)]
    assert F(1991*start-2058*chi,1602) >= start
print('Nonsaturated residuals, affine slopes, scope thresholds, and first rounded improvements verified')

# Build truncated octahedron independently, using the darts of the bipyramid
# over the 4-cycle. Original vertices 4 and 5 are the poles.
sphere = [tuple(t) for t in [(p, i, (i+1)%4) for p in (4,5) for i in range(4)]]
pplane = [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,4,5),
          (1,2,5),(1,3,4),(1,4,5),(2,3,4),(2,3,5)]

def check_clusters(tri, chi):
    ts = Counter(tuple(sorted(e)) for t in tri for e in combinations(t,2))
    assert set(ts.values()) == {2}
    vv = {v for t in tri for v in t}
    assert len(vv)-len(ts)+len(tri) == chi
    for v in vv:
        link = [set(t)-{v} for t in tri if v in t]
        nbr = Counter(x for e in link for x in e)
        assert set(nbr.values()) == {2}
        seen = {next(iter(nbr))}
        for _ in link:
            for e in link:
                if e & seen:
                    seen |= e
        assert seen == set(nbr)
    eligible = 0
    for q in range(len(tri)+1):
        for picked in combinations(tri,q):
            if max(Counter(v for t in picked for v in t).values(), default=0)>4:
                continue
            eligible += 1
            side = Counter(tuple(sorted(e)) for t in picked for e in combinations(t,2))
            exposed = [e for e,p in side.items() if p==1]
            assert all(n%2==0 for n in Counter(v for e in exposed for v in e).values())
            assert F(q,2) <= F(5*len(exposed),3)+2*chi
    return eligible
print('Triangulation triangle-subset fixtures:', check_clusters(sphere,2), check_clusters(pplane,1))

base_edges = {tuple(sorted(e)) for t in sphere for e in combinations(t,2)}
rot = {i: ((i+1)%4,4,(i-1)%4,5) for i in range(4)} | {4: tuple(range(4)), 5: tuple(reversed(range(4)))}
trunc = [((a,b),(b,a)) for a,b in sorted(base_edges)]
trunc += [((a,b),(a,c)) for a,row in rot.items() for b,c in zip(row,row[1:]+row[:1])]
G = {v: set() for edge in trunc for v in edge}
for j,(a,b) in enumerate(trunc):
    G[j] = {a,b}
    G[a].add(j)
    G[b].add(j)
keys = list(G)
itr = {v:i for i,v in enumerate(keys)}
# Enumerate simple cycles only up to 16 (only these can participate in H16).
cyc = []
for v in G:
    trail = [v]
    def dfs(w):
        for z in G[w]:
            if z == v and len(trail)>=3 and itr[trail[1]] < itr[trail[-1]]:
                cyc.append(frozenset(trail))
            if len(trail)<16 and itr[z]>itr[v] and z not in trail:
                trail.append(z)
                dfs(z)
                trail.pop()
    dfs(v)

def dist(A, B):
    d = deque((v,0) for v in A)
    seen = set(A)
    while d:
        v,n = d.popleft()
        if v in B:
            return n
        for w in G[v]-seen:
            seen.add(w)
            d.append((w,n+1))
    raise AssertionError('disconnected')

size = min(len(A|B)+max(dist(A,B)-1,0) for A,B in combinations(cyc,2))
n = len(G)
m = sum(map(len, G.values()))//2
assert (n,m,size) == (60,72,17) and all(len(c)!=10 for c in cyc)
assert 1602*m == 1991*n-2058*2
print(f'Song equality fixture independently constructed: cycle counts {dict(sorted(Counter(map(len,cyc)).items()))}, minimum two-cycle union with connector = {size}')
