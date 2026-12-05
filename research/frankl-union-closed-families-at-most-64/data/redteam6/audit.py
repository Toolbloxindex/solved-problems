#!/usr/bin/env python3
"""Independent tests: no imports from the campaign generators/checkers."""
from itertools import combinations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
T = (ROOT/'data/peng62-stage2.txt').read_text()
part = T.split('surviving (g, r, s, e)\n',1)[1].split('Table 1. Layer sizes',1)[0]
up = {17:set(), 18:set()}
b = None
for line in part.splitlines():
    m = re.match(r'\s+\(\d+, (17|18), \d+\)', line)
    if m: b=int(m[1]); line=line[m.end():]
    up[b].update(tuple(map(int,s)) for s in re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)',line))
assert len(up[17])==22 and len(up[18])==6
R = (ROOT/'data/renaud91.txt').read_text()
small = [0,0]+list(map(int,R.split('q>{n)                ',1)[1].splitlines()[0].split()))
assert (small[6],small[12],small[13],small[14],small[15])==(4,7,8,8,8)
print('Primary table: independently parsed 22/6 tag tuples and Renaud shifted row',small)

# Independently run all layers within the actual upper bounds of the full layers.
# Algebra arranged around defects a=31 minus point's degree and pair distance.
# The local rank test asks for enough distinct binary restrictions to separate
# each side after allowing h dimensions to count twice.
seen={}
for d in range(13,17):
    for cap in range(17,33-d):
        for j in range(d,32-cap):  # j=d-1 is excluded separately on paper
            private_t=31-j
            defect_p=private_t-cap
            max_rank={17:7,18:8}[cap]
            pre, post = set(), set()
            for e in range(1,j-d+3):
                for r,s in product(range(private_t+1),range(cap+1)):
                    g=32-e-r-s
                    if not 1<=g<=32-cap: continue
                    if e+r>cap or e+s>cap: continue
                    if r+e<3 or s+e<(6-defect_p)//2: continue
                    if not defect_p and r>s: continue
                    if r and s:
                        # Enumerate how the ordinary dimensions could be shared.
                        feasible = any(2**(i+h)>=r and 2**(k+h)>=s
                            for h in range(e) for i in range(max_rank-1-h)
                            for k in [max_rank-2-i-h])
                        if not feasible: continue
                        if e==1:
                            limits=[]
                            for n,m,defect in ((r,s,defect_p),(s,r,0)):
                                if n>=2:
                                    if m+d-1>(57-defect)//2: break
                                    if m+1+small[n]>cap: break
                                    limits.append(cap-m-2)
                            else:
                                if max([cap-r-s-1]+limits)>=small[g]:
                                    limits=None
                            if limits is not None: continue
                    q=(g,r,s,e); pre.add(q)
                    transfers = set()
                    if g>1: transfers.add((g-1,r,s,e))
                    if r>1: transfers.add((g,r-1,s,e))
                    if s>1: transfers.add((g,r,s-1,e))
                    transfers |= {(a,c,b,f) for a,b,c,f in transfers}
                    if not transfers & up[cap]: post.add(q)
            key=d,cap,j; seen[key]=post
            print(key,len(pre),len(post),'e values:',sorted({q[3] for q in post}))
            if len(post)<=2: print(' residual:',sorted(post))
assert [len(seen[k]) for k in [(13,17,13),(13,17,14),(13,18,13),(14,17,14)]]==[1,43,44,0]
assert seen[13,17,13]=={(15,15,0,2)}
assert {q[3] for q in seen[13,17,14]}=={3}
assert {q[3] for q in seen[13,18,13]}=={2}
for cap,j in [(17,14),(18,13)]:
    path=ROOT/f'data/stage3/final/13-{cap}-{j}.cells'
    assert seen[13,cap,j]=={tuple(map(int,l.split(','))) for l in path.read_text().splitlines()}

# Direct cap-four stress test: enumerate the entire fourth-dimensional lattice
# (3 normalized nonexceptional coordinates + exceptional coordinate), not just
# the five present fibres. Do not assume the empty set exists in the full family.
feasible=[]
for n in range(7,17):
    counts=set()
    for rows in combinations(range(16),n):
        high=sum(m>=8 for m in rows)
        if high<7: continue
        if max(sum(bool(m & bit) for m in rows) for bit in (1,2,4))>4: continue
        if any(a|b not in rows for a,b in combinations(rows,2)): continue
        counts.add((high,n-high))
    feasible.extend(sorted(counts))
assert feasible and max(a+b for a,b in feasible)==9
print('All cap-four normalized candidate fibre sizes (present>=7):',feasible)

# Integer cap/size pairing, including the e=1 cut for size >32 and varying
# smaller-layer sizes; then the projected half-majority test and g(6)=4.
for h in range(32,64):
    for g in range(7):
        for r,s in combinations(range(1,20),2):
            if g+r+s+1==h and s+1<=19:
                assert 1+s+(r+1)//2>19
        for r in range(1,19):
            if g+2*r+1==h: assert 1+r+(r+1)//2>19
    cap=18 if h==32 else 19
    pairs=[]
    for s in range(1,cap-1):
        for r in range(1,s+1):
            g=h-2-r-s
            if not 0<=g<=6: continue
            a=s-cap+6
            assert 0<=a<=4 and r>=12-a
            if a:
                floor=(r+1)//2
                assert max((floor+1)//2,4 if floor>=6 else 0)>cap-s-2
            else:
                assert r>=12 and cap-s-2==4
                pairs.append((r,s,g))
    if pairs: print('Endgame:',h,cap,pairs)
print('Independent table, fibre and boundary checks passed')
