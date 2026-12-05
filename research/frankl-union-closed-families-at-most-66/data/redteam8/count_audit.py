"""Independent arithmetic and no-eight-hit spot audit from the stated inequalities."""
from collections import defaultdict
from itertools import product, combinations
from pathlib import Path
import ast

rho=(0,1,2,2,3,4,4,4,5,6,7,7,8,8,8,8,9,10)
F=lambda n: max((n+1)//2,rho[min(17,n-1)]) if n>1 else 0
close=lambda masks: all(u|v in masks for u,v in combinations(masks,2))

def shapes(e):
    for h in range(e):
        top=(1<<h)-1
        for d0 in combinations(range(top),e-1):
            d=set(d0)|{top}
            if not close(d): continue
            # Avoiding union on the 11 layer, and distinct ones for each hole.
            miss=[{u for u in d if not u&(1<<i)} for i in range(h)]
            if any(not x for x in miss): continue
            tops=[]
            for group in miss:
                t=0
                for u in group: t|=u
                tops.append(t)
            if len(set(tops))==h: yield h,d

def powerset(items):
    for j in range(1,len(items)+1):
        yield from combinations(items,j)

def capacities(e):
    out=set()
    for h,d in shapes(e):
        eligible=tuple(u for u in range(1<<h) if {u|a for a in d}<=d)
        candidates=list(powerset(eligible))
        for a,b in product(candidates,repeat=2):
            if {u|v for u,v in product(a,b)}<=d: out.add((len(a),len(b)))
    return {x for x in out if not any(x!=y and all(a<=b for a,b in zip(x,y)) for y in out)}

weighted=(0,1,3,5,7,10)
one=(2,3,5,6,9,10)

D=Path(__file__).resolve().parents[1] / 'stage7'

def read_table(name):
    out={}
    for line in (D/name).read_text().splitlines():
        if line.startswith('('):
            key=ast.literal_eval(line.split(')')[0]+')')
            out[key]=set()
        else:
            out[key].add(tuple(map(int,line.split())))
    return out

raw=defaultdict(set)
cap={e:capacities(e) for e in (3,4)}
for d in range(13,17):
    for b,j in product(range(17,21),range(12,16)):
        if not (b<=33-d and d-1<=j<=32-b): continue
        rows=raw[d,b,j]
        for g,a,z,e in product(range(1,34-b-F(33-b)),range(1,33-j),range(1,b+1),range(1,j-d+3)):
            n=g+a+z+e
            if n<33: continue
            c=b if n==33 else 33-d
            if max(a,z)+e>c: continue
            q=2**(e-1)
            if a>q and 2*(z+e+d-2)>27+b+j: continue
            if z>q and 2*(a+e+d-2)>59: continue
            r,s=sorted((a,z))
            u,v=c-s-e,c-r-e
            if F(-(-r//q))>u or F(-(-s//q))>v: continue
            if e==2 and ((u<=5 and r>one[u]) or (v<=5 and s>one[v])): continue
            if e>=3:
                def passed(q1,k,m): return k>5 or q1<2 or m<=weighted[k]+q1
                if not any(passed(q1,u,r) and passed(q2,v,s) for q1,q2 in cap[e]): continue
            rows.add((n,c,g,r,s,e))
for key in sorted(raw):
    want=read_table("tuples.txt").get(key,set())
    if raw[key]!=want: print(key,"additional",sorted(raw[key]-want),"missing",sorted(want-raw[key]))
assert len(raw)==20 and raw==read_table('tuples.txt')
print('Raw tuples matched at all twenty initial triples; total',sum(map(len,raw.values())))
obstructions={(19,11,12),(20,11,13),(20,12,12)}
left={key:{row for row in rows if not(row[-1]==3 and (row[1],*row[3:5]) in obstructions)} for key,rows in raw.items()}
assert left==read_table('tuples-after-private.txt')
assert sorted(key for key,rows in left.items() if rows)==[(13,17,13),(13,17,14),(13,17,15)]
assert all(g==8 and e>=2 for key in [(13,17,13),(13,17,14)] for _,_,g,_,_,e in left[key])
assert {row for row in left[13,17,14] if row[-1]==2}=={(34,20,8,12,12,2)}
assert {row for row in left[13,17,15] if row[0]==33}=={(33,17,8,8,13,4)}
print('Post-private tuples, j=13/14 split, and sole degree-32 boundary matched')

# At that single boundary, check the 13-row side directly in the product
# of the regular 2-cube and every possible four-trace hole family.
n_tests=0
for h,d in shapes(4):
    if h!=3: continue
    universe=[(m<<3)|t for m,t in product(range(4),sorted(d))]
    for rs in combinations(universe,13):
        n_tests+=1
        if all(sum(bool(s&(1<<i)) for s in rs)<=5 for i in (3,4)):
            assert not close(set(rs)), (d,rs)
assert n_tests>0
print('Independent degree-32 final-fibre audit: 0 witnesses over',n_tests,'candidate layers')
