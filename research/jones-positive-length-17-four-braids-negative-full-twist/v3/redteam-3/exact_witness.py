"""Independent exact witness: short descending skein + left Hecke, and Z[r] characters."""
from collections import Counter
from functools import cache
from pathlib import Path
from itertools import product
import json
import subprocess
import sys

def strands(w):
    p = list(range(4))
    crossed = set()
    for g in w:
        i = abs(g)-1
        a,b = p[i:i+2]
        crossed.add(frozenset((a,b)))
        p[i:i+2] = b,a
    return tuple(p), len(crossed) == len(w)

# Short positive permutation braid spellings, constructed by a physical crossing test.
ID = tuple(range(4))
spelling = {}
for n in range(7):
    for w in product((1,2,3), repeat=n):
        p,simple = strands(w)
        if simple:
            spelling.setdefault(p,w)
assert len(spelling) == 24

@cache
def bad_crossing(w):
    paths = [[] for _ in range(4)]
    p = list(range(4))
    for j,g in enumerate(w):
        i = abs(g)-1
        a,b = p[i:i+2]
        paths[a].append((j,g>0)); paths[b].append((j,g<0))
        p[i:i+2] = b,a
    end = [p.index(i) for i in range(4)]
    seen, crossings = set(),set()
    circles = 0
    for a in range(4):
        if a in seen:
            continue
        circles += 1
        while a not in seen:
            seen.add(a)
            for j,over in paths[a]:
                if j not in crossings and not over:
                    return j,0
                crossings.add(j)
            a = end[a]
    return None,circles

def shift(p, i, j, c=1):
    return Counter({(g+i,h+j): k*c for (g,h),k in p.items()})

def prune(p):
    return {e:c for e,c in p.items() if c}

@cache
def skein(w):
    j,circles = bad_crossing(w)
    if j is None:
        p = {(0,0):1}
        for _ in range(circles-1):
            q = shift(p,-1,-1); q.update(shift(p,1,-1,-1)); p = prune(q)
        return p
    sign = 1 if w[j]>0 else -1
    q = shift(skein(w[:j]+(-w[j],)+w[j+1:]),2*sign,0)
    q.update(shift(skein(w[:j]+w[j+1:]),sign,1,sign))
    return prune(q)

@cache
def simple_trace(p):
    w = spelling[p]
    return shift(skein(w),-len(w),0)

@cache
def left_product(g,p):
    return strands((abs(g),)+spelling[p])[0]

def homfly(w):
    terms = {(ID,0):1}
    for g in reversed(w):
        q = Counter()
        for (p,z),c in terms.items():
            s = left_product(g,p)
            goes_up = len(spelling[s])>len(spelling[p])
            assert abs(len(spelling[s])-len(spelling[p])) == 1
            q[s,z] += c
            # T_i*T_p for a length descent has a +z term; inverse subtracts z T_p.
            q[p,z+1] += c * (int(not goes_up)-int(g<0))
        terms = prune(q)
    wri = sum(1 if g>0 else -1 for g in w)
    q = Counter()
    for (p,z),c in terms.items():
        q.update(shift(simple_trace(p),wri,z,c))
    return prune(q)

def eye(n):
    return [[{0:1} if i==j else {} for j in range(n)] for i in range(n)]

def mul(x,y):
    n = len(x)
    z = [[Counter() for _ in range(n)] for _ in range(n)]
    for i,j,k in product(range(n),repeat=3):
        for (a,c),(b,d) in product(x[i][k].items(),y[k][j].items()):
            z[i][j][a+b] += c*d
    return [[prune(p) for p in row] for row in z]

def block(w,n):
    x = eye(n)
    for g in w:
        y = eye(n)
        i = g-1 if n==3 else int(g==2)
        y[i][i] = {2:-1}
        for j in range(n):
            if abs(j-i)==1:
                y[i][j] = {1:1}
        x = mul(x,y)
    return x

def trace(x):
    p = Counter()
    for i in range(len(x)):
        p.update(x[i][i])
    return prune(p)

DELTA = (1,2,3,1,2,1)
assert block(DELTA,3) == [[{4:-1} if i==2-j else {} for j in range(3)] for i in range(3)]
assert block(DELTA,2) == [[{6:1} if i==j else {} for j in range(2)] for i in range(2)]

def jones(b,k):
    assert len(b)-12*k==5
    y = Counter({i:1 for i in range(-4,5,2)})
    for i in (-2,0,2):
        y.update({j+i-8*k:c for j,c in trace(block(b,3)).items()})
    y.update({j-12*k:c for j,c in trace(block(b,2)).items()})
    y = Counter({j+6:c for j,c in prune(y).items()})
    v = {}
    upper = max(y)
    for i in range(min(y),upper+1):
        c = y[i]
        if c:
            assert i%2==0 and i+2<=upper
            v[i//2] = c
            y[i+2] -= c
    return v

b = (1,)*39 + (2,3)
w = b + tuple(-g for g in reversed(DELTA))*6
for sample in ((1,2,3),(1,1,1,2,3),(-1,-1,-1,2,3),(1,3,2,-3),()):
    assert homfly(sample)==skein(sample), sample
P,J = homfly(w),jones(b,3)
root = Path(__file__).resolve().parent.parent
receipt = json.loads((root/'data/stage3/witness.json').read_text())
assert ([i+1 for i in strands(w)[0]]) == receipt['permutation'] == [2,3,4,1]
assert P == {(i,j): c for i,j,c in receipt['homfly_terms']}
assert J == dict(receipt['jones_terms'])
assert (min(i for i,j in P),max(i for i,j in P),max(j for i,j in P)) == (2,8,44)
assert (min(J),J[-13],max(J)) == (-13,-1,29)
print('HOMFLYPT',len(P),'nonzero coefficients; v=(2,8); top z=44:',{i:c for (i,j),c in P.items() if j==44})
print('Jones',len(J),'nonzero coefficients; t=(-13,29); extremes:',J[-13],J[29])
print('Half-twist identity in both blocks independently computed in Z[r].')
if len(sys.argv)>1:
    # This cross-check uses the independently authored modular scanner, not a submitted evaluator.
    encoded = ''.join(str(i) if i>0 else 'abc'[-i-1] for i in w)
    got = subprocess.check_output([sys.argv[1],'eval'], input=encoded+'\n',text=True).strip()
    vals = [sum(c*pow(pow(a,-4,p),i,p) for i,c in J.items())%p for a,p in ((11,8191),(13,1000000007))]
    assert got == ' '.join(map(str,vals))
    print('Planar modular controls at independent specializations:', got)
