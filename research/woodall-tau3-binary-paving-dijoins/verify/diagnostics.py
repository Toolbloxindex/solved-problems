"""Small represented matroids. All projective coordinates are integers."""
from itertools import product, combinations
from fractions import Fraction
from random import Random


def bits(x):
    while x:
        a = x & -x
        yield a
        x ^= a


def unit(r):
    return [tuple(int(i == j) for j in range(r)) for i in range(r)]


def pg(q, r):
    return [v for v in product(range(q), repeat=r) if next((x for x in v if x), 0) == 1]


def ranks(cols, q=3):
    r = len(cols[0])
    if q == 4:
        mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
        def sub(v, a, u):
            return tuple(x ^ mul[a][y] for x,y in zip(v,u))
    else:
        mul = [[i*j % q for j in range(q)] for i in range(q)]
        def sub(v, a, u):
            return tuple((x-a*y) % q for x,y in zip(v,u))
    R = [0] * (1 << len(cols))
    def visit(lo, x, basis):
        R[x] = len(basis)
        for i in range(lo,len(cols)):
            v = cols[i]
            for j,u in basis:
                if v[j]:
                    v = sub(v,v[j],u)
            b = basis
            if any(v):
                j = next(k for k in range(r) if v[k])
                t = mul[v[j]].index(1)
                b = basis + [(j,tuple(mul[t][a] for a in v))]
            visit(i+1, x | (1 << i), b)
    visit(0,0,[])
    return R


def three(R):
    E = len(R)-1
    return all(R[x]+R[E^x] >= R[E]+min(2,x.bit_count(),(E^x).bit_count()) for x in range(1,E))


def dual(R):
    return [x.bit_count()+R[~x]-R[-1] for x in range(len(R))]


def components(R, x, z=0):
    b = 0
    for i in bits(x):
        if R[z|b|i] > R[z|b]:
            b |= i
    parts = list(bits(b))
    for j in bits(x^b):
        c = j
        for i in bits(b):
            if R[z | (b^i) | j] == R[z|b]:
                c |= i
        new = []
        for p in parts:
            if p & c:
                c |= p
            else:
                new.append(p)
        parts = new + [c]
    return parts


def circuits(R):
    return [x for x,k in enumerate(R) if x.bit_count()==k+1 and all(R[x^i]==k for i in bits(x))]


def facets(R):
    E = len(R)-1
    return [x for x in range(1,E) if R[x]<x.bit_count() and (E^x).bit_count()>=2
            and all(R[x|i]>R[x] for i in bits(E^x))
            and len(components(R,x))==len(components(R,E^x,x))==1]


def derive(R):
    E = len(R)-1
    seq = facets(R)
    used = set(seq)
    for j,x in enumerate(seq):
        for y in seq[:j]:
            z = x & y
            if z and z not in used and x|y!=E and R[x]+R[y]==R[z]+R[x|y]:
                seq.append(z)
                used.add(z)
    return used


def check(R):
    E = len(R)-1
    assert three(R)
    rows = derive(R)
    cs = circuits(R)
    pc = [x for x in cs if x in rows and len(components(R,E^x,x))==1]
    bad = [(c,a,e) for c in cs for a in components(R,E^c,c) for e in bits(c)
           if not any(x&e and not x&a for x in pc)]
    s = sum(i for i in bits(E) if i in rows)
    lines = [x for x in rows if R[x]==2 and x&s==x]
    phi = [sum((Fraction(2*x.bit_count()-3,x.bit_count()) for x in lines if x&i),Fraction(0)) for i in bits(E)]
    return min(sum(bool(x&i) for x in pc) for i in bits(E)), len(bad), s.bit_count(), sum(phi), min(phi)


def spike(r,t=2):
    return [tuple((a+j)%3 for a in u) for u in unit(r) for j in range(t)]


def whirl(r,twist=1):
    return unit(r)+[tuple((int(j==i)+(twist if i==r-1 else 2)*int(j==(i+1)%r))%3 for j in range(r)) for i in range(r)]


def named():
    for name,rows in [('J',['0111','1100','1010','1001']),('P8',['2110','1101','1011','0112']),
                      ('T8',['0111','1011','1101','1110']),
                      ('Golay',['111220','112102','121012','120121','102211','011111'])]:
        yield name,unit(len(rows))+[tuple(map(int,c)) for c in zip(*rows)]
    for r in (4,5,6):
        yield 'whirl'+str(r),whirl(r)
        yield 'wheel'+str(r),whirl(r,2)
        yield 'spike'+str(r),spike(r)
    yield 'three per leg',spike(4,3)
    yield 'extra line',whirl(4)+[(1,1,0,0)]


def saturated(R):
    E=len(R)-1
    seq=facets(R)
    used=set(seq)
    for i,x in enumerate(seq):
        for y in seq[:i]:
            z,u=x&y,x|y
            if z and u!=E and R[x]+R[y]==R[z]+R[u]:
                for t in (z,u):
                    if t not in used:
                        used.add(t)
                        seq.append(t)
    return used


def signature(R):
    E=len(R)-1
    family=saturated(R)
    lines=sorted(x for x in family if R[x]==2 and all(R[x|i]>2 for i in bits(E^x)))
    pcs=[x for x in circuits(R) if len(components(R,E^x,x))==1]
    result={}
    result['flacets']=facets(R)
    result['closed_family']=sorted(family)
    result['peripheral']=pcs
    result['lines']=lines
    result['phi']=[str(sum((Fraction(2*x.bit_count()-3,x.bit_count()) for x in lines if x&i),Fraction(0))) for i in bits(E)]
    result['missed']=[e for e in bits(E) if not any(x&e for x in pcs)]
    result['bad_bridge']=next(([x,h,e] for x in circuits(R) for h in components(R,E^x,x) for e in bits(x)
                               if not any(z&e and not z&h for z in pcs)),[])
    return result


def reid():
    # Coordinates a,b,c,d,e,f,g,h,i. Determine the labels by collinearity.
    lines=['abc','abd','acd','aef','agh','bcd','bfh','bgi','ceg','cfi','deh','dei','dfg','dhi','ehi']
    wanted={sum(1<<(ord(j)-97) for j in word) for word in lines}
    p=pg(3,3)
    col=[p.index(v) for v in unit(3)]
    def line(i,j):
        return {k for k in range(len(p)) if k!=i and k!=j and ranks([p[i],p[j],p[k]])[-1]==2}
    triples={frozenset([x,y,z]) for x,y in combinations(range(len(p)),2) for z in line(x,y)}
    def go(t):
        if len(t)==9:
            return [p[j] for j in t]
        m=len(t)
        for v in range(len(p)):
            if v in t: continue
            if all((frozenset([t[i],t[j],v]) in triples)==((1<<i|1<<j|1<<m) in wanted) for i,j in combinations(range(m),2)):
                found=go(t+[v])
                if found: return found
    res=go(col[:2])
    assert res and {x for x in circuits(ranks(res)) if x.bit_count()==3}==wanted
    return res


def k33():
    # Cycle space of K(3,3). Each free entry of a 2 by 2 corner is a variable.
    # All row and column sums are zero.
    return [tuple(((int(i==a)-int(i==2))*(int(j==b)-int(j==2)))%3
                  for a,b in product(range(2),repeat=2)) for i,j in product(range(3),repeat=2)]


def named_more():
    for name,c in named():
        yield name,3,c
    for q in (2,3):
        yield 'J10 matrix',q,unit(5)+[tuple(1-a for a in v) for v in unit(5)]
    yield 'Reid lift',3,[v+(0,) for v in reid()]+[(0,0,0,1),(1,0,0,1),(0,1,0,1)]
    yield 'K33 dual',3,k33()
    yield 'affine',3,[v for v in pg(3,4) if v[0] and v[1]==0][:6]+[v for v in pg(3,4) if v[0] and v[1]==1][:6]
    for q in (3,4,5):
        c=unit(4)+[(1,j,0,0) for j in range(1,q)]+[(0,1,1,0),(0,0,1,1),(1,0,0,1)]
        yield 'long line',q,c


def run(build=False):
    import json
    from pathlib import Path
    record={}
    print('Named diagnostics give field, size, minimum peripheral count, failed bridge triples,')
    print('singleton count, restricted score and minimum share after intersection closure')
    for name,q,c in named_more():
        R=ranks(c,q)
        assert three(R) and R[-1]==len(c[0])
        print(name,q,len(c),*check(R))
        if name in ('J','P8','T8','wheel4','whirl4','extra line','long line','J10 matrix'):
            record[name+str(q)]={'cols':c,'table':signature(R)}
    x=record['whirl43']['table']
    assert len(x['closed_family'])==16 and x['bad_bridge'] and min(map(Fraction,x['phi']))==1
    assert record['extra line3']['table']['missed']
    for name in ('P83','T83'):
        assert len(record[name]['table']['lines'])==28
    path=Path('named.json')
    out=json.dumps(record,sort_keys=True,indent=1)+'\n'
    if build:
        path.write_text(out)
    assert path.read_text()==out
    def aggregate(title,rs):
        total=badp=badb=badphi=0
        for R in rs:
            a,b,s,c,p=check(R)
            total+=1
            badp+=a==0
            badb+=b!=0
            badphi+=p<2
        print(title,total,badp,badb,badphi)
    print('Samples give total, uncovered point, failed bridge, restricted share below two')
    aggregate('K33 dual extensions',(R for v in pg(3,4) if three(R:=ranks(k33()+[v]))))
    rng=Random(9023)
    for q,r in product((3,4),(4,5,6)):
        pool=pg(q,r)
        batch=[]
        while len(batch)<32:
            R=ranks(rng.sample(pool,2*r),q)
            if R[-1]==r and three(R):
                batch.append(R)
        aggregate(f'GF({q}) rank {r}',batch)


if __name__=='__main__':
    run()
