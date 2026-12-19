"""Finite audits. No internet, external libraries, timing or floating point."""
from collections import Counter
from itertools import combinations
from random import Random
from core import matching_layers

rng = Random(20261219)


def binary(elements):
    pivots = {}
    for x in elements:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def graphic(edges):
    parent = {}
    def root(x):
        while x in parent:
            x = parent[x]
        return x
    for x,y in edges:
        p,q=root(x),root(y)
        if p!=q:
            parent[p]=q
    return len(parent)


def vamos(n, direct=False):
    pairs=[{i,i+1} for i in range(0,8,2)]
    stop=[p | q for p,q in list(combinations(pairs,2))[:5]]
    tail=set(range(8,n+4))
    hyper=[s|tail for s in stop]
    extra={0,2,4,6}|tail
    before=hyper+[extra]
    assert all(len(x&y)<=n-2 for x,y in combinations(before,2))
    def rank(E):
        e=set(E)
        if direct:
            u=e-tail
            return len(e&tail)+min(4,len(u))-int(u in stop)
        return min(n,len(e))-int(e in hyper)
    assert all(rank(set(s)|tail)-len(tail)==min(4,len(s))-int(set(s) in stop)
               for k in range(9) for s in combinations(range(8),k))
    return rank


def instance(n,kind,count=4):
    if kind=='binary':
        rank,ground=binary,range(1,1<<n)
    elif kind=='graphic':
        rank,ground=graphic,list(combinations(range(n+1),2))
    elif kind in ('direct','relaxed'):
        rank,ground=vamos(n,kind=='direct'),range(n+4)
    elif kind=='parallel':
        rank,ground=lambda e:len(set(e)),range(n)
    else:
        raise ValueError(kind)
    bases=[]
    for i in range(count):
        while True:
            if kind=='binary':
                base=[]
                while len(base)<n:
                    x=rng.randrange(1,1<<n)
                    if rank(base+[x])>len(base):
                        base.append(x)
            elif kind=='graphic':
                temp=list(ground)
                rng.shuffle(temp)
                base=[]
                for edge in temp:
                    if rank(base+[edge])>len(base):
                        base.append(edge)
                    if len(base)==n:
                        break
            else:
                temp=list(ground)
                rng.shuffle(temp)
                base=temp[:n]
            if rank(base)==n and (kind=='parallel' or set(base) not in [set(b) for b in bases]):
                break
        bases.append(base)
    tags=[[(i,x) for x in base] for i,base in enumerate(bases)]
    return tags,lambda f:rank(x for i,x in f)


def certify(bases,rank,quota,k,cols):
    n=sum(quota)
    assert len(cols)==k*n
    for col in cols:
        assert len(col)==rank(col)==n
        assert Counter(i for i,e in col)==Counter(dict(enumerate(quota)))
    for i,b in enumerate(bases):
        assert len(b)==rank(b)==n
        parts=[[x for x in col if x[0]==i] for col in cols]
        assert Counter(x for p in parts for x in p)==Counter({x:k*quota[i] for x in b})
        restored=matching_layers(parts,quota[i])
        assert all(Counter(f)==Counter({x:k for x in b}) for f in restored)
        assert all(set(p)=={f[j] for f in restored} for j,p in enumerate(parts))



def custom6(kind):
    if kind=='two Fano':
        r=binary
        ground=list(range(1,8))+[x<<3 for x in range(1,8)]
    elif kind=='two K4':
        r=graphic
        ground=list(combinations(range(4),2))+list(combinations(range(4,8),2))
    elif kind=='R10 plus coloop':
        r=binary
        ground=[x for x in range(32) if x.bit_count()==3]+[32]
        assert sum(r(U)==5 for U in combinations(ground[:-1],5))==162
    else:
        return instance(6,kind,3)
    bases=[]
    for i in range(3):
        rng.shuffle(ground)
        base=[]
        for x in ground:
            if r(base+[x])>len(base):
                base.append(x)
        assert len(base)==6
        bases.append([(i,x) for x in base])
    return bases,lambda f:r(x for i,x in f)


def rational(vectors):
    p={}
    for v in vectors:
        while any(v):
            j=next(i for i,t in enumerate(v) if t)
            if j not in p:
                p[j]=v
                break
            v=tuple(a*p[j][j]-b*v[j] for a,b in zip(v,p[j]))
    return len(p)


def spike():
    a,b,c,d,h,z=[tuple(int(i==j) for j in range(6)) for i in range(6)]
    def plus(*args):
        return tuple(map(sum,zip(*args)))
    B=[a,b,c,d,h,z]
    D=[plus(x,h) for x in B[:4]]+[plus(h,a,a),plus(z,b)]
    C=[h,plus(a,b,c,d,h,h),z,plus(z,a),c,d]
    return [[(i,x) for x in row] for i,row in enumerate([B,C,D])],lambda S:rational(x for i,x in S)
