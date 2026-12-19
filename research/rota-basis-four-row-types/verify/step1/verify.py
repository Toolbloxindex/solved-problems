"""Finite audits. No internet, external libraries, timing or floating point."""
from collections import Counter
from itertools import combinations
from random import Random
from construct import arrange, matching_layers, nested, odd_equal, short_counts, visits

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


def construction_tests():
    checks=Counter()
    for weights in [(1,1,1,1),(3,2,2,1),(4,3,2,1),(5,4,2,1),(5,5,4,2),
                    (7,5,3,1),(7,3,2,1),(8,4,2,1),(9,4,3,2),(4,4,3,3),
                    (5,4,3,2),(6,5,4,3),(7,6,5,3),(6,5,4,2),(7,6,5,4),(8,7,5,2),
                    (9,5,4,3),(5,3,2,2),(4,2,1,1),(8,7,5,4)]:
        for k in [1,2]:
            q=[2*t//k for t in weights]
            for kind in ['binary','graphic','parallel']:
                if sum(q)>26 and k==1:
                    continue
                bases,rank=instance(sum(q),kind)
                out=arrange(rank,bases,[2*t for t in weights])
                certify(bases,rank,q,k,out)
                checks[k,kind]+=1
    for m in (3,5):
        for kind in ['binary','graphic','direct','parallel']:
            bases,rank=instance(4*m,kind)
            out=odd_equal(rank,bases,m)
            certify(bases,rank,[m]*4,1,out)
            checks[1,'triangle '+kind]+=1
    for q in [[5,5,4,2],[5,4,3,2],[7,6,5,2],[7,7,6,2],[7,5,4,2],[6,5,5,2]]:
        bases,rank=instance(sum(q),'graphic')
        out=arrange(rank,bases,q)
        certify(bases,rank,q,1,out)
        checks[1,'mixed parity']+=1
    for n in (4,5,6):
        for kind in ('direct','relaxed'):
            q=[n-3,1,1,1]
            bases,rank=instance(n,kind)
            out=arrange(rank,bases,[2*t for t in q])
            certify(bases,rank,q,2,out)
            checks[2,kind]+=1
    for weights,k in [((5,4,1,1),2),((6,5,4,3),1),((7,6,5,4),1),((8,6,5,4),1)]:
        quota=[2*t//k for t in weights]
        bases,rank=instance(sum(quota),"binary")
        out=arrange(rank,bases,[2*t for t in weights])
        certify(bases,rank,quota,k,out)
        checks[k,"binary"]+=1
    print('Constructed and certified',sum(checks.values()),'arrays',sorted(checks.items()))
    print('Branches',sorted(visits.items()))


def arithmetic():
    count=0
    for N in range(4,101):
        for A in range(1,2*N//3+1):
            for B in range(3,A+1):
                for D in range(2,min(B,2*N-A-B),2):
                    if N%3==2 and B==D+1 and 2*B>N:
                        continue
                    for n in (N,2*N):
                        if n==N and (A%2 or B%2):
                            continue
                        a,b,d=[v*n//(2*N) for v in (A,B,D)]
                        short_counts(n,N,A,B,D,a,b,d)
                        count+=1
    print('Nested arithmetic tests, half-width up to 100',count)


def subspaces(n):
    """Enumerate all binary reduced row echelon matrices, one per subspace."""
    for k in range(n+1):
        for pivots in combinations(range(n),k):
            free=[(i,j) for i,p in enumerate(pivots)
                  for j in range(p+1,n) if j not in pivots]
            for mask in range(1<<len(free)):
                rows=[1<<p for p in pivots]
                for bit,(i,j) in enumerate(free):
                    if mask & (1<<bit):
                        rows[i] |= 1<<j
                yield rows


def projection_tests():
    for n,total in [(6,2825),(7,29212)]:
        bases,rank=instance(n,'binary')
        # Degree four in both final types. Force the nested construction
        # even when another branch could produce a full square.
        unions,inner=nested(rank,*bases,4,4,2*n-10,2)
        outer=[[x for x in f if x[0]!=1] for f in unions]
        tested=0
        for T in subspaces(n):
            assert binary(T)==len(T)
            for family in (inner,outer):
                projected=sum(binary(T+[x for _,x in part])-len(T) for part in family)
                assert projected >= (n-4)*(n-len(T))
            tested+=1
        assert tested==total
        print('Both projected rank inequalities checked in binary rank',n,'subspaces',tested)
    for n in (9,10,11):
        bases,rank=instance(n,'binary')
        unions,inner=nested(rank,*bases,6,4,2*n-12,2)
        outer=[[x for x in f if x[0]!=1] for f in unions]
        assert all(set(I)<set(V) for I,V in zip(inner,outer))
        for family,source,degree in [(inner,bases[0],6),(outer,bases[1],4)]:
            for k in range(n+1):
                for T in combinations(source,k):
                    projected=sum(rank(part+list(T))-k for part in family)
                    assert projected >= (n-degree)*(n-k)
        print('Strict nesting, rank',n,'contraction tests on the two filling bases',2<<n)


if __name__=='__main__':
    construction_tests()
    arithmetic()
    projection_tests()
