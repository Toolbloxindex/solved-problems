#!/usr/bin/env python3
"""Independent Stage 14 check. No imports of author programs or intermediate inputs."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

F = range(5)

def charts():
    # A chart modulo offsets is a closed edge-increment word. Quotient by rotation.
    hist = defaultdict(set)
    for front in product(F, repeat=4):
        q = front + (-sum(front) % 5,)
        if len(set(q)) == 1 or q != min(q[r:] + q[:r] for r in F):
            continue
        pair = (tuple(q.count(x) for x in F) +
                tuple(sum(3*(q[r]+q[(r+1)%5]) % 5 == x for r in F) for x in F))
        hist[pair].add(q)
    # Join two pairs of charts in residue classes of the ten total bins.
    types = sorted(hist)
    pools = defaultdict(list)
    for i,j in combinations_with_replacement(range(len(types)), 2):
        b = tuple(x+y for x,y in zip(types[i], types[j]))
        pools[tuple(x%5 for x in b)].append((i,j,b))
    found = set()
    for key, left in pools.items():
        for i,j,l in left:
            for k,h,r in pools.get(tuple(-v%5 for v in key), ()):
                if j > k:
                    continue
                b = tuple(x+y for x,y in zip(l,r))
                if b[:5] == b[5:] and max(b) <= 10:
                    found.add(((i,j,k,h), tuple((10-x)//5 for x in b[:5])))
    assert len(types) == 71 and len(found) == 5
    for (i,j,k,h), aff in sorted(found, key=lambda a: a[1].index(2)):
        d = aff.index(2)
        assert sorted(aff) == [1,1,1,1,2]
        actual = []
        for idx in (i,j,k,h):
            q, = hist[types[idx]]
            actual.append(q)
        def cubic(a):
            q = tuple((a*((s+1)**3-s**3)+d)%5 for s in F)
            return min(q[r:]+q[:r] for r in F)
        assert Counter(actual) == Counter(cubic(a) for a in range(1,5))
        print('profile', d, aff, 'unique increment rotations', actual)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def nullspace(b):
    # Produce image membership tests as left annihilators using row operations.
    n = len(b)
    a = [[z%5 for z in row] + [int(i==j) for j in range(n)] for i,row in enumerate(b)]
    r = 0
    for j in range(n):
        k = next((k for k in range(r,n) if a[k][j]), None)
        if k is None:
            continue
        a[r],a[k] = a[k],a[r]
        a[r] = [z*pow(a[r][j],-1,5)%5 for z in a[r]]
        for k in range(r+1,n):
            t = a[k][j]
            a[k] = [(x-t*y)%5 for x,y in zip(a[k],a[r])]
        r += 1
    annihilators = [row[n:] for row in a[r:]]
    assert all(dot(f,row)%5 == 0 for f in annihilators for row in b)
    return r,annihilators


def slots():
    root = Path('data/stage13')
    rows = ((1,2,4,3),(1,3,4,2))
    receipts = {}
    last = set()
    for m in range(3):
        ms = Counter()
        for line, raw in enumerate((root/f'all-{m}.txt').read_text().splitlines(),1):
            tokens = raw.split()
            assert int(tokens[0]) == m and len(tokens[1]) == 40
            V = [tuple(map(int,tokens[1][10*i:10*i+10])) for i in range(4)]
            W = list(zip(*V))
            to_int = list(map(int,tokens[2:]))
            C = [to_int[10*i:10*i+10] for i in range(10)]
            assert len(to_int)==100 and min(to_int)>=0 and sum(C[i][i] for i in range(10))==30
            X = lambda i,j: i!=j and i//2==j//2 and i//2<m
            assert all(sum(V[i])==10-(i//2<m) for i in range(4))
            assert all(dot(V[i],V[j])==10+10*(i==j)-5*X(i,j)-5*(i==j and i//2<m) for i in range(4) for j in range(4))
            assert all(sum(C[i])+sum(W[i])==52 and C[i][i] in range(0,11,2) for i in range(10))
            assert sum(C[i][i]>0 for i in range(10))>=7
            assert any(i!=j and C[i][i]==C[j][j]==2 and W[i][0]==W[i][2]==W[j][1]==W[j][3]==0 for i in range(10) for j in range(10))
            assert all(C[i][j]==C[j][i] and dot(C[i],C[j])+C[i][j]+5*dot(W[i],W[j])==250+56*(i==j) for i in range(10) for j in range(10))
            assert all(dot(V[i],C[j])+3*V[i][j]+5*sum(V[k][j]*X(i,k) for k in range(4))==50 for i in range(4) for j in range(10))
            B = [[(C[i][j]-2*(i==j))%5 for j in range(10)] for i in range(10)]
            rank, tests = nullspace(B)
            ms[rank]+=1
            if rank>4:
                continue
            assert rank in (3,4)
            counts = [0,0,0]
            # Join positions carrying coefficients (1,4) and (2,3) by opposite columns.
            pairs = defaultdict(list)
            for v,w in permutations(range(10),2):
                pairs[tuple(2*(B[v][j]-B[w][j])%5 for j in range(10))].append((v,w))
            for u,x in permutations(range(10),2):
                for v,w in pairs[tuple((B[x][j]-B[u][j])%5 for j in range(10))]:
                    support = (u,v,w,x)
                    if len(set(support))!=4:
                        continue
                    va = [(row[u]+2*row[v]+3*row[w]+4*row[x])%5 for row in V]
                    qa = [(f[u]+2*f[v]+3*f[w]+4*f[x])%5 for f in tests]
                    vf = [[dot(f,row)%5 for row in V] for f in tests]
                    for inds in rows:
                        for d in F:
                            if any(t and i!=d for t,i in zip(va,inds)):
                                continue
                            if any((a-sum(y*(i-d) for y,i in zip(f,inds)))%5 for a,f in zip(qa,vf)):
                                continue
                            counts[0]+=1
                            vi = V[inds.index(d)] if d else [0]*10
                            for y,z in combinations(sorted(set(range(10))-set(support)),2):
                                if any((B[y][k]+B[z][k]+vi[k])%5 for k in range(10)):
                                    continue
                                counts[1]+=1
                                if m==2:
                                    last.add((line,*inds,d,*support,y,z,vi[y],vi[z]))
                                if (vi[y]+vi[z])%5==0:
                                    counts[2]+=1
            receipts[m,line]=(rank,*counts)
        print('ranks',m,sorted(ms.items()))
    given = {}
    for raw in Path('data/stage14/slots.txt').read_text().splitlines():
        m,l,*counts = map(int,raw.split())
        given[m,l] = tuple(counts[:4])
    assert receipts==given
    assert last=={tuple(map(int,x.split()[1:])) for x in Path('data/stage14/slots-last.txt').read_text().splitlines()}
    for m in range(3):
        rr = [v[1:] for (mm,_),v in given.items() if mm==m]
        print('placements',m,len(rr),[(sum(c),sum(x>0 for x in c)) for c in zip(*rr)])
    print('two-edge boundary',len(last),Counter(r[-2:] for r in last))
    print('PASS: reconstructed all proof-critical Stage 14 counts and last placements')

if __name__ == '__main__':
    charts()
    slots()
