"""Small instances and obstructions, independent of the constructive algorithm."""
from collections import Counter
from itertools import product, permutations, combinations
from math import factorial
from verify import binary, graphic, instance, rng
def swap_search(rows,rank):
    n=len(rows)
    for _ in range(12):
        arr=[list(r) for r in rows]
        for r in arr:
            rng.shuffle(r)
        cols=[list(c) for c in zip(*arr)]
        sizes=[rank(c) for c in cols]
        for step in range(120):
            bad=[i for i,t in enumerate(sizes) if t<n]
            if not bad:
                return cols
            i=rng.choice(bad)
            choices=[]
            for j in range(n):
                if j==i:
                    continue
                a,b=cols[i],cols[j]
                for r in range(n):
                    a[r],b[r]=b[r],a[r]
                    u,v=rank(a),rank(b)
                    a[r],b[r]=b[r],a[r]
                    choices.append((u+v-sizes[i]-sizes[j],rng.getrandbits(30),j,r,u,v))
            gain,key,j,r,u,v=max(choices)
            if gain<0:
                break
            cols[i][r],cols[j][r]=cols[j][r],cols[i][r]
            sizes[i],sizes[j]=u,v
    raise AssertionError('no witness')



def check_square(rows,rank):
    n=len(rows)
    assert all(len(set(r))==len(r)==rank(r)==n for r in rows)
    sym={}
    for r in rows:
        for x in r:
            if x not in sym:
                sym[x]=next((v for y,v in sym.items() if rank([x,y])==1),len(sym))
    # Choose the next column with no backtracking over its order.
    def solve(k):
        if max(Counter(sym[x] for r in left for x in r).values())>k:
            return None
        if rank(x for part in left for x in part)<n:
            return None
        if k==1:
            return [tuple(r[0] for r in left)] if rank(r[0] for r in left)==n else None
        col=[]
        def build(i):
            nonlocal fuel
            fuel-=1
            if fuel<0:
                raise TimeoutError
            if i==n:
                tail=solve(k-1)
                return [tuple(col)]+tail if tail else None
            for j in range(1 if i==0 else k):
                y=left[i].pop(j)
                col.append(y)
                ans=build(i+1) if rank(col)==i+1 else None
                col.pop()
                left[i].insert(j,y)
                if ans:
                    return ans
            return None
        return build(0)
    cols=None
    for _ in range(4):
        fuel=1500
        left=[list(row) for row in rows]
        for r in left:
            rng.shuffle(r)
        try:
            cols=solve(n)
            break
        except TimeoutError:
            continue
    if not cols:
        cols=swap_search(rows,rank)
    assert cols and all(rank(c)==n for c in cols), rows
    assert all(Counter(col)==Counter(row) for col,row in zip(zip(*cols),rows))


def samples():
    counts=Counter()
    for n in range(4,9):
        for kind in ['binary','graphic','direct','relaxed']:
            profiles={4:[[1]*4],5:[[2,1,1,1]],6:[[3,1,1,1],[2,2,1,1]],
                      7:[[2,2,2,1],[3,2,1,1]],8:[[2]*4,[3,2,2,1]]}
            for q in profiles[n]:
                for _ in range(3):
                    bases,rank=instance(n,kind)
                    check_square([b for b,t in zip(bases,q) for _ in range(t)],rank)
                    counts[n]+=1
    for kind in ['binary','graphic','direct','relaxed']:
        for _ in range(4):
            bases,rank=instance(6,kind,6)
            check_square(bases,rank)
    print('Exact search on four distinct types by rank',sorted(counts.items()))
    print('Additional six-type rank-six squares',16)
    fano=[list(b)+[8,16,32] for b in [(1,2,4),(1,3,5),(2,5,6),(3,5,7)]]
    assert set(v for b in fano for v in b) >= set(range(1,8))
    check_square(fano+fano[:2],binary)
    print("Fano with three coloops, profile 2 2 1 1 verified")


def latin():
    n=6
    row=tuple(range(n))
    pools=[[p for p in permutations(row) if p[0]==i] for i in row]
    def sign(p):
        return (-1)**sum(x>y for x,y in combinations(p,2))
    ans=Counter()
    cols=[{i} for i in row]
    def rec(square,s):
        if len(square)==n:
            for c in zip(*square):
                s*=sign(c)
            ans[s]+=1
            return
        for p in pools[len(square)]:
            if all(x not in c for c,x in zip(cols,p)):
                for c,x in zip(cols,p):
                    c.add(x)
                rec(square+[p],s*sign(p))
                for c,x in zip(cols,p):
                    c.remove(x)
    rec([row],1)
    gap=(ans[1]-ans[-1])*factorial(n)*factorial(n-1)
    print('Reduced order six by row times column sign',sorted(ans.items()),'full difference',gap)
    assert sum(ans.values())==9408 and gap and gap%6==0


def obstructions():
    # The opposite edge pairs of K4.
    E=[[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]]
    first=[E[0][0],E[0][1],E[1][0]]
    second=[E[1][1],E[2][0],E[2][1]]
    assert graphic(first)==graphic(second)==3
    rain=[list(t) for t in product(*E) if graphic(t)==3]
    assert len(rain)==4
    assert all(set(p)&set(q) for p,q in combinations(rain,2))
    assert all(sum(x in t for t in rain)==2 for pair in E for x in pair)
    print('K4 rainbow trees',len(rain),'disjoint pairs',0)
    C=[1,2,4,8]
    D=[9,10,12,1]
    B=[2,4,1,14]
    assert all(binary(s)==4 for s in (B,C,D))
    J=[[C[i],D[i]] for i in range(4)]
    for i,f in enumerate(J):
        assert binary(f+[B[i],B[(i+1)%4]])==4 and binary(f+[8])==2
    print('Arbitrary union warning, projected sum',sum(binary(f+[8])-1 for f in J),'need',6)
    rows=[[1,45,4,19,33,56],[2,4,43,56,46,54],[4,8,16,13,45,18],
          [8,16,31,44,5,47],[16,31,1,28,55,62],[31,1,2,6,41,57]]
    check_square(rows,binary)
    cols=list(zip(*rows))
    assert [binary(c) for c in cols]==[5,6,6,6,6,6]
    assert all(binary(s)==5 for s in combinations(cols[0],5))
    assert sum(v>=32 for row in rows for v in row[:3])==2
    tried=0
    for tail in product(*(permutations(r[:3]) for r in rows[1:])):
        assert min(binary(c) for c in zip(rows[0][:3],*tail))<6
        tried+=1
    print('Fixed triple repairs at rank six',0,'of',tried)
    for n in (3,6,11):
        star=[(0,i) for i in range(1,n)]
        edge=[(i,n) for i in range(n)]
        assert all(graphic(star+[e])==n for e in edge)
        assert graphic(edge)==n and graphic(star*n)==n-1
    print('Greedy graphic traps verified at ranks 3, 6, 11')
    assert all(any((i+p[i])%4==(j+p[j])%4 for i,j in combinations(range(4),2))
               for p in permutations(range(4)))
    print('Cyclic order-four transversal count',0)


if __name__=='__main__':
    obstructions()
    samples()
    latin()
