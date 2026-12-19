"""Finite witness checks. The arithmetic tests are independent of samples."""
from itertools import product,combinations,permutations
from collections import Counter
from examples import certify,instance,custom6,spike,binary
from profiles import profiles,decide,choices,halves,thirds,gap,packets
from arrays import solve,pairs,gap_unions,select_inner,packets_unions,unit_unions
import arrays
from core import visits,three,fill,pair_end,nested

kinds=('parallel','binary','graphic','direct','relaxed')


def equitable(rank,bases):
    n=len(bases[0])
    t=n//3
    r=n%3
    quotas=[[t+int((i-j)%3<r) for i in range(3)] for j in range(3)]
    def choose(rows,q):
        for parts in product(*(combinations(row,k) for row,k in zip(rows,q))):
            col=[x for sub in parts for x in sub]
            if rank(col)==n:
                yield col,[[x for x in row if x not in col] for row in rows]
    for first,rest in choose(bases,quotas[0]):
        for second,last in choose(rest,quotas[1]):
            end=sum(last,[])
            if rank(end)==n:
                return [first,second,end]
    raise AssertionError(bases)


def width_three():
    counts=Counter()
    for kind in kinds+('two Fano','two K4','R10 plus coloop'):
        for _ in range(24):
            rows,rank=custom6(kind)
            cols=equitable(rank,rows)
            assert all(rank(c)==len(c)==6 and Counter(i for i,x in c)=={0:2,1:2,2:2}
                       for c in cols)
            assert Counter(sum(cols,[]))==Counter(sum(rows,[]))
            # Complete a (2,2,1,1) instance, with the last input basis
            # obtained by a symmetric split of the first two.
            aux=fill(rank,[rows[0][:3],rows[0][3:]],rows[1],1)[0]
            A=[(3,x) for i,x in aux]
            I=[[x for x in col if x[0]==0] for col in cols]
            square=pair_end(rank,cols,I,A,2)
            certify(rows+[A],rank,[2,1,1,2],1,square)
            counts[kind]+=1
    print('Width three rank six, individual witnesses and square lifts',sorted(counts.items()))
    rows,rank=spike()
    assert all(rank(b)==6 for b in rows)
    first=sum([r[4:] for r in rows],[])
    A,P,Z=[r[:4] for r in rows]
    assert rank(first)==rank(A+[P[1],P[2]])==rank(Z+[P[0],P[3]])==6
    bad=0
    for chunks in product(*(combinations(r[:4],2) for r in rows)):
        c=[x for p in chunks for x in p]
        d=[x for x in A+P+Z if x not in c]
        assert min(rank(c),rank(d))<6
        bad+=1
    assert bad==216
    assert all(rank(c)==6 for c in equitable(rank,rows))
    print('Rational rank six obstruction, all',bad,'ordered splits fail after one fixed column')
    count=0
    for kind in kinds:
        for j in range(1,6):
            for _ in range(3):
                # A nested pair of flats in a rank-six ambient example.
                ref,r=instance(6,kind,4)
                U=ref[0][:j]
                P=ref[0][j:]
                rows=[U+P]
                for row in ref[1:3]:
                    first,second=fill(r,[P,U],row,1)
                    rows.append(first[len(P):]+second[len(U):])
                # This exchange gives two independent contractions, so use the
                # direct sum of those contractions for the tight-set test.
                low=[b[:j] for b in rows]
                high=[b[j:] for b in rows]
                r0=lambda s:r(P+list(s))-len(P)
                r1=lambda s:r(U+list(s))-len(U)
                ca,cb=equitable(r0,low),equitable(r1,high)
                def good(arr):
                    return all(Counter(i for i,x in a+b)=={0:2,1:2,2:2}
                               and r0(a)+r1(b)==6 for a,b in zip(ca,arr))
                assert any(good(perm) for perm in permutations(cb))
                count+=1
    print('Tight-set constructions with both ranks from one through five',count)


def projections(family,source,times,r):
    n=len(source)
    tested=0
    for j in range(n+1):
        for sub in combinations(source,j):
            val=sum(r(list(s)+list(sub))-j for s in family)
            assert val>=times*(n-j)
            tested+=1
    return tested


def proof_tests():
    table=Counter()
    cases=[(2,2,2,2),(3,2,2,1),(4,2,2,1),(4,2,2,2),(3,3,3,3),
           (5,4,3,1),(4,4,3,3),(4,4,4,2),(6,5,3,1),(5,5,4,4),
           (7,6,4,2),(6,6,6,4),(9,9,3,2),(11,10,10,3),
           (3,1,1,1),(7,3,2,2),(6,6,3,3),(5,5,3,3),(4,3,1,1),
           (8,7,1,1),(12,11,3,3),(5,4,2,1),(7,5,4,4)]
    cases.extend([(6,5,1,1),(5,3,2,2),(6,3,2,1),(5,5,5,5)])
    for kind in kinds:
        visits.clear()
        for T in cases:
            if not decide(T):
                raise AssertionError(T)
            B,r=instance(sum(T),kind)
            certify(B,r,T,1,solve(r,B,T))
            table[kind]+=1
        # Force routes which would normally be preempted by an earlier test.
        for info in [('thirds',(4,3,4,1),(1,2)),
                     ('thirds',(5,3,3,1),(1,2)),
                     ('thirds',(6,2,5,1),(1,2)),
                     ('thirds',(7,6,6,1),(1,3)),
                     ('packets',(11,1,10,5),(2,[9,8,10]))]:
            T=info[1]
            assert info in list(choices(T))
            B,r=instance(sum(T),kind)
            certify(B,r,T,1,solve(r,B,T,forced=info))
            table[kind]+=1
        for deg in [(1,1,1),(3,3,3),(2,2,2),(3,2,1),(5,2,2)]:
            if sum(deg)==3:
                # This rank has no Vamos minor. Use a contraction of the test family.
                data,r=instance(4,kind)
                e=data[3][:1]
                src=[fill(r,[e,data[3][1:]],b,1)[0][1:] for b in data[:3]]
                rank=lambda seq:r(e+list(seq))-1
            else:
                src,rank=instance(sum(deg),kind,3)
            certify(src,rank,deg,1,three(rank,src,deg,1))
        for degree in [(1,1,2),(3,3,9),(3,3,3),(1,3,5),(2,2,5),(1,3,7),(1,1,3)]:
            if degree==(1,1,3):
                scale=1
            else:
                scale=2
            n=scale*sum(degree)
            B,r=instance(n,kind,3)
            cols=three(r,B,degree,scale)
            assert len(cols)==sum(degree)
            for col in cols:
                assert len(col)==r(col)==n
                assert Counter(i for i,x in col)=={i:d*scale for i,d in enumerate(degree)}
            assert Counter(sum(cols,[]))==Counter({x:d for b,d in zip(B,degree) for x in b})
        required={'three split','equal scaled 2','equal scaled 1','three pairs even','three pairs odd',
                  'rank three','gap remainder 0','gap remainder 1','packets','dominant',
                  'unit','balanced','pure','pairs','halves','thirds','nested'}
        assert required<=(set(visits)),(kind,visits)
        assert all(visits['triples remainder '+str(i)] for i in range(3))
    print('Certified squares by family',sorted(table.items()))
    print('Last family branch visits',sorted(visits.items()))


def bad_arrangements():
    C=[1,2,4,8]
    D=[9,10,12,1]
    B=[2,4,1,14]
    assert all(binary(row)==4 for row in [C,D,B])
    for i in range(4):
        fixed=[C[i],D[i]]
        assert binary(fixed+[B[i],B[(i+1)%4]])==4
        assert binary(fixed+[8])==2
    print('Projected intersection obstruction',4,'below',6)
    # Six free rank increments over five parallel classes of rank three.
    # These are the labelled B,D portions, followed by a filling basis.
    X=[(0,j) for j in range(9)]
    Y=[(1,j) for j in range(9)]
    Z=[(2,j) for j in range(9)]
    def r(S):
        classes={j//2 if i!=2 else j-6 for i,j in S if i!=2 or j>=6}
        return min(len(set(S)),6+min(3,len(classes)))
    assert all(r(row)==9 for row in [X,Y,Z])
    assert all(r(row)==9 for row in combinations(X+Y,9))
    wrong=[X[j:j+2]+Y[j:j+2] for j in range(0,9,2)]
    assert sum(r(L+Z[:6])-6 for L in wrong)==5
    assert 5<2*(9-6)
    F=unit_unions(r,X,Z,Y)
    assert all(r(L)==9 for L in F)
    assert Counter(sum(F,[]))==Counter(X+Y+Z*3)
    print('Unit family, uniform restriction, a failed grouping and a successful regrouping')


def test_bounds():
    checks=0
    for kind in kinds:
        for T in [(3,2,2,1),(4,2,2,1),(4,3,1,1)]:
            order=decide(T)
            method,(a,b,c,d),par=order
            (A,B,C,D),r=instance(sum(T),kind)
            if method=='halves':
                P=arrays.halves(r,C,D,a,b,c,d,par)
                I,V=zip(*P)
                checks+=projections(I,A,len(I)-a,r)
                checks+=projections(V,B,len(V)-b,r)
            else:
                F=gap_unions(r,B,C,D,b,d) if method=='gap' else unit_unions(r,B,C,D)
                S,I=select_inner(F,C,a)
                for j in range(len(A)+1):
                    for sub in combinations(A,j):
                        lhs=sum(r(col+list(sub))-j for col in I)
                        rhs=(len(I)-a)*(len(A)-j)+r(S+list(sub))-j
                        assert lhs>=rhs
                        checks+=1
    print('Exhaustive subset tests on individual filling bases',checks)


if __name__=='__main__':
    width_three()
    bad_arrangements()
    proof_tests()
    test_bounds()
