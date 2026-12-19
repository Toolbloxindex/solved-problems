"""Decision boundaries, old fixtures, exact small allocation optima."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
import upgrade

sys.path.append(str(Path(__file__).resolve().parents[1]/"step1"))
import search
import tests
import batch
import tower


def audit_old():
    tests.inequalities()
    batch.run()
    tests.chain(12,False)
    tests.chain(12,True)
    old=tower.Tower(3,2)
    old.run()
    # The unmodified tower has a pivot just before descending.
    old=tower.Tower(3,2)
    old.push(1,"F")
    W,S,H=old.a.audit(old.root)
    u,h,A,G,J,C=old.W[1,0]
    assert u in S and not G&W
    assert old.a.shortcut([(u,G)],{h})==(u,G,h)
    print("Original tower has the deferred pivotal quartet")


def upgrade_fixtures():
    tests.Search=upgrade.Search
    tests.approximate=upgrade.approximate
    tests.Search=lambda V,D: upgrade.Search(V,D,gamma=Q(1,100))
    tests.fixtures()
    tests.Search=upgrade.Search
    tests.chain(30,False)
    tests.chain(30,True)
    tests.planted()
    three_players()


def three_players():
    samples=[(1,1,1),(1,2,5),(2,3,7),(4,9,10),(2,11,11),(1,5,23)]
    count=0
    for V in samples:
        for cols in product(range(1,8),repeat=3):
            D=[{j for j,c in enumerate(cols) if (c>>p)&1} for p in range(3)]
            choices=[[p for p in range(3) if j in D[p]] for j in range(3)]
            opt=max(min(sum(V[j] for j,t in enumerate(a) if t==p) for p in range(3))
                    for a in product(*choices))
            ans=upgrade.approximate(V,D)
            assert all(ans[p]<=D[p] for p in range(3))
            assert len(upgrade.union(ans.values()))==sum(map(len,ans.values()))
            val=min(sum(V[j] for j in T) for T in ans.values())
            assert val<=opt<=Q(3801,1000)*val
            count+=1
    print("Three player comparisons at 3801/1000",count)


def tight():
    for module in (search,upgrade):
        for gamma in (Q(1,10),Q(1,1000)):
            T=module.Search
            for V,D,success in [
                ([Q(3,5),Q(2,5)],[{0,1}],True),
                ([1],[{0}],True),
                ([],[set()],False),
                ([Q(99,100)],[{0}],False),
                ([],[],True),
                ([Q(1,2),Q(1,2)],[{0,1},{0,1}],False)]:
                a=T(V,D,gamma)
                assert (a.run() is not None)==success
            # One contested item and one free item give exactly 1.
            # The input proposal has three items and is g-minimal.
            V=[Q(3,5),Q(2,5),gamma,Q(2,5),1-gamma]
            a=T(V,[{0,1,2},{0,3},{2,4}],gamma)
            a.E={1:frozenset({0,3}),2:frozenset({2,4})}
            a.audit()
            D=frozenset({0,1,2})
            assert a.minimal(D,a.g)==D
            assert a.shortcut([(0,D)],{1,2})==(0,frozenset({0,1}),1)
            assert a.shortcut([(0,D)],{2})==(0,frozenset({0,1}),None)
            assert a.shortcut([(0,D)],set())==(0,frozenset({0,1}),None)
            # Synthetic lookup test only. Such a tie is unreachable
            # after one release in a stable branch.
            b=gamma/8
            V=[b,1-b, Q(1,2),Q(1,2),Q(1,2),Q(1,2)]
            a=T(V,[set(range(6)),{0,1},{2,3}],gamma)
            a.E={1:frozenset({0,1}),2:frozenset({2,3})}
            P=[(0,frozenset({2,4})),(0,frozenset({0,1}))]
            assert a.shortcut(P,{2})[-1]==2 and a.shortcut(P[::-1],{2})[-1] is None
            # The strict cutoff permits reuse at exact equality.
            V=[b,b,1-2*b]
            for j in range(2):
                V.extend([(1+gamma-b)/4]*4)
            T0={0,1}|set(range(3,11))
            D=[T0,{0,1,2}]
            E={1:frozenset({0,1,2})}
            for j in range(3,11):
                E[len(D)]=frozenset({j,len(V)})
                D.append(set(E[len(D)]))
                V.append(1-V[j])
            def order(items):
                seq=[0,3,4,5,6,1,7,8,9,10]
                return sorted(items,key=lambda q:seq.index(q) if q in seq else 20+q)
            a=T(V,D,gamma,order)
            a.E=E
            a.audit()
            assert a.build(*a.audit(0)) is None
            assert a.stats["reuse"]==1 and a.stats["branch"]==1
            a.audit(0)
    print("Both decision routines pass exact cutoff, tie, trimming, empty and unit tests")


def enumerations():
    gamma=Q(1,1000)
    alpha=Q(19,5)+gamma
    small=Q(1,2**61-1)
    samples=[[0,0,0,0],[small,Q(3,5),Q(5,9),Q(1,17)],
             [1,1,1,2],[0,2,3,7],[Q(17,19),Q(4,5),Q(5,13),Q(1,31)]]
    count=0
    for V in samples:
        for cols in product(range(1,4),repeat=4):
            D=[{j for j,c in enumerate(cols) if (c>>p)&1} for p in (0,1)]
            def score(X):
                return min(sum((V[j] for j in T),Q(0)) for T in X)
            opt=max(score([{j for j,v in enumerate(assign) if v==p} for p in (0,1)])
                    for assign in product(*[[p for p in (0,1) if j in D[p]] for j in range(4)]))
            ans=upgrade.approximate(V,D,gamma)
            assert not ans[0]&ans[1] and all(ans[p]<=D[p] for p in (0,1))
            val=score(ans.values())
            assert val<=opt<=alpha*val
            count+=1
    # Fictitious oracle above the feasible region can answer arbitrarily.
    for opt in range(10):
        for mask in range(1<<9):
            lo,hi=0,10
            while hi-lo>1:
                t=(lo+hi)//2
                if t<=opt or mask>>(t-1)&1:
                    lo=t
                else:
                    hi=t
                assert hi>opt
            assert lo>=opt
    print("Additional comparisons",count,"and 5120 binary search patterns")


if __name__=="__main__":
    audit_old()
    tight()
    upgrade_fixtures()
    enumerations()
