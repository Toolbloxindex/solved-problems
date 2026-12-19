"""Finite exact checks. Run with python3 -B tests.py."""
from search import Search, approximate, check, Q, union, price, Counter
from itertools import product, combinations, combinations_with_replacement
from random import Random


def inequalities():
    s=Q(21,26)
    # Positive affine numerator in the comparison after clearing denominators.
    for a in (Q(1,2),Q(3,4)):
        check(6*(2+s-a)>5*(3-a),"derivative")
    check(9*25>6*36 and price(Q(1,2))+price(s-Q(1,2))==1,"minimum")
    check(min(Q(6,5)*(2+s),1+Q(6,5)*(1+s))>=3,"light cases")
    check(Q(47,16)==2+Q(3,2)*Q(5,8),"branch")
    for g in [Q(1,100),Q(1,1000),Q(1,10)]:
        check(Q(1,2)+(g/8)/g==Q(5,8),"multiplicity")
    count=0
    for m in (13,24,52,130):
        # DP for one-minimal edges. Once the smallest item i is fixed,
        # maximize the cost of the remainder of size in [m-i,m).
        w=[price(Q(i,m)) for i in range(m)]
        check(all(x<=y for x,y in zip(w,w[1:])),"monotone")
        for i in range(1,m):
            dp=[Q(-100)]*m
            dp[0]=Q(0)
            for a in range(i,m):
                dp[a]=max(dp[a-j]+w[j] for j in range(i,a+1))
            check(w[i]+2*max(dp[m-i:])<=3,"flat")
            count+=1
        L=(73*m+25)//26
        dp=[Q(0)]
        for a in range(1,L+1):
            dp.append(min(dp[max(a-i,0)]+w[i] for i in range(1,m)))
        check(dp[L]>=3,"column")
    print("Pricing DP",count,"minimum sizes and four configuration grids")


def planted():
    rng=Random(127)
    def shuffle(it):
        x=sorted(it)
        rng.shuffle(x)
        return x
    total=Counter()
    for test in range(500):
        n=rng.randrange(2,11)
        k=rng.randrange(1,5)
        V=[]; D=[]; loads=Counter()
        patterns=[[99]*4,[49]*8,[96,96,96,49,49],[35]*11,[64]*6,[97,97,96,93]]
        cols=[]
        for i in range(n):
            start=len(V)
            V.extend(Q(x,100) for x in rng.choice(patterns))
            cols.append(set(range(start,len(V))))
        thin=list(range(len(V)))
        perms=[shuffle(range(n)) for j in range(k)]
        for i in range(n):
            fats=set(range(len(V),len(V)+k-1))
            V.extend([Q(4)]*(k-1))
            for j in range(k):
                col=cols[perms[j][i]]
                check(sum(V[t] for t in col)>=Q(99,26)+Q(1,100),"column")
                D.append(fats|col|{rng.choice(thin) for h in range(2)})
                for t in fats|col:
                    loads[t]+=Q(1,k)
        check(all(loads[t]==1 for t in range(len(V))),"fractional point")
        alg=Search(V,D,order=shuffle)
        check(alg.run() is not None,"failed promise",test)
        total.update({key:v for key,v in alg.stats.items() if key!="maxdepth"})
    print("500 feasible starts from empty",dict(total))


def chain(n,occupied):
    # q0 uncovered. p_i has the incoming pair. q_i is fat matched.
    V=[]; D=[set()]; E={}
    def items(k):
        a=len(V)
        V.extend([Q(99,100)]*k)
        return set(range(a,a+k))
    q=0
    witness={}; cp=[]
    for j in range(n):
        X=items(1); F=items(1); Y=items(1); H=items(1)
        D[q]|=X|Y|F|H
        witness[q]=X|Y|F|H
        fat=len(V)
        V.append(Q(4))
        nq=len(D); D.append({fat})
        p=len(D); D.append(X|Y|{fat})
        E[p]=X|Y; witness[p]={fat}
        cp.append((p,nq))
        for letter in ([F,H] if occupied else [H]):
            a=len(D)
            E[a]=letter|items(1)
            witness[a]=items(4)
            D.append(E[a]|witness[a])
        q=nq
    witness[q]=items(4)
    D[q]|=witness[q]
    a=Search(V,D)
    check(all(a.M[next(iter(witness[p]))]==q for p,q in cp),"matching")
    a.E={p:frozenset(v) for p,v in E.items()}
    check(len(union(witness.values()))==sum(map(len,witness.values())),"integral")
    check(all(v<=D[p] and a.val(v)>=a.alpha for p,v in witness.items()),"promise")
    check(a.run() is not None and a.stats["maxdepth"]==n,"chain")
    check(a.stats["cascade"]==n and a.stats["flip"]==n,"cascade")
    check(a.stats["convert"]==(n if occupied else 0),"mutation")
    print("Chain length",n,"occupied",occupied,dict(a.stats))


def fixtures():
    # Two proposals on three true blockers. The first release is not pivotal.
    # A fourth blocker touches both through tiny items.
    # Supply many small values in distinct bundles for a shrink replay.
    V=[Q(26,100)]*40
    D=[set(range(4))]; E={}
    for i in range(4):
        E[i+1]={i,4+3*i,5+3*i,6+3*i}
        D.append(E[i+1]|set(range(16+4*i,20+4*i)))
    a=Search(V,D)
    a.E={p:frozenset(x) for p,x in E.items()}
    # In this small internal fixture the first player has only one output bundle.
    # Audit transitions with a separate CLP-feasible construction below.
    A=[(0,frozenset(range(4)))]
    a.stack=[(A,set(E))]
    a.audit(0)
    check(not a.release(0,frozenset(range(16,20)),1),"shrink")
    a.audit(0)
    check(a.stats['shrink']==1,"shrink counter")
    # Mixed size construction exercising limited overlap and a second hit.
    V=[]; E={}; D=[set()]
    for h in range(4):
        j=len(V); V.extend([Q(1,1000)]+[Q(1009,4000)]*4)
        D[0].update(range(j,j+5))
    # Build uses first occurrences at positions 0 and 5 on one owner.
    V.extend([Q(999,1000)])
    E[1]={0,5,20}
    # Make the common bundle minimal even with two small items.
    V[20]=Q(998,1000)
    D.append(set(E[1]))
    for j in sorted(D[0]-{0,5}):
        p=len(D)
        E[p]={j,len(V)}
        V.append(1-V[j])
        D.append(set(E[p]))
    for p in list(E):
        D[p].update(range(len(V),len(V)+4))
        V.extend([Q(99,100)]*4)
    a=Search(V,D)
    a.E={p:frozenset(x) for p,x in E.items()}
    check(a.val(D[0])>=a.alpha and a.run() is not None,"mixed")
    print("Mixed case",dict(a.stats))
    check(a.stats['reuse']>0 and a.stats['shrink']>0,"overlap")


def exchange():
    # Families of players that can simultaneously take two items.
    N=[{0,1},{1,2},{2,3}]
    def indep(S):
        return len(union(N[i] for i in S))==2*len(S)
    def rank(S):
        return max(k for k in range(len(S)+1) if any(indep(T) for T in combinations(S,k)))
    A={0,1}; B={1,2}
    check(rank(A)+rank(B)==2<rank(A&B)+rank(A|B)==3,"submodularity")
    # Splitting one pair may satisfy two requests only if their full supports fit.
    check(not any(set(u).isdisjoint(v) for u in combinations({0,2},2)
                  for v in combinations({1,2},2)),"common free item")
    # A feasible vertex: three fat pairs. A_i requests four shared media, B_i private.
    # Tiny cyclic rows force all A weights equal. Count choices.
    good=bad=Q(0)
    for choices in product(range(2),repeat=3):
        mass=Q(1,3)**sum(choices)*Q(2,3)**(3-sum(choices))
        if sum(choices)>2:
            bad+=mass
        else:
            good+=mass
    check((good,bad)==(Q(26,27),Q(1,27)),"rounding")
    check(4*7978+8==8*3989+8==31920 and 7978+8<8000,"tiny")
    print("Exchange and rounding verified, loss probability",bad)


def finite():
    # Every desire pattern on three players and three items, six value vectors.
    total=0
    for V in [(1,1,1),(1,2,5),(2,3,7),(4,9,10),(2,11,11),(1,5,23)]:
        for cols in product(range(1,8), repeat=3):
            D=[{i for i,c in enumerate(cols) if c>>p&1} for p in range(3)]
            choices=[[p for p in range(3) if j in D[p]] for j in range(3)]
            opt=max(min(sum(V[i] for i,w in enumerate(a) if w==p) for p in range(3))
                    for a in product(*choices))
            ans=approximate(V,D)
            got=min(sum(V[i] for i in ans[p]) for p in range(3))
            check(got<=opt and got*(Q(99,26)+Q(1,100))>=opt,"enumeration")
            total+=1
    print("Brute force integral comparisons",total)


if __name__=="__main__":
    inequalities()
    exchange()
    fixtures()
    chain(40,False)
    chain(40,True)
    planted()
    finite()
