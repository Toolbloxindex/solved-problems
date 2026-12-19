"""Checked coverage counts. A negative decision is only a method boundary."""
from collections import Counter
from math import comb,perm,prod
from profiles import profiles,decide,gap,halves
from core import short_counts


def arithmetic():
    totals=Counter()
    for n in range(4,61):
        for T in profiles(n):
            p,q,u,t=T
            N=n//2
            res=decide(T)
            odds=sum(w%2 for w in T)
            totals[n%2,odds,'hit' if res else 'left']+=1
            if n>4 and n%4==0:
                assert res
                if p<u+t and p>t:
                    assert halves(p,t,q,u)!=None
            if n%2==0 and p>=u+t:
                assert bool(res)==(N%2==0 or u>1)
            if n%2==0 and not odds:
                assert res
            if n%2 and p>u+t and t+1+N%2<=u<=N//2:
                assert gap(p,t,q,u) and res
            if res and res[0]=='nested':
                a,b,c,d=res[1]
                short_counts(n,N,a,b,d,a,b,d)
    print('Non-dominant profiles through rank 60, including ranks four and five')
    for key in sorted(totals):
        print('Rank parity %s, odd entries %s, %s'%key,totals[key])
    for n in range(6,15):
        print('Remaining non-dominant rank',n,[T for T in profiles(n) if not decide(T)])
    for k in range(2,101):
        n=4*k+1
        D=[1]
        for i in range(2*k+1):
            D.append(D[-1]*(n-2*i))
        P=D[-1]
        for s in range(2*k+1):
            for t in range(min(s,2*k-s)+1):
                m=2*k+1-s-t
                assert (1<<m)*P<=2*D[s]*D[t]*perm(n-2*t,m)
        if k==2:
            assert 81*(comb(9,2)+comb(9,4))*2+comb(9,2)*P<81*P
        else:
            assert 1<<(n+1)<P
    print('Unit family integer bounds, k from 2 through 100')
    assert not gap(5,1,3,2)
    assert 2*2*7-2*6>22-2*6
    print('Checked failed gap and short-group orderings')


if __name__=='__main__':
    arithmetic()
