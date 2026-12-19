"""Arithmetic criteria. All tuples list the degrees, which are also quotas."""
from itertools import permutations
from functools import lru_cache


def profiles(n, core=True):
    end=(n-1)//2 if core else n-3
    for p in range((n+3)//4,end+1):
        for q in range((n-p+2)//3,min(p,n-p-2)+1):
            for u in range((n-p-q+1)//2,min(q,n-p-q-1)+1):
                yield p,q,u,n-p-q-u


def pure_ok(b,d,k):
    return not (sorted([b,d,k])[1]==1 and (b+d+k)%2)


def halves(a,b,c,d):
    N=(a+b+c+d)//2
    if N%2 or a<b:
        return
    lo=max(d%2,a-b-min(c,N-c))
    lo+=(d-lo)%2
    if lo<=min(a-b,d,N-d):
        return lo


def thirds(a,b,c,d):
    """Two equal groups k and one group l. The D parts partition D."""
    n=a+b+c+d
    N=n//2
    if a<b or 3*d>2*(N-b):
        return
    for delta in range(d%2,min(a-b,d)+1,2):
        i,v=(d-delta)//2,(d+delta)//2
        x,y=(c-(a-b-delta))//2,(c+(a-b-delta))//2
        if x<2*i or y<2*v:
            continue
        for k in range(max(v,(y+1)//2,1),(N-max(1,v))//2+1):
            l=N-2*k
            m=2*k
            # A symbol in the special support has x,y uses across l and k.
            # Allocate tickets for the special group by category.
            floors=[i,0,max(0,l-y+v)]
            caps=[x-i,y-x,l-v]
            # Require both i and v lower bounds after splitting.
            # Enforce extra bounds on the last category and inner count.
            floors[0]=max(i,x-k)
            caps[2]=min(l-v,l-y+k)
            totals=[l*x,l*(y-x),l*(m-y)]
            if all(low*m<=num<=high*m for low,num,high in zip(floors,totals,caps)):
                yield delta,k


@lru_cache(None)
def packets(n,u,t):
    """Groups with f or f+1 D occurrences per supported label."""
    N=n//2
    s=u+t
    if s>(N+1)//2:
        return
    for g in range(s-1,t,-1):
        R=g-t
        f=u//R
        # The odd-sized group absorbs one singleton.
        for h in range(N+1):
            k,r=divmod(N-h,g-1)
            lengths=[2*h+1]+[2*k]*(g-1-r)+[2*k+2]*r
            if all(n-l*t>=2*u and 0<=l*u-f*(n-l*t)<=n-l*t and
                   l*u<=(n-l*t)*((l+1)//2) and l>1 for l in lengths):
                return f,lengths


def gap(a,t,c,u):
    n=a+t+c+u
    N=n//2
    k,e=divmod(N,2)
    h=N-t-u
    if not (a>t+u and t+1+e<=u<=k):
        return False
    z=min(t,h+1) if e else 0
    return (N-h)*(h+1)-z<=k*(2*h+1)


def choices(tup):
    n=sum(tup)
    N=n//2
    p,q,u,t=sorted(tup,reverse=True)
    order=list(dict.fromkeys(permutations((p,q,u,t))))
    if n%2:
        if u==t==1 and n%4==1 and n>=9:
            yield "unit",(p,t,q,u),None
        for a,b,c,d in order:
            if gap(a,b,c,d):
                yield 'gap',(a,b,c,d),None
        for a,b,c,d in order:
            if a>b+d and b<=d and (res:=packets(n,d,b)):
                yield 'packets',(a,b,c,d),res
        return
    if N%2==0:
        delta=halves(p,t,q,u)
        if delta is not None:
            yield 'halves',(p,t,q,u),delta
        if p==t>=3:
            yield 'balanced',(p,q,u,t),None
    for a,b,c,d in order:
        if a>=b+d and pure_ok(b,d,N-b-d):
            yield 'pure',(a,b,c,d),None
    for a,b,c,d in order:
        if 3*a<=n and a>=b>d and d%2==0 and (N%3!=2 or b>d+1 or 2*b<=N):
            yield 'nested',(a,b,c,d),None
        if N%2 and 2*a<=N and a>=b and d<2*b and d%2==0:
            yield 'pairs',(a,b,c,d),None
    for a,b,c,d in order:
        if d%2 and a>=b:
            for par in thirds(a,b,c,d):
                yield 'thirds',(a,b,c,d),par


@lru_cache(None)
def decide(tup):
    tup=tuple(sorted((x for x in tup if x),reverse=True))
    n=sum(tup)
    if len(tup)<=3:
        return 'three',tup,None
    p,q,u,t=tup
    if 2*p>=n:
        if decide(tuple(sorted((q,u,t,2*p-n),reverse=True))):
            return 'dominant',tup,None
        return None
    return next(choices(tup),None)


if __name__=='__main__':
    from collections import Counter
    for n in range(4,51):
        counts=Counter()
        for tup in profiles(n):
            info=decide(tup)
            counts[info[0] if info else 'left']+=1
        print(n,dict(counts))
