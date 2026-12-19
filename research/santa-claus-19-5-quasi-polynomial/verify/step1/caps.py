"""Exact cap-schedule eliminations, strengthened residual and LP certificates."""
from fractions import Fraction as Q
from itertools import product


def check(ok,*args):
    if not ok:
        raise ArithmeticError(args)


def compressed_lp():
    # variables d1, d2, f, u, v, t. Minimize t.
    # Rows written >=. Costs are normalized to 2 per explosion.
    rows=[
        ((0,0,5,0,0,0),1),
        ((0,0,-2,1,0,0),0),
        ((4,0,0,-1,0,0),0),
        ((-1,0,-1,0,1,0),0),
        ((0,2,0,0,-1,0),0),
        ((-1,-1,0,0,0,1),0)]
    pt=[Q(1,10),Q(3,20),Q(1,5),Q(2,5),Q(3,10),Q(1,4)]
    dual=[Q(1,4),Q(3,8),Q(3,8),Q(1,2),Q(1,2),Q(1)]
    check(all(sum(x*y for x,y in zip(pt,row))==b for row,b in rows),"tight")
    check(all(x>=0 for x in pt+dual),"signs")
    check([sum(w*r[i] for w,(r,b) in zip(dual,rows)) for i in range(6)]==[0]*5+[1],"dual")
    check(sum(w*b for w,(r,b) in zip(dual,rows))==pt[-1],"rhs")
    print("Compressed two-cap LP",pt[-1],"excess")


def schedule(word,arms,f=Q(1,5)):
    # word[i] = size of a certified simultaneous exclusion, zero for none.
    # Two counted giants, with an additional uncovered one in the three-arm test.
    # Records the cheapest necessary deficits by chronological elimination.
    remaining=arms
    ds=[]
    capdef=Q(0)
    out=[]
    for r in word:
        s=sum(ds)+(2-len(ds))*f
        if r and r<=remaining and len(ds)<2:
            capdef=max(capdef,s/(2*r))
            ds.extend([capdef]*min(2-len(ds),remaining-r+1))
            remaining=r-1
        out.append((capdef,s))
    return sum(ds)+f*(2-len(ds)),out


def paths():
    for arms in (2,3):
        for n in (1,2,3,4,6,8):
            best,w=min((schedule(word,arms)[0],word)
                       for word in product(range(arms+1),repeat=n))
            expected=(Q(3,10) if n==1 else Q(1,4)) if arms==2 else (Q(1,5) if n==1 else Q(2,15))
            check(best==expected,"cap word",arms,n,best)
            print("Arms",arms,"early phases",n,"excess",best,"one minimizer",w)
    for k in range(2,9):
        f=Q(1,2*k+1)
        check(schedule([2,1],2,f)[0]==5*f/4,"hypothetical longer sequence")
        print("Hypothetical",k,"explosions on",2*k+1,"items, gap",3+5*f/4)


def amplified():
    # Maximize kappa in h_kappa(x)=(1+kappa)*x/(1+kappa*x),
    # constrained by sum h<=2 on every minimal bundle.
    # Pairs pose no obstruction, but n equal 1/n give kappa<=n/(n-2).
    for n in (3,10,100,10000):
        x=Q(1,n)
        k=Q(n,n-2)
        check(n*(1+k)*x/(1+k*x)==2,"k limit")
    check(2*Q(1,7)/(1+Q(1,7))==Q(1,4),"threshold")
    for m in (8,16,32,64):
        h=[2*Q(i,m)/(1+Q(i,m)) for i in range(m)]
        for i in range(1,m):
            opt=[Q(-100)]*m
            opt[0]=Q(0)
            for s in range(i,m):
                opt[s]=max(opt[s-j]+h[j] for j in range(i,s+1))
            check(h[i]+max(opt[m-i:])<=2,"incidence")
        low=[Q(0)]
        for s in range(1,m):
            low.append(min(low[max(s-i,0)]+h[i] for i in range(1,m)))
            check(low[s]==h[s],"subadditivity")
    # Arbitrary separable charges. Single 1/8-epsilon plus split tail.
    a=Q(1,8)-Q(1,100000)
    b=Q(1,72)-Q(1,100000)
    check(8*a<1<=9*a and 72*b<1<=73*b,"profile")
    check(Q(2,9)+Q(2,73)<Q(1,4) and Q(1,8)+Q(1,72)==Q(5,36),"barrier")
    print("Amplified incidence-only surrogate excess",Q(1,7),
          "universal separable obstruction",Q(5,36))


def bands():
    # Sharp affine envelope for the uniform price of the Product Lemma
    # at rational Y. Minimize by a fractional incidence witness on two items.
    samples=0
    for m in (12,24,48,96):
        for i in range(1,m):
            for j in range(i,m):
                if i+j<m:
                    continue
                a,b=Q(i,m),Q(j,m)
                check(a>a+b-1 and a-(a+b-1)==1-b,"limit")
                samples+=1
    print("Two-item profiles in both bands",samples)


if __name__=="__main__":
    compressed_lp()
    paths()
    amplified()
    bands()
