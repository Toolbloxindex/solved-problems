"""Piecewise affine prices and exhaustive rational cell checks."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from bisect import bisect_right

X = tuple(Q(t, 60) for t in (0, 6, 15, 16, 18, 20, 28, 30, 32, 33, 42, 48, 60))
Y = tuple(Q(t, 210) for t in (0, 30, 70, 75, 84, 90, 120, 126, 135, 140, 180, 210, 210))
SLOPES = tuple((d-c)/(b-a) for a,b,c,d in zip(X,X[1:],Y,Y[1:]))


def price(t):
    t = Q(t)
    if not 0 <= t <= 1:
        raise ValueError(t)
    i = min(len(X)-2, bisect_right(X,t)-1)
    return Y[i] + (t-X[i])*SLOPES[i]


def verify():
    assert min(SLOPES) >= 0 and max(SLOPES) == Q(10,7)
    assert min(y/x for x,y in zip(X[1:-1],Y[1:-1])) == Q(6,5)
    assert max(y/x for x,y in zip(X[2:],Y[2:])) == Q(75,56)
    lower = Q(6,25)
    assert Q(75,56)*(2+lower) == 3
    assert all(price(x)*(2+x) <= 3*x for x in X[:3])
    assert all(k+(Q(14,5)-k)*Q(6,5) >= 3 for k in (0,1))
    # A vertex of the triangular subdivision fixes two of x,y,x+y.
    r = Q(4,5)
    assert all(price(x)+price(r-x) == 1 for x in X if x<=r)
    vertices = set()
    for a,b in product(X, repeat=2):
        for x,y in ((a,b),(a,b-a),(b-a,a)):
            if min(x,y) >= 0 and x+y <= r:
                vertices.add((x,y))
                assert price(x)+price(y) >= price(x+y), (x,y)
    print("Subadditivity vertices",len(vertices))
    # Sum of the residual coordinates is 1. Each coordinate has
    # either its own knot boundary or the lower bound m.
    for k in range(1,5):
        cases = set()
        for t in (lower, *X):
            if not lower <= t <= 1:
                continue
            for fixed in combinations_with_replacement(sorted({t}|{x for x in X if x>=t}),k-1):
                last = 1-sum(fixed)
                if last >= t:
                    cases.add((t,tuple(sorted(fixed+(last,)))))
        for j in range(1,k+1):
            for fixed in combinations_with_replacement(X,k-j):
                t = (Q(1)-sum(fixed))/j
                if t>=lower and all(x>=t for x in fixed):
                    cases.add((t,(t,)*j+fixed))
        bound = max((price(t)+2*sum(map(price,s)),t,s) for t,s in cases)
        assert bound[0] <= 3, bound
        print("Residual length",k,"vertices",len(cases),"maximum",bound[0])
    for k in (1,2,7,101,1000):
        sharp(k)
    assert Q(99,26)-Q(19,5)==Q(1,130)
    print("Lower certificate and improvement",Q(1,130))


def sharp(k):
    # A finite chain of forced lower and upper prices. The conflicting
    # last bounds concern the very same rational item size.
    d=Q(1,30*k)
    r=1-d
    lo={}
    hi={r:Q(1)}
    assert 2*r>=1 and r<1
    def column(x,y):
        assert min(x,y)>0 and max(x,y)<1 and 3*r+x+y>=Q(19,5)-5*d
        return 3-2*hi[r]
    def overlap(x,y,n):
        # n copies of x and one y per set. Share exactly one x.
        assert n*x+y>=1 and n*x+y-min(x,y)<1 and 0<min(x,y)<=max(x,y)<1
        return 2*n-1
    b=Q(2,5)-d
    lo[b]=column(b,b)/2
    for j in range(k):
        u=j*d
        a=Q(3,10)+u
        c=Q(1,2)-u-d
        h=Q(1,2)+u
        t=Q(3,10)-u-d
        z=Q(2,5)+2*u+d
        assert b==Q(2,5)-2*u-d
        hi[a]=(3-2*lo[b])/overlap(a,b,3)
        lo[c]=column(a,c)-hi[a]
        hi[h]=(3-overlap(c,h,2)*lo[c])/2
        lo[t]=column(h,t)-hi[h]
        hi[z]=(3-overlap(t,z,3)*lo[t])/2
        b-=2*d
        lo[b]=column(z,b)-hi[z]
    assert b==a and lo[b]==Q(1,2)>hi[b]==Q(2,5)
    print("Price contradiction",k,"rounds at",b)


if __name__ == "__main__":
    verify()
