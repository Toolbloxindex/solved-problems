"""One dimensional moment generators and integrated interpolation residuals."""
from functools import lru_cache
from math import comb, factorial
from exact import F, I, S, num, exp, gauss, SIG

D = 1 << 64
ROOTS = [num(factorial(k)).root() for k in range(22)]
NODES = [0,5,19,39,61,81,95,100]


def lagrange():
    # Power coefficients of the cardinal polynomials on the unit panel.
    polys = []
    for m in NODES:
        c = [F(1)]
        for n in NODES:
            if m != n:
                c = [(100*u-n*v)/(m-n) for u,v in zip([0]+c,c+[0])]
        polys.append(c)
    return list(zip(*polys))


def integers(rows):
    den = 1
    for row in rows:
        for x in row:
            den *= (x*den).denominator
    return den, [[int(x*den) for x in row] for row in rows]


DEN, INV = integers(lagrange())
BC, BERN = integers([[F(comb(j,k),comb(7,k)) for k in range(8)] for j in range(8)])
HIL = factorial(43)
GRAM = [[HIL//(i+j+1) for i in range(22)] for j in range(22)]


@lru_cache(None)
def endpoint(n):
    x = num(n,256)
    return gauss(x)*SIG/2, exp(-x*x/2)*SIG/2


def weights(a,b):
    # Integrals of t^k, t=(s-a)/(b-a), against the standard normal.
    l,fl = endpoint(a)
    r,fr = endpoint(b)
    x,w = num(a,256),num(b-a,256)
    u = [r-l]
    for k in range(7):
        u.append(((k*u[k-1])/w+(fl if k==0 else 0)-fr-x*u[k])/w)
    z = [comb(7,j)*sum((-1)**k*comb(7-j,k)*u[j+k] for k in range(8-j)) for j in range(8)]
    assert all(v.l > 0 for v in z)
    return z


def panel(a,b):
    w = weights(a,b)
    # All control point contributions have scale D up to error one.
    res = [[] for _ in w]
    err = []
    height = endpoint(max(a,0) if b>0 else b)[1]
    prev, he = [], [1]
    for j in range(22):
        den = 256**j
        norm = ROOTS[j]*den
        values = [sum(t*n**k*100**(j-k) for k,t in enumerate(he)) for n in NODES]
        common = DEN*100**j
        poly = [sum(x*y for x,y in zip(row,values)) for row in INV]
        for col,row,mass in zip(res,BERN,w):
            c = sum(x*y for x,y in zip(row,poly))
            col.append((mass*c/(BC*common)/norm).scaled(D))
        dif = [x*common-y for x,y in zip(he+[0]*22,poly+[0]*22)][:j+1]
        sq = sum(x*sum(y*t for y,t in zip(dif,row)) for x,row in zip(dif,GRAM))
        assert sq >= 0
        err.append((num(sq,HIL).root()/common/norm*height*(b-a)/256).h)
        nxt = [a*v+(b-a)*t for v,t in zip(he+[0],[0]+he)]
        for k,r in enumerate(prev):
            nxt[k] -= 256**2*j*r
        prev,he = he,nxt
    return res,err


def mesh(pts,panels):
    assert pts[0] == -2304 and pts[-1] == 2304
    cols,err = [],[0]*22
    for a,b in zip(pts,pts[1:]):
        assert a < b
        res,e = panels[(a,b)]
        if cols:
            cols[-1] = tuple(x+y for x,y in zip(cols[-1],res[0]))
        else:
            cols.append(tuple(res[0]))
        cols.extend(map(tuple,res[1:]))
        err = [x+y for x,y in zip(err,e)]
    # Mills bound, Cauchy and rounding of at most two terms per column.
    tail = (2*endpoint(2304)[1]/9).root().h
    return cols, [I(0,x+tail+2*len(cols)*(S//D)) for x in err]
