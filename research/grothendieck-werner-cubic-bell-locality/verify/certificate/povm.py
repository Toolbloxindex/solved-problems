"""Directed rational checks for both one-sided inclusions."""
from fractions import Fraction as F
from math import isqrt
import cubic

P = F(314159, 100000)
Q = F(314160, 100000)
D = 10**12
R1 = F(6393,10000)
R2 = F(588039,10**6)


def root(x):
    assert x >= 0
    return F(isqrt(x.numerator*D*D//x.denominator), D)


def check_fourth(lo,q,y,angles,v):
    a = 3*lo - 4*lo**3
    if not angles:
        assert y==0 and q*(a*(1-q)-v)>=0
        return
    top = 1-2*q
    assert len(angles)==32 and 0<y<top<=1
    assert (1-lo*lo)*(1-y*y)<=(v+lo*y)**2
    dz = (top-y)/len(angles)
    vals = [root(1-(y+j*dz)**2) for j in range(len(angles)+1)]
    radial = vertical = length = 0
    for j,u in enumerate(angles):
        t = F(u,10000)
        assert 0<=t<=F(3,2)
        sn = t-t**3/6+t**5/120-t**7/5040
        assert sn>=0
        radial += sn*(vals[j]+vals[j+1])/2
        vertical += t*(y+(2*j+1)*dz/2)
        length += t
    for depth in (a,F(1)):
        patch = dz*(root(1-depth**2)*radial+depth*vertical-v*length)
        assert patch>=0 and 2*Q*q*(depth*(1-q)-v)+patch>=0


def edge_bound(h):
    return 2*h*h/(1-2*h*h)


def lift(path, R, v, b):
    k = v/R
    assert v+b*k <= F(1,2)+b and F(867,1000) < k
    assert root(F(8,9))*(1-(Q/25)**2/2) > k
    assert F(53,10)*(1-Q*(F(46,100)-F(1,3))) > Q
    lo = F(0)
    count = 0
    with open(path, encoding='ascii') as f:
        for line in f:
            i,j,m,*angles = map(int,line.split())
            hi, q, y = F(i,300000), F(j,10**6), F(m,10**6)
            assert lo < hi <= F(1,3) and 0 <= q <= F(27,100)
            assert lo > 0 or q == 0
            check_fourth(lo, q, y, angles, v)
            A = F(1,4)-4*q*(root(q)+F(1,D))/(3*P)*(1-3*q/10-3*q*q/56)
            r = root(1-hi*hi)
            s = r*root(F(3,4))
            c = A+b/3
            w = (1-q)*(v-lo*q)
            assert A > 0 and 3*c*s >= w+b*k and 3*A*s >= w
            assert c*r*P/2-w >= F(53,10)*c*(k-s)
            if lo < 2*v-1:
                C = edge_bound(hi)
                length = root(1-C*(1+C)/2)
                assert (2*A+b)*length >= w*(1-2*edge_bound(lo)/Q)+b*k
            lo = hi
            count += 1
    assert lo == F(1,3)
    print('POVM inclusion', R, 'to', v, 'verified on', count, 'height intervals')


def verify():
    cubic.verify()
    assert cubic.V>R1
    lift('caps.txt', R1, R2+F(1,10**8), F(1098,1000))
    assert R2>F(585,1000)>F(5747,10000)>F(627669,1118930)
