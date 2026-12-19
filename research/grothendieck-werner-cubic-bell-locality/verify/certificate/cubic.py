"""Finite tests for the cubic response and the supporting face inequalities."""
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
import sphere

D = 10**15
PI = 3141592653589793
R,B,T,A = F(69197,100000),F(52917,100000),F(77745,100000),F(893,1000)
V,Q = F(63930001,10**8),F(322,1000)


def root(x):
    return F(isqrt(x.numerator*D**2//x.denominator),D)


def cosint(x):
    assert abs(x) <= 5*D
    v = y = D
    for j in range(1,21):
        v = -v*x*x//(D*D*(2*j-1)*(2*j))
        y += v
    return y


def atanint(x):
    assert abs(x) <= D//2
    y,v = 0,x
    for j in range(27):
        y += v//(2*j+1)
        v = -v*x*x//(D*D)
    return y


def primitive(a,z,r):
    g = (a+z*r//D)//2
    return g,(3*g+z*r**3//D**3)//4


def tetra():
    # Integrate over the folded sector with largest absolute coordinate z.
    M = 40000
    vals = []
    end = primitive(PI//2,D,0)
    for t in (9315,9335):
        z = t*(D//10000)
        r = isqrt(D*D-z*z)
        vals.append(primitive(PI//2-atanint(D*r//z),z,r))
    sums = [[0,0],[0,0]]
    for i in range(M):
        c = cosint((2*i+1)*PI//(8*M))
        a = PI//4-atanint((D-c)*D//(D+c))
        d = isqrt(c*c+D*D)
        z,r = c*D//d,D*D//d
        base = primitive(a,z,r)
        for j,p in enumerate((1,3)):
            top = (D-z**(p+1)//D**p)//(p+1)
            for total,cut in zip(sums,vals):
                total[j] += top+c**p*(2*cut[j]-base[j]-end[j])//D**p
    err = F(12,M)+F(1,10**8)
    for sign,(s,t) in zip((1,-1),sums):
        x,y = F(3*s,M*D),F(3*t,M*D)
        assert sign*(y-3*x/5) > 2*err
        assert root(F(5))*(x-err)/3 > A


@lru_cache(None)
def coslow(a):
    return F(cosint(a*D//1)-10000,D)


def constants():
    assert PI < F(sphere.PI*D,sphere.U)-F(1,D)
    assert PI+1 > F(sphere.PI*D,sphere.U)+F(1,D)
    assert 5**42*D < factorial(42)
    lam = root(F(5,3))
    assert lam*(F(1,2)-(3-root(F(13,2)))/5) > B
    pi = F(PI,D)
    for sign,a in ((-1,F(11238265,10**7)),(1,F(11238266,10**7))):
        s,t = coslow(2*a-pi/2),coslow(4*a-pi/2)
        assert sign*(a/8-s/4-5*t/32-pi/32) > F(1,10**10)
        assert lam*3*root(F(3))*(a+s/2-pi/4)/(2*pi) > T+F(1,10**10)
    tetra()


def test(f,a,b,c,d,r,h):
    pi = F(PI,D)
    x = (coslow(b/2),coslow(d/2),coslow((pi-a-c)/2))
    def row(j):
        if j<6:
            u = j%3
            val = ((R if j<3 else B)*r*x[u]-V)/2
            return [(0 if k==(2,0,1)[u] else val) for k in range(3)]
        g,jj = divmod(j-6,9)
        s = F(jj-4,20)
        t = pi/(4 if g==0 else 3)
        l = [coslow(y) for y in (max(abs(a+s-t),abs(b+s-t)),abs(s),
                                  max(abs(c-s-t),abs(d-s-t)))]
        assert min(l)>0
        if g==0:
            return [(B*r*z*(2 if k==1 else root(F(2)))-V*(2 if k==1 else 1))/4
                    for k,z in enumerate(l)]
        if g==1:
            return [(T*r*z-V)/3 for z in l]
        assert g==2 and h>0
        return [(A*(h+root(F(8))*r*z)/3-V)/4 for z in l]
    data = list(map(int,next(f).split()))
    assert len(data)%2==0
    mass = [0,0]
    scores = [[0]*3 for _ in mass]
    for j,w in zip(data[::2],data[1::2]):
        assert j>=0 and w>0
        u = int(j>=3)
        mass[u] += w
        for k,y in enumerate(row(j)):
            scores[u][k] += w*y
    assert min(mass)>0
    assert all((1-Q)*p/mass[0]+Q*t/mass[1]>=0 for p,t in zip(*scores))


def visit(f,i,j,w):
    if i>j+3*w or i+2*j>6:
        return 0
    data = list(map(int,next(f).split()))
    if data==[0]:
        return sum(visit(f,i+k*w,j+l*3*w/2,w/2) for k in (0,1) for l in (0,1))
    m,n = data
    h = F(m,1000)
    assert 0<h< F(1,3) and n in (1,2)
    a,b,c,d = [t*PI/(6*D) for t in (i,i+2*w,j,j+3*w)]
    eps = F(1,10**10)
    cc = coslow((a+c)/2)+eps
    u = root(1-h*h)+eps
    z = V/A
    assert (z-h)*u/(2*h)-h*(z+h)/(2*u*cc**2) < root(1-z*z)
    s = coslow((F(PI,D)-b)/2)+eps
    r = root(1-s/(2+2*s))
    test(f,a,b,c,d,max(r,root(1-h*h)),0)
    if n==1:
        assert r*r>=1-h*h
    else:
        test(f,a,b,c,d,root(F(8,9)),h)
    return 1


def verify():
    constants()
    with open('faces.txt', encoding='ascii') as f:
        count = visit(f,F(0),F(0),F(1))
        assert not f.read().strip()
    print('Cubic inclusion',R,'to',V,'verified on',count,'angle boxes',flush=True)
