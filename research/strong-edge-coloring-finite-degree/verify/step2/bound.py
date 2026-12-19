"""Rational interval certificate for Sections 5 and 6. Mesh sizes are lower bounds on precision."""
from fractions import Fraction as F
from math import isqrt, factorial
assert __debug__

def lower(x,u=10**6):
    return F(x*u//1,u)
def upper(x,u=10**6):
    return -lower(-x,u)
def sqrtup(x):
    return F(1+isqrt(x*10**12//1),10**6)
def expdown(x):
    return lower(sum((-x)**i/factorial(i) for i in range(10)))
def rate(lo,hi,beta,bip):
    a=1 if bip else 2
    n=beta-F(1,lo**2)
    dmax=2-(F(2,hi) if hi else 0)
    h=dmax-beta+F(1,lo**2)
    assert h>0 and n>h and 5*lo**2<=3*(beta*lo**2-2)
    r=upper(dmax/(n-F(1,lo**2)),10000)
    assert r<=F(106,100)
    # upper bound on the weighted mean of p/d
    A=2*a
    x=upper(F(1,lo)+A/(2*n*lo)+sqrtup(A*h/n+(A/(2*n*lo))**2))
    assert x<=1
    # E(N) / d^4
    # B/(n_real*d) <= x-1/lo
    b=x-F(1,lo)
    assert b*dmax<=A and 3-2*x>=2*b*dmax/A
    E=upper(n*(3*x-x*x)/2+h-(b*n)**2/(2*A)
          - ((n-h)**2/(4*hi) if hi else 0))
    rho=lower(1-2*E/(n*(n-F(1,lo**2))))
    assert 0<rho<=1
    H=F(70,100)
    J=F(54,100)
    f,g,j=[lower(rho*(F(c0,1000)+F(c1,1000)*(1-rho)*F(99,100))) for c0,c1 in [(380,150),(480,145),(550,135)]]
    # Integrate using right endpoints in the numerator and left in the correction.
    best=0
    tot=0
    for i in range(1,61):
        z=F(i,100)
        t=1/(1+z*F(7,10)*r/(3*(1-z*H)))
        den=upper(r+r*r*(f+F(1,10**6))*z/(1-z*J*r))
        assert 0<den<2 and expdown(den)>0
        w=lower(t*(1-F(3,lo*lo)))
        prob=lower(expdown(den)*(f*w*w/2+g*w**3/6+j*sum(w**p/factorial(p) for p in range(4,8))))
        assert 0<prob<1
        tot+=lower(prob/(1-(z-F(1,100))*prob))
        loss=upper(sum(z**j/j for j in range(1,17))+z**17/(17*(1-z)))
        gain=lower(n*tot/100-h*loss)
        best=max(best,gain)
    return best
def thresholds():
    for t,c,l in [(2,380,150),(3,480,145),(4,550,135)]:
        for j,value in enumerate((c,l)):
            def moment(i):
                return F(factorial(t)*factorial(i+1)*(2**(i+1)-1),factorial(i+t)*(i+1))
            assert sum((-F(106,100))**i*moment(i+j)/factorial(i) for i in range(18))/2**j>F(value,1000)
    assert F(38,100)+F(15,100)*F(106,100)<=F(54,100)
    for i in range(61):
        z=F(i,100)
        assert F(84,100)/(6*(1-z*F(84,100))) <= F(7,10)/(3*(1-z*F(7,10)))
    for bip,start,beta in [(False,34,F(191,100)),(True,39,F(19,10))]:
        for d in range(4 if bip else 5,start):
            K=2*d*d-3*d+int(d<17) if not bip else 2*d*d-4*d+4
            assert K<=beta*d*d
        lo=start
        count=0
        while True:
            if lo>=1200: hi=None
            elif lo<95: hi=lo
            elif lo<140: hi=lo+2
            elif lo<225: hi=lo+8
            elif lo<400: hi=lo+24
            else: hi=lo+lo//5
            v=rate(lo,hi,beta,bip)
            score=v*lo**2
            # e^score > 3 e lo^8, using a lower bound for e and the remainder
            p=score//1
            base=F(2718,1000)**min(p,120)*(1+score-p)
            assert score>4 and base>9*lo**8,(bip,lo,hi,score)
            count+=1
            if hi is None:break
            lo=hi+1
        print("LLL",beta,"from",start,"bands",count,"tail",lo)
if __name__=='__main__':
    thresholds()
