"""Directed integer checks for the density and priority estimates."""
from math import isqrt
from fractions import Fraction as F

K = 10000
P = 10**10
J = 1000


def density(j):
    # alpha from j/J to (j+1)/J, everything in units of 1/K
    w = K - K*j//J
    q = K - 8*K*j//(100*J) + 1
    lam = K + 6*K*j//(100*J)
    c = (q*K + lam-1)//lam
    loss = (c*6*(j+1)+100*J-1)//(100*J)
    R = q+loss
    y = 0
    prev = 0
    actual = 0
    for n in range(w+1, K):
        cap = y+n+1
        # Each of the next three tests certifies a permissible slope.
        # The actual slope is the smaller of two consecutive speeds.
        speed = max(0, n - ((R+c-n)**2+4*c-1)//(4*c))
        # Nonedge with two low-cost rows.
        x = 2*n-R-((2*cap+n-w-1)//(n-w))
        if x > 0:
            gap = max(0, isqrt(c*K)+1-isqrt(x*K))
            speed = max(speed, n - (gap*gap+K-1)//K)
        # Weighted bad cells.
        m = (cap+n-1)//n
        a = n-m-((w*q+(n-w)*loss+n-1)//n)
        if a>0:
            r = K+n*K//(4*q)
            if (a+m)**2*r <= a*c*K:
                d = max(0, (m*c+a+m-1)//(a+m)-m*r//K)
            else:
                gap = max(0, isqrt(c*K)+1-isqrt(a*r))
                d = (gap*gap+K-1)//K
            speed = max(speed, n-2*d)
        assert 0<=speed<=n
        y += speed
        actual += min(prev,speed)
        prev = speed
    return F(actual, K*K) * J/(j+1)


# exp(-x) on a fresh mesh by directed products
MESH = 10**5

def table():
    unit = 10**22
    a = unit - unit//MESH + unit//(2*MESH**2) - (unit//(6*MESH**3)+1)
    assert 5*MESH*(2+F(unit,24*MESH**4))*P < unit
    values = []
    x = unit
    for _ in range(5*MESH+1):
        values.append(x*P//unit)
        x = x*a//unit
    return values


def up(x,y):
    return -(-x//y)


def priority(j,tab):
    # interval j/200 to (j+1)/200
    a = j*P//200
    A = (j+1)*P//200
    e = 1134*A//10000
    q = P-8*A//100
    g = P**2//(P-8*a//100)
    G = up(P**2,q)
    h = P**2//(P-1134*a//10000)
    H = up(P**2,P-e)
    def lo(x):
        return tab[up(x*MESH,P)]
    def hi(x):
        return tab[x*MESH//P]+2
    p0 = lo(G)
    P0 = hi(g)
    u = P-P0
    t = P-p0-g*p0//P
    def kernel(x,b):
        v = P-hi(x)
        num = v - up((P-lo(up((P+b)*x,P)))*P,P+b)
        return num*P**2//(b*v)
    # I_0, I_1, I_2 from 0 to 1
    I0 = (P-hi(2*P))//2
    I1 = (P-3*hi(2*P))//4
    I2 = (P-5*hi(2*P))//4
    c = p0*lo(H)*(I0+2*I1+I2)//(2*P**2)
    R = Y = U = V = P
    for i in range(J):
        s = i*P//J
        S = (i+1)*P//J
        b = (P+S)//2
        f = kernel(g,2*b)
        l = kernel(h,2*b)
        m = p0*lo(up(H*b,P))*(P-hi((P+b)*g//P))//(P*(P+b))
        m += min(c*(5*P-2*b)//(3*P),m*P//(2*b))*(P-S)**2//(4*P**2)
        d = s*l//P-e
        extra = (t if d<0 else u*f//P)*d//P
        assert m+extra>0 and t>0
        gain = l+(m+extra)*P//P0
        lam = P+6*A//100-24*s//100
        R = min(R,f*P//lam)
        Y = min(Y,gain*P//lam)
        U = min(U,f)
        V = min(V,gain)
    # using the lower beta here would be optimistic for the negative term
    need = up((8*P//100-1134*P//10000)*P,(P-8*a//100)*(P-p0)//P+1)+1134*P//10000
    return R,Y,U,V,need

def local(j,tab):
    def lo(x):
        return tab[up(x*MESH,P)]
    def hi(x):
        return tab[x*MESH//P]+2
    def kernel(x,b):
        v = P-hi(x)
        num = v - up((P-lo(up((P+b)*x,P)))*P,P+b)
        return num*P**2//(b*v)
    a = j*P//J
    A = (j+1)*P//J
    z = 42*P//100-125*a//1000
    g = P**2//(P-a*z//P)
    G = up(P**2,P-A*(42*P//100-125*A//1000)//P)
    beta = up((P-a*z//P)*(P-lo(G)),P)
    f = kernel(g,P+A)
    need = z+up(beta*max(0,z-f),P-beta)+P//500
    assert need<62*P//100 and A*need<36*P**2//100
    h = P**2//(P-a*need//P)
    H = up(P**2,P-up(A*need,P))
    p = lo(G)
    t = P-p-g*p//P
    ans = P
    for i in range(j,J):
        S = (i+1)*P//J
        b = (P+S)//2
        m = p*lo(up(H*b,P))*(P-hi((P+b)*g//P))//(P*(P+b))
        gain = kernel(h,2*b)+m*P//(hi(g)+up(t*S,P))
        ans = min(ans,gain*max(i,j+1)//(j+1)-need)
    return ans

def side_checks(tab):
    # Fixed scalar inequalities for the reduction, iteration and small gaps.
    q = F(999999,1000000)
    z = F(2,25)
    lam = F(1,10**5)
    assert q>F(99,100)
    assert F(25,1000)*F(5,100)**2*F(84,100)/2>F(1,10**5)
    assert 2*(F(11,1000)+F(3,10**12))/q < F(24,1000)
    assert 2*(F(12001,10**6)+F(5,97)) < F(14,100)*F(976,1000)
    assert (1-F(1,10**8))*F(8,1000)*F(5,100)*(1-F(5,100)/q)>F(3,10000)
    assert (1-lam)*(1-6*z)-2*z>F(35,100)
    assert F(3,100)*F(1,4)*F(35,100)>F(301,10000)*z+z*lam+F(1,10**6)
    def u_lower(i):
        return 1-F(tab[i]+2,P)
    u = u_lower(97000)
    assert u>F(6,10)
    assert (1-1/(3*u))/2>F(1,5)
    assert F(97,100)*F(999,1000)*u*u_lower(194000)/2>F(251,1000)
    assert F(9,8)**10>3 and 3**50>10**22
    assert F(1,5)/F(64,100)**2<F(1,2)
    assert F(7,10)*(1-F(tab[MESH]+2,P))>F(1,4)
    assert F(64,100)*(1-F(tab[MESH]+2,P))>F(1,4)
    assert F(tab[MESH],P)>F(1,4)
    assert F(tab[156250],P)>F(1,5)
    assert F(92,100)/F(106,100)>F(86,100)
    assert F(92+86-35,100)**2>4*F(101,100)*F(35,100)
    assert F(24,100)*F(1,4)==F(6,100)
    assert F(42,100)-F(125,1000)>F(315-82,1000)
    # Normalized errors, activation bounds and moment exponents.
    assert 4**1002 < 10**605
    assert 10*1001-1000000//50 == -9990
    assert 5002 < 10**10
    assert 10**700*10**100 < 10**9990
    assert 1-F(4,5)*(1+F(18,100))-F(1,10**20) > F(1,20)
    assert 40*F(1,4)-1>2
    assert F(1,4)*(1-F(1,2))==F(1,8)
    assert F(1,5)-F(14,1000)>F(1,6)
    assert F(1,4)*F(4,10000)*F(1,10**12)>F(1000,10**20)
    assert F(1,12)*2048>F(1,50)*2048+100
    assert 100000-30*1024>60000
    assert 2**11==2048 and 2048*(F(1,12)-F(1,50))>100


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the certificate")
    assert J==1000 and K==10000
    assert F(2,25)>F(1,13)
    assert F(85,100)-F(116,100)**2/4>F(1,2)
    tab = table()
    side_checks(tab)
    stats = []
    for j in range(200):
        R,Y,U,V,need = priority(j,tab)
        L = min(density(i) for i in range(5*j,5*j+5)) if j>=30 else F(1,2)
        s = int((L-F(16,100))*P)-1
        stats.append((s*R//P-need,s*Y//P-1134*P//10000,
                      U//4-need,V//4-1134*P//10000))
    for k in range(4):
        margin,j = min((v[k],j) for j,v in enumerate(stats))
        print("Reed test",k+1,"margin in units 1/P and band",margin,j)
        assert margin>P//2000
    lm,j = min((local(i,tab),i) for i in range(J))
    print("Local test margin in units 1/P and band",lm,j)
    assert lm>P//2000
    print("PASS")

if __name__ == '__main__':
    main()
