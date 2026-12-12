#!/usr/bin/env python3
"""Exact zero-float arithmetic verifier for the accompanying manuscript
"Optimal Logarithmic Exponents for the Bounded-Torsion Polynomial
Freiman-Ruzsa Conjecture, the U^3(F_p^n) Inverse Theorem, and a
Six-Variable Ternary Bound" (T. Correia, 12 December 2026).

No floating-point logarithms, numerical solvers, downloads, or data files.
Linear inequalities are represented by their nonnegative sides. Shannon
inequalities, independence, and optimality are mathematical premises, not
numerical guesses. Equalities are checked as identities in free entropy
coordinates or as equalities of row spaces; normalizations at finite
maxima are established in the manuscript.
"""
from fractions import Fraction as F


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


class Lin(dict):
    def __init__(self, items=()):
        super().__init__({a: F(x) for a, x in dict(items).items() if x})

    def __add__(a, b):
        if b == 0:
            return a
        z = Lin(a)
        for k, x in b.items():
            z[k] = z.get(k, F(0)) + x
            if not z[k]:
                del z[k]
        return z

    __radd__ = __add__

    def __mul__(a, x):
        check(isinstance(x, (int, F)))
        return Lin({k: v*x for k, v in a.items()})

    __rmul__ = __mul__

    def __neg__(a):
        return a*(-1)

    def __sub__(a, b):
        return a + (-b)

    def __truediv__(a, x):
        return a*F(1, x)


def letters(s):
    return [Lin({x: 1}) for x in s.split()]


def ident(x, y):
    check(x == y, 'identity failed', x, y)


def dual(goal, *rows):
    total = Lin()
    for w, row in rows:
        check(isinstance(w, (F, int)) and w >= 0, 'bad multiplier', w)
        total += F(w)*row
    ident(total, goal)


def rref(rows):
    out = {}
    for v in rows:
        for i in sorted(out):
            v = tuple((x-v[i]*y) % 3 for x, y in zip(v, out[i]))
        if not any(v):
            continue
        i = next(i for i, x in enumerate(v) if x)
        v = tuple(x*v[i] % 3 for x in v)
        for j, w in out.items():
            out[j] = tuple((x-w[i]*y) % 3 for x, y in zip(w, v))
        out[i] = v
    return tuple(out[i] for i in sorted(out))


def add(*vs):
    return tuple(sum(x) % 3 for x in zip(*vs))


def scale(a, v):
    return tuple((a*x) % 3 for x in v)


def span_eq(x, y):
    ident(rref(x), rref(y))


def in_span(x, y):
    span_eq(tuple(y)+(x,), y)


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def poly(*coeff):
    return Lin({j: F(a) for j, a in enumerate(coeff)})


def times(x, y):
    z = Lin()
    for j, a in x.items():
        for k, b in y.items():
            z += Lin({j+k: a*b})
    return z


def check_shannon_maps():
    # H(A-E)+H(B-E) >= H(A-B)+H(E), for E independent of (A,B).
    A, B, E = basis(3)
    AE, BE, AB = add(A, scale(-1, E)), add(B, scale(-1, E)), add(A, scale(-1, B))
    in_span(AB, [AE, BE])
    span_eq([AE, BE, A, B], [A, B, E])
    x, y, z, t, j, h = letters('HAE HBE HAB Hdiff Hjoint HE')
    # First I(A-E:B-E), then I((A-E,B-E):(A,B) | A-B).
    dual(x+y-t-h, (1, x+y-j), (1, j+z-t-(z+h)))
    # Diminishing returns as I(Y:Z | X+Y+Z) after independence.
    X, Y, Z = basis(3)
    S = add(X, Y, Z)
    span_eq([S, Y], [add(X, Z), Y])
    span_eq([S, Z], [add(X, Y), Z])
    span_eq([S, Y, Z], [X, Y, Z])
    x, y, z, xy, xz, s = letters('X Y Z XY XZ S')
    dual(xy+xz-s-x, (1, (xz+y)+(xy+z)-s-(x+y+z)))
    # Data processing I(M:N|W) >= I(Z:Z'|W).
    # Z and Z' are determined by M and N respectively, W by either.
    m, n, z, w, mn, zn, zz = letters('M N Z Zprime MN ZN ZZprime')
    dual(m+n-mn-z-w+zz, (1, m+zn-z-mn), (1, n+zz-w-zn))
    print('OK  Shannon maps, two entropy comparisons and data processing')


def secondary():
    # Counts of an asymmetric law. Compare entropies by exponentiating
    # their difference after clearing the common denominator.
    counts = [1, 2, 0]
    products = []
    for sign, target in [(1, [1, 4, 4]), (-1, [5, 2, 2])]:
        conv = [0]*3
        for i, x in enumerate(counts):
            for j, y in enumerate(counts):
                conv[(i+sign*j) % 3] += x*y
        ident(conv, target)
        prod = 1
        for n in conv:
            prod *= n**n
        products.append(prod)
    ident(F(products[1], products[0]), F(3125, 4096))
    check(products[1] < products[0])
    # KL subgroup value, followed by both covering cases in logarithms.
    m, a, h, k, b = letters('logM logA logH logK blogK')
    ident(2*(a-m)+h-a, a+h-2*m)
    dual(b-a+m, (1, b-a-h+2*m), (1, h-m))
    dual(b-h+m, (1, b-a-h+2*m), (1, a-m))
    ident(k+a-m+h-a, k+h-m)
    # Inverse theorem: graph extraction, popular coset, exponents.
    ident(F(1)-F(16, 32), F(1, 2))
    ident(4*32**2, 4096)
    ident(4096*4, 2**14)
    eta, ell, cover = letters('eta L C')
    alpha = 9*eta
    rho = 4*alpha+eta
    K = 14*eta+10*rho
    ident(K, 384*eta)
    # Here cover represents C times the base exponent unit.
    beta = alpha+rho+2*eta+2*ell+768*cover
    ident(3*alpha+F(5, 2)*beta, 147*eta+5*ell+1920*cover)
    # Free bilinear symbols Mx.y. Check the two products of shift matrices.
    xk, hx, hk, xl, kl, lk = letters('xk hx hk xl kl lk')
    ident(-xk-(hx+hk), -hx-(xk+hk))
    ident((-xk-xl-kl)-(-xl-xk-lk), lk-kl)
    # Parallelogram phases: h_1+h_4=h_2+h_3, x'=x+h_1-h_2.
    x, p, q, r = basis(4)
    xp, y, yp = add(x, p, scale(-1, q)), add(x, p), add(x, r)
    ident(add(y, scale(-1, xp)), q)
    ident(add(yp, scale(-1, xp)), add(r, q, scale(-1, p)))
    span_eq([x, xp, y, yp], [x, p, q, r])
    print('OK  KL conversion, reference penalties, phase signs and inverse exponents')



def compose(b):
    # All rows are nonnegative sides. k stands for the original distance.
    w, s = 1-1/b, b/(b+1)
    k, q, p, e, ee, h0, h1, h2, top = letters('k q p e ee h0 h1 h2 top')
    a, d, z = letters('joint_D marginal_D entropy_D2')
    # a = entropy of the increments together, d = one increment.
    # Conditional independence and the equal endpoint entropy have
    # already been substituted in the information upper bound.
    ident(2*e-ee, (2*d-a)+(a-2*(d-e)-ee))
    first = h1-h0-k+q/b+2*e
    dual(first, (1, 2*e-ee), (1, h1+ee-z), (1, z-h0-k+q/b))
    follow = h2-h1-k+(p+top-h1)/b+4*e
    dual(top-h0-(1+s)*k+(q+s*p)/b+(2+4*s)*e,
         (1, first), (s, follow), (s, top-h2))
    seq = [h0, h1, h2, top]
    dual(top-h0-(1+w+w*w)*(k-q/b)+(2*w*w+4*w+8)*e,
         *((w**(2-i), seq[i+1]-seq[i]-k+(q+seq[i]-h0)/b+(2**(i+1))*e)
           for i in range(3)))
    # General projection proof with r = pivot count, n = total count.
    h, k, z, i, d, out = letters('h k z i d out')
    for n, r in [(2, 1), (6, 2), (25, 2)]:
        row = r*h+z
        sum_cond = n*(h+k)-row-d-i
        mean_cond = n*h-row
        ident(sum_cond-mean_cond, n*k-d-i)
        dual(r*k+z/b-d-i, (1, n*k-d-i-out), (1, out-(n-r)*k+z/b))


def general():
    # Universal polynomial arithmetic over Q[x] with x=L-1.
    one, L = poly(1), poly(1, 1)
    b = 188*L-73*one
    den = b-2*L-2*one
    ident(2*L+one+L+4*(L-one), 7*L-3*one)
    for pol in (b-one, den, den-(7*L-3*one), 106*b+27*one):
        check(pol.get(0, 0) > 0 and all(x >= 0 for x in pol.values()))
    cert = times(4*b-18*one, den)-times(106*b+27*one, 7*L-3*one)
    ident(cert, poly(194, 453, 376))
    check(all(x > 0 for x in cert.values()))
    # b times the difference of the two bounds on r0, then times three.
    # Check separate coefficients of k,t after one more factor of b.
    ident(3*times(2*b, b)+times(-b, b)-3*times(3*b-6*one, b),
          times(18*one-4*b, b))
    ident(3*(4*b)+b+3*(3*b+9*one+28*b), 106*b+27*one)
    # The scalar budget d1+e <= k+t/b and d1 >= k-t/b
    # imply the upper bounds for e and the cost in (7).
    k,t,dk,e,q,j,h,rr=letters('k t_over_b d1 e q j h r0')
    t0,over=letters('t j_over_b')
    dual(2*t-e,(1,k+t-dk-e),(1,dk-k+t))
    dual(t0+k+3*t-q,(1,t0+dk+e-q),(1,k+t-dk),(1,2*t-e))
    dual(2*k+4*t-(k-t)/3-rr,(1,2*k+2*t-j-over+e-rr),
         (1,2*t-e),(F(1,3),3*j+over-k+t),(F(2,3),over))
    # Positivity of the inequalities in w, clearing denominators.
    v = b-one
    ident(times(b,b)+times(v,b)+times(v,v)-3*times(b,v), one)
    ident(14*times(b,b)-2*times(v,v)-4*times(v,b)-8*times(b,b), 8*b-2*one)
    ident(3*(b+one)-(3*b+one), 2*one)
    # Noise and digit comparisons.
    a, d, triple, two = letters('plus diff triple dilation')
    dual(4*a-two, (1, 2*a-d), (1, 2*a-triple), (1, triple+d-two))
    for p in (2, 3, 4, 5, 6, 7, 9, 15, 25, 33, 127, 257):
        l = (p-1).bit_length()
        n = 1 << (2*l)
        check(n >= p*p)
        coords = [(i,j) for i in range(p) for j in range(p)]
        orig = set(coords)
        for mapping in (lambda i,j:(j,i), lambda i,j:(i,(j+i) % p)):
            ident({mapping(i,j) for i,j in coords}, orig)
        check((1,0) in orig and (0,1) in orig)
        for i in range(p):
            ident(i, sum((1 << j)*((i >> j) & 1) for j in range(l)))
            for j in range(p):
                ident((j+i) % p, (j+i+p) % p)
        b0 = F(188*l-73)
        for i in range(2*l+3):
            check((1+1/b0)**i <= b0/(b0-i))
        check((1-F(1,p))**(p-1) >= F(1,3))
    for p in range(2,513):
        a=1
        while (a+1)**2<=p:
            a+=1
        for q in range(1,p+1):
            if p%q==0:
                M=(a-1)//(p//q)+1
                check(M*M<=q,'cyclic lower bound',p,q)
        check((2*a-1)<2*a and 4*(a-1)<=p)
    print('OK  all moduli in Q[L-1], pivots, shear, digits, obstruction')


def six_maps():
    x, y = basis(6)[:3], basis(6)[3:]
    def abc(row):
        return add(*row), add(row[1], scale(-1,row[2])), row[0]
    A,B,C = abc(x)
    a,c,d = abc(y)
    W,Z,T = add(A,a), add(B,c), add(C,d)
    q = [add(v,z) for v,z in zip(x,y)]
    span_eq([W,Z,T], q)
    for row in [x, y, q]:
        r,v,t = abc(row)
        span_eq(row, [r,v,t])
        span_eq([r,v], [add(w,scale(-1,t)) for w in row[1:]])
        ident(abc([row[2],row[0],row[1]]),
              (r,add(v,r),add(t,v,scale(-1,r))))
    span_eq([A,a,add(Z,A)], [A,a,Z])
    span_eq([A,a,add(Z,A),add(T,B,scale(-1,A))], [A,a,Z,add(T,B)])
    span_eq([W,Z,A],[A,a,Z])
    span_eq([A,a,Z,B],[A,a,B,c])
    span_eq([x[2],A,B],[x[2],add(x[0],x[1]),x[1]])
    sx = x+[scale(-1,w) for w in y]
    def diffs(I):
        return [add(sx[j],scale(-1,sx[I[0]])) for j in I[1:]]
    span_eq(diffs([0,1,2,3,4,5]), [A,B,a,c,T])
    span_eq(diffs([1,2,4,5]), [q[1],q[2],add(x[1],y[2])])
    for I,J in [([0,1,3],[2,4,5]), ([0,1],[3,4]), ([0,1,2],[3,4,5])]:
        span_eq(diffs(I+J), diffs(I)+diffs(J)+[add(sx[I[0]],scale(-1,sx[J[0]]))])
        span_eq(diffs(I)+[sx[I[0]]], [sx[i] for i in I])
    print('OK  ternary row spaces, cyclic relabelling and mixed partitions')


def ternary():
    b=F(747,50)
    compose(b)
    w,s=1-1/b,b/(b+1)
    h,k,t,u,a,d,d1,d2,d3,e,f,l = letters('h k t u a d d1 d2 d3 e f l')
    m=a+d
    # Free conditional entropy substitutions in (12)-(15).
    W=h+t+d1
    Z=h+u-t+d2+e
    T=h-u+d3+f+l
    E=e+f
    ident(W+Z+T-3*(h+k), d1+d2+d3+E+l-3*k)
    hA=2*(h+t)-W
    hB=2*(h+u-t)-(Z-e)
    r1=Z-(hA-e)
    r2=T-l-(hB-f)
    ident(r1,u-2*t+d1+d2+2*e)
    ident(r2,t-2*u+d2+d3+2*f)
    ident((2*d+t-u+2*a+u-t)/2,m)
    # No reoptimization of signs in the reverse conditioning costs.
    q1=k+(hA-e-l-(h-k))+l
    p1=m+(Z-e-(h+u-t))+e
    q2=m+(h+u-t-hB)+f
    p2=k+(h+k-(T-l))
    ident([q1,p1,q2,p2],[t+2*k-d1-e,m+d2+e,m+d2+f,2*k+u-d3-f])
    Q=q1+q2
    P=p1+p2
    eq=d1+d2+d3+E+l-3*k
    ident(Q,t+m+5*k-2*d1-d3-2*e-l+eq)
    ident(P,m+u+5*k-d1-2*d3-2*f-l+eq)
    ident(r1+r2,3*k+d2-t-u+E-l+eq)
    raw=b*(r1+r2-2*(1+s)*k+(2+4*s)*E)+Q+s*P
    row15=raw-b*eq
    ident(row15,b*((1-2*s)*k+d2-t-u+(3+4*s)*E-l)+Q+s*P)
    lam=(3+4*s)*b-2*s
    D1,D2,D3=lam+2+s,lam-b,lam+1+2*s
    C0,Ct,Cu,Cm=2+4*s,5+3*s-b+2*(1-s)/b,3+5*s+1/b-b,3+5*s-2*s/b
    z1,z2,z3=d1-k+t/b,d2-k+m/b,d3-k+u/b
    row22=C0*k+Ct*t+Cu*u+Cm*m-D1*z1-D2*z2-D3*z3
    dual(row22,(1,row15),(2*(1-s),e),(b+1+s+lam,l),(1, -(lam+1+s)*eq))
    # Insert (13) and (21) with the actual nonnegative multipliers.
    K,J,M,N=letters('Kplus Kminus Mplus Mminus')
    mixed=C0*k+Ct*M+Cu*N+Cm*m
    dual(mixed,(1,row22),(D1+Ct/w,z1),(D2,z2),(D3+Cu/w,z3),
         (-Ct/w,z1-w*(M-t)),(-Cu/w,z3-w*(N-u)))
    R=Cm+(1+w)*Ct/2
    S=Cm+(1+w)*Cu/2
    ident((R,S),(F(7552967497,11118329325),F(6833674997,11118329325)))
    check(R>S>0)
    reduced=(C0+(Ct+Cu)/2)*k+R*a+S*d
    dual(reduced,(1,mixed),(-Ct/2,2*M-K-a),(-Cu/2,2*N-J-d),
         (-Ct/2,K-k-w*a),(-Cu/2,J-k-w*d))
    dual(2*k-w*m,(1,4*k-K-J),(1,K-k-w*a),(1,J-k-w*d))
    end=C0+(Ct+Cu)/2+2*R/w+S-R
    dual(end*k,(1,reduced),(R/w,2*k-w*m),(R-S,d-k))
    ident(end,-F(198297434521,15498951079050))
    check(end < 0 and b+1 == F(797,50) and b+1 < 16)
    print('OK  ternary dual, final signed residual',end,'covering',b+1)


# Exact entropy comparisons. An entropy is a linear form in natural logs
# of positive integers. A common change of log base does not affect a sign.
# Fast path: enclose logs by integer arithmetic, with explicit outward errors.
# On overlap: cancel common factors exactly, then increase precision.
bounds_cache={}
counts={'entropy comparisons':0,'exact equalities':0,'steps':0}


def unit_log(num,den,bits):
    # 1 <= num/den <= 2. z=(num-den)/(num+den) <= 1/3.
    # ln(num/den)=2 sum z^(2i+1)/(2i+1). All terms are positive.
    base=1 << bits
    a,b=num-den,num+den
    check(0 <= 3*a <= b)
    lo,hi=a*base//b,(a*base+b-1)//b
    x,y=lo,hi
    lower=upper=0
    n=bits//3+2
    for j in range(n):
        k=2*j+1
        lower+=2*x//k
        upper+=(2*y+k-1)//k
        x=(x*lo*lo)//(base*base)
        y=(y*hi*hi+base*base-1)//(base*base)
    # tail <= (9/4) * 3^(-2n-1) < 1/base
    check(9*base < 4*3**(2*n+1))
    return lower,upper+1


def log_box(n,bits):
    key=(n,bits)
    if key not in bounds_cache:
        check(isinstance(n,int) and n>=1)
        if n==2:
            ans=unit_log(2,1,bits)
        else:
            j=n.bit_length()-1
            L,U=log_box(2,bits)
            x,y=unit_log(n,1<<j,bits)
            ans=j*L+x,j*U+y
        bounds_cache[key]=ans
    return bounds_cache[key]


def cancel(form):
    form=Lin(form)
    while True:
        keys=list(form)
        changed=False
        for i,x in enumerate(keys):
            for y in keys[:i]:
                a,g=x,y
                while a:
                    g,a=a,g % a
                if g>1:
                    u,v=form.pop(x),form.pop(y)
                    for n,t in ((x//g,u),(y//g,v),(g,u+v)):
                        if n>1 and t:
                            form+=Lin({n:t})
                    changed=True
                    break
            if changed:
                break
        if not changed:
            return form


def entropy_sign(form):
    bits=96
    while form:
        lo=hi=F(0)
        for n,t in form.items():
            a,b=log_box(n,bits)
            lo+=t*(a if t>0 else b)
            hi+=t*(b if t>0 else a)
        if lo>0:
            return 1
        if hi<0:
            return -1
        if bits==96:
            form=cancel(form)
        bits*=2
    return 0


def ge(form,tag):
    check(entropy_sign(form)>=0,tag)
    counts['entropy comparisons']+=1


def eqH(form,tag):
    check(entropy_sign(form)==0,tag)
    counts['exact equalities']+=1


def lograt(q):
    q=F(q)
    check(q>0)
    return Lin({q.numerator:1} if q.numerator>1 else {})-Lin(
        {q.denominator:1} if q.denominator>1 else {})


def inc(d,k,v):
    if v:
        d[k]=d.get(k,0)+v


def push(law,fn):
    d={}
    for x,n in law.items():
        inc(d,fn(x),n)
    return d


def joint(p,q,fn):
    d={}
    for x,n in p.items():
        for y,m in q.items():
            inc(d,fn(x,y),n*m)
    return d


def H(law,fn=None):
    if fn is not None:
        law=push(law,fn)
    total=sum(law.values())
    forms={}
    for n in law.values():
        inc(forms,n,n)
    return lograt(total)-sum((F(v,total)*lograt(u) for u,v in forms.items()),Lin())


def HC(law,obs,lab):
    return H(law,lambda z:(obs(z),lab(z)))-H(law,lab)


def conv(p,q,op):
    return joint(p,q,op)


def group(p,dim=1):
    if dim==1:
        return lambda x,y:(x+y)%p,lambda x:(-x)%p
    def addv(x,y):
        return sum(((x//(p**i)+y//(p**i))%p)*p**i for i in range(dim))
    def neg(x):
        return sum(((-((x//(p**i))%p))%p)*p**i for i in range(dim))
    return addv,neg


def endpoint_test(law,plus,neg,steps):
    # Keys (external data, first endpoint, second endpoint).
    lab=lambda z:z[0]
    start=lambda z:z[1]
    end=lambda z:z[2]
    jump=lambda z:plus(z[2],neg(z[1]))
    pair=lambda z:(z[0],z[1])
    top=HC(law,start,lab)
    eqH(HC(law,end,lab)-top,'averaged endpoints')
    for _ in range(steps):
        h=HC(law,end,pair)
        e=HC(law,jump,lab)-h
        ge(e,'increment information')
        ge(top-h,'conditional gap')
        by={}
        for (c,x,y),v in law.items():
            inc(by.setdefault((c,x),{}),y,v)
        nxt={}
        cond_sum=Lin()
        whole=sum(law.values())
        for (c,x),row in by.items():
            mass=sum(row.values())
            dp=joint(row,row,lambda u,v:plus(v,neg(u)))
            cond_sum+=F(mass,whole)*H(dp)
            for u,r in row.items():
                for v,s in row.items():
                    inc(nxt,(c,u,v),F(r*s,mass))
        ident(sum(nxt.values()),whole)
        eqH(HC(nxt,start,lab)-top,'endpoint stationarity in entropy')
        h1=HC(nxt,end,pair)
        e1=HC(nxt,jump,lab)-h1
        ge(2*e-e1,'information at most doubles')
        ge(h1+e1-cond_sum,'forgetting the common start')
        ge(cond_sum-h,'conditional independent difference')
        ge(h1-h,'cost of removing old start')
        ge(top-h1,'next entropy cap')
        law=nxt
        counts['steps']+=1


def ternary_law_test(X,Y,dim=1):
    plus,neg=group(3,dim)
    minus=lambda x,y:plus(x,neg(y))
    def row(L):
        return joint(joint(L,L,lambda x,y:(x,y)),L,
                     lambda z,t:(plus(plus(*z),t),minus(z[1],t),z[0]))
    def ordinary(L):
        # Inverse of the row coordinates.
        A,B,C=L
        return C,minus(minus(C,A),B),plus(minus(C,A),B)
    rx,ry=row(X),row(Y)
    R=joint(rx,ry,lambda x,y:x+y)
    W=lambda z:plus(z[0],z[3])
    Z=lambda z:plus(z[1],z[4])
    T=lambda z:plus(z[2],z[5])
    AA=lambda z:(z[0],z[3])
    BB=lambda z:(z[0],z[3],z[1],z[4])
    AZ=lambda z:(z[0],z[3],Z(z))
    WZ=lambda z:(W(z),Z(z))
    A=lambda z:z[0]
    B=lambda z:z[1]
    first=lambda z:z[:2]
    h=(H(X)+H(Y))/2
    k=H(conv(X,Y,plus))-h
    a=(H(conv(X,X,plus))+H(conv(Y,Y,plus)))/2-h
    d=(H(conv(X,X,minus))+H(conv(Y,Y,minus)))/2-h
    t=(H(rx,A)+H(ry,A))/2-h
    u=(H(rx,first)+H(ry,first))/2-2*h
    d1=H(R,W)-h-t
    d2=HC(R,Z,AA)-h-u+t
    d3=HC(R,T,BB)-h+u
    e=HC(R,Z,W)-HC(R,Z,AA)
    f=HC(R,T,AZ)-HC(R,T,BB)
    l=HC(R,T,WZ)-HC(R,T,AZ)
    for x in [a,d,t,u,k,d1,d2,d3,e,f,l,2*a+u-t,2*d+t-u]:
        ge(x,'six-input nonnegativity')
    eqH(d1+d2+d3+e+f+l-3*k,'full budget')
    eqH(HC(R,A,WZ)-(h+t-d1-e),'first increment given endpoint')
    eqH(HC(R,B,lambda z:(AZ(z),T(z)))-(h+u-t-d2-f),'second increment')
    eqH(HC(R,A,lambda z:(WZ(z),T(z)))-(h+t-d1-e-l),'fine labels')
    for c in [t+2*k-d1-e,a+d+d2+e,a+d+d2+f,2*k+u-d3-f]:
        ge(c,'nonnegative path length')
    if dim==1 and X=={0:1,1:2} and Y=={0:7,1:1,2:2}:
        fibre={z:n for z,n in R.items() if AZ(z)==(1,2,0)}
        ident(push(fibre,T),{0:588,1:42,2:24})
        ident(push(fibre,lambda z:plus(T(z),B(z))),{0:218,1:218,2:218})
        check(entropy_sign(H(fibre,T)-H(fibre,lambda z:plus(T(z),B(z))))<0)
    endpoint_test(push(R,lambda z:(W(z),Z(z),plus(Z(z),A(z)))),plus,neg,2)
    endpoint_test(push(R,lambda z:(AZ(z),T(z),plus(T(z),B(z)))),plus,neg,2)
    # All entropy quantities below are computed again from independent laws.
    def functional(x,y,dual):
        laws=[X]*x+[push(Y,neg) if dual else Y]*y
        if not dual:
            D={0:1}
            for p in laws:
                D=conv(D,p,plus)
            return H(D)
        D={():1}
        for p in laws:
            D=joint(D,p,lambda v,r:v+(r,))
        return H(D,lambda z:tuple(minus(v,z[0]) for v in z[1:]))-sum(H(p) for p in laws)
    vals=[]
    for dual in (False,True):
        base,short,long,delta=(-h,d,u,d3) if dual else (h,a,t,d1)
        K=functional(2,2,dual)-base
        M=(functional(1,2,dual)+functional(2,1,dual))/2-base
        eqH((functional(2,0,dual)+functional(0,2,dual))/2-base-short,'pure pairs')
        eqH((functional(3,0,dual)+functional(0,3,dual))/2-base-long,'pure triples')
        eqH(functional(3,3,dual)-base-long-delta,'cross difference')
        ge(2*M-K-short,'overlapping mixed triples')
        ge(K-short,'distance of pure representatives')
        ge(long+delta-M,'distance of mixed representatives')
        vals.append(K)
    ge(4*k-sum(vals),'paired four-entry bound')
    for r,law in [(rx,X),(ry,Y)]:
        raw=joint(joint(law,law,lambda x,y:(x,y)),law,lambda v,x:v+(x,))
        ident(push(r,ordinary),raw)


def projected_test(p,X,Y,steps):
    plus,neg=group(p)
    minus=lambda x,y:plus(x,neg(y))
    scalar=lambda a,x:a*x%p
    pairadd=lambda v,w:tuple(plus(a,b) for a,b in zip(v,w))
    def grid(x):
        r={(0,0):1}
        for i in range(p):
            for j in range(p):
                r=joint(r,x,lambda z,a:pairadd(z,(scalar(i,a),scalar(j,a))))
        ident(r,push(r,lambda z:(z[1],z[0])))
        ident(r,push(r,lambda z:(z[0],plus(*z))))
        return r
    a,c=grid(X),grid(Y)
    A=lambda z:z[0]
    W=lambda z:plus(z[0],z[2])
    Z=lambda z:plus(z[1],z[3])
    for g in [a,c]:
        endpoint_test(push(g,lambda z:(0,z[1],plus(*z))),plus,neg,1)
    R=joint(a,c,lambda i,j:i+j)
    obs=push(R,lambda z:(W(z),Z(z),plus(Z(z),A(z))))
    endpoint_test(obs,plus,neg,steps)
    h2=(H(a,A)+H(c,A))/2
    d1=H(R,W)-h2
    e=HC(R,Z,W)-HC(R,Z,lambda z:(z[0],z[2]))
    ge(e,'conditional shear dependence')
    eqH(HC(obs,lambda z:z[2],lambda z:z[:2])-h2+d1+e,'first entropy')
    ge(H(R,lambda z:(W(z),Z(z)))-(H(a)+H(c))/2,'two-coordinate distance')
    # Digit proof with actual masked observations, no digit independence.
    L=(p-1).bit_length()
    n=1<<(2*L)
    def power(x,n):
        out={0:1}
        for _ in range(n):
            out=conv(out,x,plus)
        return out
    N=power(conv(X,Y,plus),n)
    d=H(conv(N,N,plus))-H(N)
    sub=H(conv(N,N,minus))-H(N)
    three=H(conv(conv(N,N,plus),N,plus))-H(N)
    two=H(joint(N,N,lambda a,b:plus(a,2*b)))-H(N)
    for expr in [d,2*d-sub,2*d-three,three+sub-two]:
        ge(expr,'digit noise triangle and diminishing returns')
    noises={0:1}
    for l in range(L):
        new=joint(noises,N,lambda x,y:plus(x,(1<<l)*y))
        if l:
            ge(two+H(noises)-H(new),'scaled noise including nonunits')
        noises=new
    for law,arr in [(X,a),(Y,c)]:
        cost=Lin()
        for l in range(L):
            amount=p*sum((i>>l)&1 for i in range(p))
            loss=H(conv(N,power(law,amount),plus))-H(N)
            ge(d-loss,'completion by independent copies')
            cost+=loss
        ge(H(noises)+cost-H(arr,A),'digit masking')
    # Integer-count entropy and modular reduction for Bernoulli noise.
    J={0:1}
    for _ in range(p):
        J=joint(J,{0:p-1,1:1},lambda i,j:i+j)
    ge(2*lograt(2)-H(J),'geometric reference')
    ge(H(J)-H(J,lambda j:j%p),'modular count')
    weighted={0:1}
    for i in range(p):
        weighted=joint(weighted,{0:p-1,1:1},lambda j,v:plus(j,i*v))
    ge(H(weighted)-F(J[1],sum(J.values()))*lograt(p),'one success lower bound')


def tests():
    # Coefficients in a probability law are unnormalized integer masses.
    ternary_law_test({0:1,1:2},{0:1,1:2})
    ternary_law_test({0:1,1:2},{0:7,1:1,2:2})
    ternary_law_test({0:2,1:1},{0:3,2:1})
    ternary_law_test({0:1,1:1,2:1},{2:1})
    ternary_law_test({0:1},{1:1})
    # F3^2 encoded as a+3b. A subgroup plus an atom off the subgroup.
    ternary_law_test({0:9,1:9,2:9,3:1},{0:4,1:4,2:4,6:1},2)
    ternary_law_test({0:1,1:1,2:1},{0:1,3:1,6:1},2)
    for p in (2,3,4,5,7,9):
        # Check three compositions on small grids, one on larger grids.
        projected_test(p,{0:p-1,1:1},{0:p-1,1:1},3 if p<=3 else 1)
    projected_test(3,{0:2,1:1},{0:1,1:3,2:2},3)
    projected_test(4,{0:7,2:7,1:1},{1:1,3:1},2)
    print('OK  exact adversarial laws',counts)



def raw_projection(p,X,Y,cols,alternating=False):
    """Test the chain rule before imposing any optimization premise."""
    n,r=len(cols),len(cols[0])
    ident(cols[-r:],basis(r))
    plus,neg=group(p)
    minus=lambda x,y:plus(x,neg(y))
    def row(x,y):
        a={():1}
        for j in range(n):
            entries=y if alternating and j%2 else x
            a=joint(a,entries,lambda v,k:v+(k,))
        return a
    law=joint(row(X,Y),row(Y,X),lambda x,y:(x,y))
    def vec(x):
        return tuple(sum(a*b for a,b in zip(x,c))%p for c in zip(*cols))
    def outputs(z):
        return vec(z[0]),vec(z[1])
    def sums(z):
        return tuple(plus(i,j) for i,j in zip(*z))
    def common(z):
        return vec(sums(z))
    h=(H(X)+H(Y))/2
    k=H(conv(X,Y,plus))-h
    out=H(law,outputs)/2
    dp=H(law,common)-out
    info=HC(law,sums,common)-HC(law,sums,outputs)
    ge(info,'discarded information')
    ent=Lin()
    dist=Lin()
    for j in range(n-r):
        def label(z):
            return outputs(z),z[0][:j],z[1][:j]
        x=HC(law,lambda z:z[0][j],label)
        y=HC(law,lambda z:z[1][j],label)
        eqH(HC(law,lambda z:(z[0][j],z[1][j]),label)-x-y,'independence')
        entropy=HC(law,lambda z:sums(z)[j],label)
        ge(HC(law,lambda z:sums(z)[j],lambda z:(outputs(z),sums(z)[:j]))-entropy,
           'earlier entries reveal earlier sums')
        ent+=(x+y)/2
        dist+=entropy-(x+y)/2
        ge(entropy-x,'independent noise')
        ge(entropy-y,'independent noise')
    eqH(ent-(n*h-out),'telescoping input costs')
    ge(n*k-dp-info-dist,'raw multicoordinate projection')
    ge(out-r*h,'pivot cost')
    eqH(H(law,sums)-n*(h+k),'column independence')
    # Explicit non-even reference penalty 2 tau(Z)=2 d(Z;R).
    ref={0:1,1:3}
    def pen(z):
        return 2*H(conv(z,ref,minus))-H(z)-H(ref)
    def by_fibre(law,lab,obs):
        ds={}
        for z,m in law.items():
            inc(ds.setdefault(lab(z),{}),obs(z),m)
        return sum(F(sum(v.values()),sum(law.values()))*pen(v) for v in ds.values())
    for i,law0 in enumerate([X,Y]):
        for sign in [1,-1]:
            obs=lambda z:(sign*z[i][0])%p
            val=by_fibre(law,outputs,obs)
            cost=H(law,obs)-HC(law,obs,outputs)
            diff=val-pen(push(law,obs))
            ge(cost-diff,'reference conditioning')
            ge(cost+diff,'fixed sign reverse conditioning')
            total=lambda z:sum(sign*x for x in z[i])%p
            cost=H(law,total)-H(law0)
            diff=pen(push(law,total))-pen(push(law,obs))
            ge(cost-diff,'reference convolution')
            ge(cost+diff,'fixed sign reverse convolution')


def relative(p,q):
    # The caller uses a reference with positive mass on the support.
    a,b=sum(p.values()),sum(q.values())
    return sum((F(v,a)*lograt(F(v*b,a*q[x])) for x,v in p.items()),Lin())


def covering_tests():
    plus,neg=group(3,2)
    universe=set(range(9))
    groups={frozenset({0}),frozenset(universe)}
    for v in range(1,9):
        groups.add(frozenset({0,v,neg(v)}))
    ident(len(groups),6)
    total=0
    for mask in range(1,1<<9):
        A={i for i in universe if mask>>i & 1}
        n=len(A)
        sumsets=[{plus(x,y) for x in A for y in B} for B in (A,{neg(x) for x in A})]
        opt=None
        for L in groups:
            size=len(L)
            cosets={frozenset(plus(x,y) for y in L) for x in A}
            M=max(len(A & cos) for cos in cosets)
            value=F(n*size,M*M)
            if opt is None or value<opt:
                opt=value
            check(n<=value*M and size<=value*M)
            for S in sumsets:
                check(len(cosets)*M<=len(S))
                shrunk=1 if n<3 else 3 if n<9 else 9
                pieces=len(cosets)*(size//shrunk if size>n else 1)
                check(pieces<=3*F(len(S),n)*value,'covering count')
                total+=1
        for S in sumsets:
            check(opt**50<=F(len(S),n)**747,'KL coefficient test')
    ident(total,511*6*2)
    # Check the particular noise attaining the subgroup value.
    for A in ({0,1,3,7},{0,1,2},{0,2,5,8,7}):
        for L in groups:
            v=max(universe,key=lambda x:len(A & {plus(x,y) for y in L}))
            M=len(A & {plus(v,y) for y in L})
            noise={plus(y,neg(v)):1 for y in L}
            Q=conv({x:1 for x in A},noise,plus)
            check(all(Q[x]==M for x in L))
            eqH(relative({x:1 for x in L},Q)-lograt(F(len(A),M)),'KL witness')
    # Two distinct conditional laws, with a noise for each, and a
    # positive common reference for the reverse conditioning bound.
    def mix(x,y):
        out={}
        for law,weight in [(x,F(1,3)),(y,F(2,3))]:
            for t,n in law.items():
                inc(out,t,weight*F(n,sum(law.values())))
        return out
    X,Y={0:2,1:1},{3:2,1:1,4:2}
    P={0:1,1:1,3:1}
    q1=conv(P,{z:1+z for z in universe},plus)
    q2=conv(P,{z:9-z for z in universe},plus)
    Q=mix(q1,q2)
    Z=mix(X,Y)
    ge((relative(X,q1)+2*relative(Y,q2))/3-relative(Z,Q),'log sum')
    eqH((relative(X,Q)+2*relative(Y,Q))/3-relative(Z,Q)-H(Z)+(H(X)+2*H(Y))/3,
        'common reference information')
    print('OK  all',total,'subset, subgroup and sign cases in F3 squared')


if __name__=='__main__':
    check_shannon_maps()
    general()
    six_maps()
    ternary()
    secondary()
    for p,X,Y in [(3,{0:1,1:2},{0:2,1:3,2:1}),
                  (4,{0:4,2:4,1:1},{1:1,3:1}),
                  (5,{0:4,1:1},{0:1,1:1}),(3,{0:1},{0:1,1:1,2:1})]:
        raw_projection(p,X,Y,[(0,),(2,),(1,)])
        raw_projection(p,X,Y,[(1,),(1,),(1,)],True)
        raw_projection(p,X,Y,[(2,1),(1,1),(1,0),(0,1)])
    covering_tests()
    tests()

