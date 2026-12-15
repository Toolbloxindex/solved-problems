"""Reproduce the exact finite checks with python3 -I -B verify_crnt_rev_bt.py."""
import resource
cap = min([260000000] + [v for v in resource.getrlimit(resource.RLIMIT_AS) if v >= 0])
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

from itertools import combinations as choose, permutations as perms, product
from math import gcd, prod, lcm
from collections import Counter
from fractions import Fraction as F

def check(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)

def sub(u,v):
    return tuple(x-y for x,y in zip(u,v))

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

def det(M):
    (a,b,c),(d,e,f),(g,h,i)=M
    return a*(e*i-h*f)-b*(d*i-f*g)+c*(d*h-e*g)

def null4(rows):
    return tuple((-1)**i*det([row[:i]+row[i+1:] for row in rows]) for i in range(4))

def words(n):
    return sorted(tuple(t.count(i) for i in range(n)) for m in range(3)
                  for t in product(range(n),repeat=m) if tuple(sorted(t))==t)

def name(u):
    return ''.join(k*v for k,v in zip('XYZW',u)) or '0'

def graph(g):
    return ' '.join(name(u)+'-'+name(v) for u,v in g)

# Exhaustive graph orbit enumeration. All complex tuples and edge lists are sorted.
def trees():
    for g in choose(list(choose(range(5),2)),4):
        seen={0}
        for _ in range(4):
            for i,j in g:
                if i in seen or j in seen:
                    seen.update((i,j))
        if len(seen)==5:
            yield g

def test_set(U):
    dif=[sub(u,U[0]) for u in U[1:]]
    if len(U[0])==3:
        if any(det(t) for t in choose(dif,3)):
            return ()
    else:
        for triple in choose(dif,3):
            w=null4(triple)
            if any(w):
                if min(w)*max(w)>0 and all(dot(w,d)==0 for d in dif):
                    return tuple(sorted(abs(x)//gcd(*w) for x in w))
                return None

def census(n,directed):
    T=list(trees())
    check(len(T)==125)
    counts=Counter()
    out=[]
    for U in choose(words(n),5):
        w=test_set(U)
        if w is None:
            continue
        counts[w,'sets']+=1
        images=[tuple(tuple(u[i] for i in p) for u in U) for p in perms(range(n))]
        if any(tuple(sorted(V))<U for V in images):
            continue
        stab=[V for V in images if tuple(sorted(V))==U]
        counts[w,'reps']+=1
        for g in T:
            G=tuple((U[i],U[j]) for i,j in g)
            if any(tuple(sorted(tuple(sorted((V[i],V[j]))) for i,j in g))<G for V in stab):
                continue
            counts[w,'trees']+=1
            out.append((w,G))
        for t in perms(range(1,5)):
            order=(0,)+t
            def cycle(V):
                C=tuple(V[i] for i in order)
                a=C.index(min(C))
                return C[a:]+C[:a]
            if all(cycle(V)>=cycle(U) for V in stab):
                counts[w,'cycles']+=1
                directed.append((w,cycle(U)))
    print(n,counts,flush=True)
    return out,counts

def net(G):
    z=null4(list(zip(*(sub(v[:3],u[:3]) for u,v in G))))
    g=gcd(*z)
    check(g>0)
    return tuple(i//g for i in z)

def data(G,z,extra):
    return [(u,v,p) for (a,b),i,m in zip(G,z,extra) for u,v,p in
            ((a,b,max(i,0)+m),(b,a,max(-i,0)+m)) if p]

def mat(R,n):
    return tuple(sum((v[i]-u[i])*q*u[j] for u,v,q in R)
                 for i in range(n) for j in range(n))

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def vals(J,n):
    a=tuple(-J[i*n+i] for i in range(n))
    b={(i,j):a[i]*a[j]-J[i*n+j]*J[j*n+i] for i,j in choose(range(n),2)}
    c=[]; h=[]
    for i,j,k in choose(range(n),3):
        c.append(-det([(J[t*n+i],J[t*n+j],J[t*n+k]) for t in (i,j,k)]))
        h.append(a[i]*b[j,k]+a[j]*b[i,k]+a[k]*b[i,j]-c[-1])
    return tuple(b.values()),tuple(c),tuple(h)

def signs(L,n):
    # Coefficients in all ray weights for each principal minor or squarefree H.
    m=len(L)
    V=[vals(x,n) for x in L]
    neg=[any(min(v[i])<0 for v in V) for i in range(3)]
    def test(i,x):
        if min(x)<0: neg[i]=True
    pair={}
    for i,j in choose(range(m),2):
        A,B=L[i],L[j]
        P=pair[i,j]=vals(add(A,B),n)
        D=vals(sub(A,B),n)
        test(0,sub(sub(P[0],V[i][0]),V[j][0]))
        for k in (1,2):
            x,y=V[i][k],V[j][k]
            test(k,sub(sub(P[k],D[k]),add(y,y)))
            test(k,sub(add(P[k],D[k]),add(x,x)))
    for i,j,r in choose(range(m),3):
        T=vals(add(add(L[i],L[j]),L[r]),n)
        for k in (1,2):
            x=T[k]
            for a,b in ((i,j),(j,r),(i,r)):
                x=sub(x,pair[a,b][k])
            for t in (i,j,r): x=add(x,V[t][k])
            test(k,x)
    return tuple(neg)

# Restricted Jacobian and Hessian. R lists (source, target, equilibrium flux).
def field(R,d,w):
    n=len(d)
    lift=[tuple(int(i==j) for j in range(3)) for i in range(3)]
    if w: lift.append(tuple(-w[i]*F(1,w[3]) for i in range(3)))
    A=[[0]*3 for _ in range(3)]
    T=[[[0]*3 for _ in range(3)] for i in range(3)]
    for u,v,p in R:
        N=sub(v,u)
        ij=[i for i in range(n) for _ in range(u[i])]
        for i in ij:
            for j in range(3):
                if lift[i][j]:
                    t=p*d[i]*lift[i][j]
                    for l in range(3):
                        if N[l]: A[l][j]+=N[l]*t
        if len(ij)==2:
            i,j=ij
            k=p*d[i]*d[j]
            for a in range(3):
                for b in range(3):
                    m=lift[i][a]*lift[j][b]+lift[i][b]*lift[j][a]
                    if m:
                        for l in range(3):
                            if N[l]: T[l][a][b]+=N[l]*m*k
    return A,T

def adj(A):
    return [[A[(j+1)%3][(i+1)%3]*A[(j+2)%3][(i+2)%3]-
             A[(j+1)%3][(i+2)%3]*A[(j+2)%3][(i+1)%3]
             for j in range(3)] for i in range(3)]

def trace(A):
    return sum(A[i][i] for i in range(3))

def mv(A,x):
    return tuple(dot(r,x) for r in A)

def mul(t,x):
    return tuple(i*t for i in x)

def bil(T,x,y):
    return tuple(dot(mv(t,y),x) for t in T)

def cubic(A,T):
    # Complex quantities are pairs of real vectors in the basis (1,tau).
    J=adj(A)
    a=-trace(A); b=trace(J)
    check(a>0 and b>0 and -det(A)==a*b)
    E=[[x+(i==j)*a for j,x in enumerate(r)] for i,r in enumerate(A)]
    U=[[x-(i==j)*b for j,x in enumerate(r)] for i,r in enumerate(J)]
    G=[[x-4*(i==j)*b for j,x in enumerate(r)] for i,r in enumerate(J)]
    j=next(i for i in range(3) if U[i][i] or E[i][i])
    x=tuple(r[j] for r in U); y=tuple(r[j] for r in E)
    xx=bil(T,x,x); yy=mul(b,bil(T,y,y))
    m=mv(J,add(xx,yy))
    u=sub(xx,yy); v=mul(2,bil(T,x,y))
    h=sub(mv(G,u),mul(2*b,mv(E,v)))
    k=add(mv(G,v),mul(2,mv(E,u)))
    l=bil(T,x,m); r=bil(T,y,m)
    X=sub(mul(6,sub(mul(a,l),mul(2*b,r))),
          mul(a,add(bil(T,x,h),mul(b,bil(T,y,k)))))
    Y=sub(mul(6,add(mul(a,r),mul(2,l))),
          mul(a,sub(bil(T,x,k),bil(T,y,h))))
    p=dot(U[j],X)-b*dot(E[j],Y)
    q=dot(U[j],Y)+dot(E[j],X)
    u=U[j][j]; v=E[j][j]
    R=-3*a*u-(a*a-2*b)*v
    I=(a*a-2*b)*u-3*a*b*v
    norm=dot(x,x)+b*dot(y,y)
    value=F(p*R+q*I,12*a*b*(b*R*R+I*I)*norm)
    # Independent homological solve with eigenvector component j fixed at one.
    raw=nf(A,T,3,j)[0]
    check(isinstance(raw,F) and value*norm==raw*(u*u+b*v*v))
    return value

class Cx:
    """Pair (real, coefficient of tau), with tau^2 = -b."""
    def __init__(self,x,y=0):
        self.x=x
        self.y=y
    def bar(self):
        return Cx(self.x,-self.y)
    def __add__(self,o):
        if isinstance(o,Cx): return Cx(self.x+o.x,self.y+o.y)
        return Cx(self.x+o,self.y)
    __radd__=__add__
    def __neg__(self):
        return Cx(-self.x,-self.y)
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return (-self)+o
    def __mul__(self,o):
        if isinstance(o,Cx):
            return Cx(self.x*o.x-self.b*(self.y*o.y),self.y*o.x+self.x*o.y)
        return Cx(self.x*o,self.y*o)
    __rmul__=__mul__
    def inv(self):
        return self.bar()*(F(1)/(self.x*self.x+self.b*self.y*self.y))

def nf(A,T,order,col=0):
    # Real arithmetic uses rational numbers, intervals, or first-order interval jets.
    J=adj(A)
    a=-trace(A); b=trace(J)
    Cx.b=b
    E=[[x+(i==j)*a for j,x in enumerate(r)] for i,r in enumerate(A)]
    def co(d):
        return [[Cx(x-(i==j)*d*d*b,E[i][j]*d) for j,x in enumerate(r)]
                for i,r in enumerate(J)]
    M=co(1)
    r=Cx(-2*b,2*a).inv()
    m=M[col][col].inv()
    q=tuple(row[col]*m for row in M)
    rho=mul(r,M[col])
    h={(1,0):q,(0,1):tuple(e.bar() for e in q)}
    g={}
    for n in range(2,order+1):
        for j in range((n+1)//2, n+1 if n<order else (n+3)//2):
            k=n-j; d=j-k
            R=(Cx(0),)*3
            for (p,l),hp in h.items():
                t=(j-p,k-l)
                if (p,l)>t or t not in h:continue
                term=bil(T,hp,h[t])
                if t==(p,l):term=mul(F(1,2),term)
                R=add(R,term)
            for s,G in g.items():
                if min(j,k)>=s:
                    R=sub(R,mul(G*(j-s)+G.bar()*(k-s),h[j-s,k-s]))
            if d==1:
                g[k]=dot(rho,R)
                if n==order:return tuple(t.x for t in g.values())
                U=add(mv(E,R),mul(Cx(0,2),R))
                H=mul(r,sub(U,mul(Cx(a,3)*g[k],q)))
            else:
                H=mul(Cx(a*(1-d*d)*b,d*(1-d*d)*b).inv(),mv(co(d),R))
            h[j,k]=H
            if j!=k:h[k,j]=tuple(e.bar() for e in H)

SCALE=1<<448
class Box:
    __slots__='lo','hi'
    def __init__(self,l,h=None):
        self.lo=l
        self.hi=l if h is None else h
    def __neg__(self):return Box(-self.hi,-self.lo)
    def __add__(self,x):
        if not isinstance(x,Box):
            if isinstance(x,(Jet,Cx)):return NotImplemented
            x=box(x)
        return Box(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return (-self)+x
    def __mul__(self,x):
        if isinstance(x,int):
            if x>=0:return Box(self.lo*x,self.hi*x)
            return Box(self.hi*x,self.lo*x)
        if not isinstance(x,Box):
            if isinstance(x,(Jet,Cx)):return NotImplemented
            x=box(x)
        a,b,c,d=self.lo*x.lo,self.lo*x.hi,self.hi*x.lo,self.hi*x.hi
        return Box(min(a,b,c,d)//SCALE,-(-max(a,b,c,d)//SCALE))
    __rmul__=__mul__
    def inv(self):
        check(self.lo*self.hi>0,'zero divisor')
        return Box(SCALE*SCALE//self.hi,-(-SCALE*SCALE//self.lo))
    def __rtruediv__(self,v):return self.inv()*v
    def mid(self):return F(self.lo+self.hi,2*SCALE)
    def mag(self):return F(max(abs(self.lo),abs(self.hi)),SCALE)
    def bounds(self,d=1):
        return self.lo*d//SCALE,-(-self.hi*d//SCALE)

def box(x):
    if isinstance(x,int):return Box(x*SCALE)
    check(isinstance(x,F))
    return Box((x*SCALE)//1,-((-x*SCALE)//1))

class Jet:
    __slots__='v','dv'
    def __init__(self,v,dv):
        self.v=v
        self.dv=dv
    def __neg__(self):return Jet(-self.v,tuple(-v for v in self.dv))
    def __add__(self,x):
        if isinstance(x,Cx):return NotImplemented
        if isinstance(x,Jet):return Jet(self.v+x.v,add(self.dv,x.dv))
        return Jet(self.v+x,self.dv)
    __radd__=__add__
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return (-self)+x
    def __mul__(self,x):
        if isinstance(x,Cx):return NotImplemented
        if isinstance(x,Jet):
            return Jet(self.v*x.v,add(mul(x.v,self.dv),mul(self.v,x.dv)))
        return Jet(self.v*x,mul(x,self.dv))
    __rmul__=__mul__
    def __rtruediv__(self,v):
        t=self.v.inv()
        return Jet(t*v,mul(-v*t*t,self.dv))

def jets(x):
    return [Jet(v,tuple(box(int(i==j)) for j in range(len(x)))) for i,v in enumerate(x)]

def cycle_data(st,q,n):
    U=[tuple(s.count(k) for k in 'XYZW'[:n]) for s in st.split()]
    return list(zip(U,U[1:]+U[:1],q))

def seven_data(x):
    t,y,z=x
    R=cycle_data('ZW YW XY ZZ XZ',[t,1,t,t,1],4)
    return R,[1,y,z,4]

def seven(x):
    R,d=seven_data(x)
    return field(R,d,(1,1,1,1))

def check_seven_rates():
    """Compare the displayed cycle 7 rates with the fluxes used by the enclosure."""
    # Each side is a monomial in 2, t, y, z. Use distinct prime images
    # so equality of integers tests all exponents by unique factorization.
    t,y,z=3,5,7
    reactions,d=seven_data((t,y,z))
    rates=(4*t*z,4*y,t*y,t*z**2,z)
    check(len(rates)==len(reactions))
    for k,(u,v,p) in zip(rates,reactions):
        check(k==p*prod(a**j for a,j in zip(d,u)),u,k)
    print('Closed cycle 7 rate monomials verified: 4tz, 4y, ty, tz^2, z')

def system(make,x,m):
    A,T=make(x)
    a=-trace(A); b=trace(adj(A))
    return (a*b+det(A),)+nf(A,T,2*m-1)

def inverse(M):
    if len(M)==3:
        C,d=adj(M),det(M)
    else:
        (a,b),(c,d)=M
        C,d=((d,-b),(-c,a)),a*d-b*c
    check(d!=0)
    return [mul(F(1,d),r) for r in C]

def certify(make,center,radius):
    """Prove existence, uniqueness, unfolding rank and the next nonzero coefficient.
    The radius is given in integer units of 1/SCALE. The Jacobian enclosure
    controls the infinity norm of the derivative of x -> x - C F(x).
    """
    m=len(center)
    x=list(map(box,center))
    B=[a+Box(-radius,radius) for a in x]
    check(all(u.lo>0 for u in B))
    A,T=make(B)
    a=-trace(A); b=trace(adj(A))
    check(a.lo>0 and b.lo>0)
    Y=system(make,jets(B),m)
    J=[r.dv for r in Y]
    C=inverse([[v.mid() for v in r] for r in J])
    mid=system(make,x,m)
    err=mv(C,mid)
    radius=F(radius,SCALE)
    row=[]
    for i,r in enumerate(C):
        norm=sum((dot(r,col)-int(i==j)).mag() for j,col in enumerate(zip(*J)))
        row.append(err[i].mag()/radius+norm)
    check(max(row)<1,'contraction')
    l=nf(A,T,2*m+1)[-1]
    check(l.lo*l.hi>0,'degenerate')
    return a,b,l,max(row)

def flux(G,z,v):
    return [(u,t,v[j]+v[4]*k) for j,((a,b),i) in enumerate(zip(G,z))
            for u,t,k in ((a,b,max(i,0)),(b,a,max(-i,0)))]
def simple_cycles(n):
    for U in choose(words(n),6):
        w=test_set(U)
        if w is None:continue
        images=[tuple(tuple(u[i] for i in p) for u in U) for p in perms(range(n))]
        if any(tuple(sorted(V))<U for V in images):continue
        stab=[V for V in images if tuple(sorted(V))==U]
        for t in perms(range(1,6)):
            order=(0,)+t
            def cycle(V):
                C=tuple(V[i] for i in order)
                a=C.index(min(C))
                return C[a:]+C[:a]
            if all(cycle(V)>=cycle(U) for V in stab):yield w,cycle(U)

def check_five_cycles(directed):
    # The rays use a translated kernel vector and its complement.
    flags=Counter()
    for weights,U in directed:
        G=tuple(zip(U,U[1:]+U[:1]))
        z=net(G[:4])+(0,)
        check(max(z)>min(z))
        n=len(U[0])
        L=[]
        for r in ([x-min(z) for x in z],[max(z)-x for x in z]):
            R=[(u,v,q) for (u,v),q in zip(G,r)]
            check(all(sum(q*(v[j]-u[j]) for u,v,q in R)==0 for j in range(n)))
            L.append(mat(R,n))
        nb,nc,nh=signs(L,n)
        check(not nc)
        if nb or nh:
            flags[weights]+=1
    check(flags==Counter({():11,(1,1,1,1):7,(1,1,1,2):2}))
    print("Directed five-cycle survivors",flags)

def rescue(L,n):
    # Multiply the squarefree H coefficients by t + a single symmetric weight.
    from itertools import combinations_with_replacement
    def h(ids):
        a,b,c=ids
        x=vals(add(add(L[a],L[b]),L[c]),n)[2]
        for j,k in ((a,b),(a,c),(b,c)):
            x=sub(x,vals(add(L[j],L[k]),n)[2])
        for j in ids:x=add(x,vals(L[j],n)[2])
        fac=6 if a==c else 2 if (a==b or b==c) else 1
        check(all(y%fac==0 for y in x))
        return tuple(y//fac for y in x)
    co={ids:h(ids) for ids in combinations_with_replacement(range(5),3)}
    for j in range(1,5):
        d={}
        for ids,v in co.items():
            for i in (0,j):
                k=tuple(sorted(ids+(i,)))
                d[k]=add(d.get(k,(0,)*len(v)),v)
        if all(min(x)>=0 for x in d.values()):return j
    return 0

def partition(out):
    table={}
    ways=Counter()
    solved=Counter()
    for weights,G in out:
        n=len(G[0][0])
        z=net(G)
        sym=[mat([(u,v,1),(v,u,1)],n) for u,v in G]
        flagged=0
        for zz in (z,tuple(-v for v in z)):
            M=mat(data(G,zz,[0]*4),n)
            L=[M]+sym
            nb,nc,nh=signs(L,n)
            check(not nc)
            if nb or nh:
                i=len(table)+1
                w=()
                if n==4:
                    w=next(p for p in perms(weights) if all(dot(p,sub(u,v))==0 for u,v in G))
                table[i]=(n,w,zz,G)
                flagged+=1
                if i in (29,166,201):
                    j=rescue(L,n)
                    check(not nb and j)
                    print('H multiplier',i,j,graph(G))
                    solved[weights]+=1
        ways[weights,flagged]+=1
    print('Classes by weight and number of flagged orientations',ways)
    check(len(table)==248 and table[127][3]==table[128][3] and table[221][3]==table[222][3])
    return table,ways,solved

def verify_R(R,d,w):
    n=len(d)
    check(all(q>0 and (not w or dot(w,u)==dot(w,v)) for u,v,q in R))
    check(all(sum(q*(v[j]-u[j]) for u,v,q in R)==0 for j in range(n)))
    check(all(x>0 for x in d))

def integers(R,d,w):
    # Simultaneously integral concentrations and rates.
    verify_R(R,d,w)
    h=lcm(*d)
    e=[h//x for x in d]
    k=[p*h**(2-sum(u))*prod(x**j for x,j in zip(d,u)) for u,v,p in R]
    check(all(type(x)==int and x>0 for x in k+e))
    check(all(c*prod(x**j for x,j in zip(e,u))==p*h*h for c,(u,v,p) in zip(k,R)))
    return h,e,k

def H(A):return det(A)-trace(A)*trace(adj(A))

def witness(i,row,values,verbose):
    n,w,z,G=row
    check(len(values)==n+5 and min(values)>0)
    d=values[5:]
    R=flux(G,z,values)
    h,e,k=integers(R,d,w)
    A,T=field(R,d,w)
    a=-trace(A);b=trace(adj(A))
    l=cubic(A,T)
    check(l!=0)
    for j in range(n):
        U=d[:];V=d[:]
        U[j]+=1; V[j]-=1
        slope=F(H(field(R,U,w)[0])-H(field(R,V,w)[0]),2)
        if slope:break
    check(slope)
    if i in (87,225):
        from math import isqrt
        omega=isqrt(int(b))*h
        check(omega*omega==b*h*h)
        reference = {
            (87,False):(2976,16,-16407552,F(-120792294947,4304614095200)),
            (87,True):(4896,24,-45930240,F(104169445631,10449756524820)),
            (225,False):(384,6,754920,F(-6490987343,287845387200)),
            (225,True):(2376,24,70917120,F(148446411851,20308287501216))}
        check(j==0 and (a*h,omega,slope*h**3,l/(h*omega))==reference[i,l>0])
        print('ID',i,'frequency and unit-frequency l1',omega,l/(h*omega))
        Ac,Bc=field(R,list(map(box,d)),w)
        g=nf(Ac,Bc,3)[0]
        check(g.lo*l>0 and g.hi*l>0)
    if verbose or i in (47,87,184,225):
        print('Hopf',i,graph(G),'net',z,'state',e,'k',k,'a,b',a*h,b*h*h,
              'axis','XYZW'[j],'slope',slope*h**3,'L',l/h)
    return l/h

def bautin(i,row,v,verbose):
    n,w,z,G=row
    check(len(v)==n+10)
    axis,j,x,y,sgn=v[-5:]
    par=v[:-5]
    check(min(par)>0 and 0<=axis<n and 0<=j<n+5 and j!=axis+5)
    def make(X):
        data=par[:]
        data[5+axis],data[j]=X
        return field(flux(G,z,data),data[5:],w)
    a,b,l,contraction=certify(make,[F(x,1<<176),F(y,1<<176)],1<<(448-174))
    check(l.lo*sgn>0 and abs(sgn)==1)
    if verbose or i in (87,225):
        print('Bautin',i,'a,b',a.bounds(),b.bounds(),'Re g32',l.bounds(10**6),'millionths')
    return sgn

def codim3():
    values=[32392052045589847699923259870763541799476,
            260771593459550618402551823563148788577,
            1815894024151760773865309243636347750692]
    for t in (1,2):
        R=cycle_data('ZW YW XY ZZ XZ',[t,1,t,t,1],4)
        verify_R(R,[1]*4,(1,1,1,1))
        check(test_set([u for u,v,p in R])==(1,1,1,1))
    a,b,l,r=certify(seven,[F(2*i+1,2<<128) for i in values],1<<(448-129))
    check(r<F(53,100) and a.bounds()==(1697,1698) and b.bounds()==(479,480))
    check(l.bounds(10**12)==(-186626130534,-186626130533))
    print('Closed codimension three, Re g43 in trillionths',l.bounds(10**12))

def bt(n):
    w=(1,1,1,1) if n==4 else ()
    st='WW YW XW ZW ZZ YZ' if w else '0 Y X Z ZZ YZ'
    R=cycle_data(st,(5,1,1,5,1,5),n)
    check(test_set([u for u,v,p in R])==w)
    d=[1,7,3,1] if w else [1,2,3]
    h,e,k=integers(R,d,w)
    A,T=field(R,d,w)
    a=-trace(A)
    check(a>0 and trace(adj(A))==det(A)==0)
    q0=(-21,-3,19) if w else (-6,-3,4)
    q1=(14,-1,-4) if w else (8,1,-1)
    p0=mul(F(1,2048),(29,-94,125)) if w else mul(F(1,361),(16,-55,73))
    p1=mul(F(1,32),(3,-2,3)) if w else mul(F(1,19),(3,-2,3))
    zero=(0,)*3
    check(mv(A,q0)==zero and mv(A,q1)==q0)
    AT=list(zip(*A))
    check(mv(AT,p1)==zero and mv(AT,p0)==p1)
    check([dot(p,q) for p in (p0,p1) for q in (q0,q1)]==[1,0,0,1])
    alpha=dot(p1,bil(T,q0,q0))*F(1,2)
    beta=dot(p1,bil(T,q0,q1))+dot(p0,bil(T,q0,q0))
    check((alpha,beta)==((F(-845,4),F(-45227,128)) if w else (F(-360,19),F(-21054,361))))
    check(dot(p1,sub(R[0][1][:3],R[0][0][:3]))!=0)
    # Vary d_X. The two-minor sum and the determinant are affine in it.
    d[0]+=1
    C,_=field(R,d,w)
    check(det(C)==0 and trace(adj(C))==(63 if w else 18))
    print('BT',n,'d_X slope',trace(adj(C)),'normal form',alpha,beta,'integer state',e,'k',k)

def disconnected(n):
    cnt=Counter()
    for U in choose(words(n),5):
        for P0 in choose(U,3):
            pair=tuple(a for a in U if a not in P0)
            D=(sub(P0[1],P0[0]),sub(P0[2],P0[0]),sub(*pair))
            w=()
            if n==3:
                if not det(D):continue
            else:
                z=null4(D)
                if min(z)*max(z)<=0:continue
                w=tuple(sorted(abs(i)//gcd(*z) for i in z))
            cnt[w,'labeled']+=1
            def image(t,p):
                return tuple(sorted(tuple(v[i] for i in p) for v in t))
            if all((image(P0,p),image(pair,p))>=(P0,pair) for p in perms(range(n))):
                cnt[w,'disjoint']+=1
    return cnt

class P(dict):
    def __init__(self,x=0):
        if type(x)==int:
            if x:super().__init__({0:x})
        elif type(x)==F:
            if x:super().__init__({0:int(x)});check(x==int(x))
        else:super().__init__((k,v) for k,v in x.items() if v)
    def __neg__(self):return P({k:-v for k,v in self.items()})
    def __add__(self,o):
        if not isinstance(o,P):o=P(o)
        c=self.copy()
        for k,v in o.items():
            c[k]=c.get(k,0)+v
        out=P()
        out.update((k,v) for k,v in c.items() if v)
        return out
    __radd__=__add__
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return (-self)+o
    def __mul__(self,o):
        if isinstance(o,F):check(o==int(o));o=int(o)
        if isinstance(o,int):return P({k:x*o for k,x in self.items()})
        if not isinstance(o,P):return NotImplemented
        if len(o)>len(self):return o*self
        check(all(a+b<64 for a,b in zip(self.degrees(),o.degrees())))

        c={}
        for i,x in self.items():
            for j,y in o.items():
                k=i+j;c[k]=c.get(k,0)+x*y
        out=P()
        out.update((k,v) for k,v in c.items() if v)
        return out
    __rmul__=__mul__

    def degrees(self):
        if not hasattr(self,'maxima'):
            self.maxima=[max(((j>>i)&63 for j in self),default=0) for i in range(0,42,6)]
        return self.maxima

def mm(A,B):
    return [[dot(a,b) for b in zip(*B)] for a in A]
def skew_covariance(A):
    J=adj(A);a=-trace(A);b=trace(J)
    E=[[x+(i==j)*a for j,x in enumerate(r)] for i,r in enumerate(A)]
    h=adj(E)[0]
    K=[[P(0),h[2],-h[1]],[-h[2],P(0),h[0]],[h[1],-h[0],P(0)]]
    S=mm(A,K)
    return J,a,b,E,K,S
def signpoly(A,T):
    J,a,b,E,K,S=skew_covariance(A)
    M=[[X-(i==j)*b for j,X in enumerate(l)] for i,l in enumerate(J)]
    G=[[X-4*(i==j)*b for j,X in enumerate(l)] for i,l in enumerate(J)]
    H=a*b+det(A)
    m=mv(J,[sum(dot(l,s) for l,s in zip(L,S)) for L in T])
    out=P()
    for i in range(3):
        L=[[T[j][i][l] for l in range(3)] for j in range(3)]
        bvm=mv(L,m)
        K2=mm(L,K)
        S2=mm(L,S)
        GK=mm(G,K2)
        GS=mm(G,S2)
        EK=mm(E,K2)
        ES=mm(E,S2)
        def ctr(U):return tuple(sum(dot(l,s) for l,s in zip(L,U)) for L in T)
        X=sub(mul(6*a,bvm),mul(a,sub(ctr(GS),mul(2*b,ctr(EK)))))
        Y=sub(mul(12,bvm),mul(a,add(ctr(GK),mul(2,ctr(ES)))))
        out+=dot(sub(mul(a*a-2*b,E[i]),mul(3*a,M[i])),X)
        out+=dot(add(mul(a*a-2*b,M[i]),mul(3*a*b,E[i])),Y)
    return -out,H
def split(P0,i):
    mask=63<<(6*i)
    l=max((m&mask for m in P0),default=0)>>(6*i)
    bins=[P() for _ in range(l+1)]
    for j,c in P0.items():
        bins[(j&mask)>>(6*i)][j-(j&mask)]=c
    return bins
def collect(P0,exponent,variable):
    # Replace each factor (u*t) by (w-u*r) wherever both occur.
    result=P()
    for j,c in P0.items():
        h=min(j&63,(j>>18)&63)
        check(h<=1)
        if h:
            result+=P({j-exponent:c})*variable
        else:
            result[j]=result.get(j,0)+c
    return P(result)

def raw(vtx,eta):
    # Variables are u,v,r,t,y,w,x in that order. Eliminate the reservoir.
    u,v,r,t,y,w,x=vtx
    G=tuple(tuple(tuple(s.count(k) for k in 'XYZW') for s in e.split('-'))
            for e in 'ZZ-ZW ZZ-XZ YZ-YW YW-XZ'.split())
    R=flux(G,(-1,0,1,0),[r*eta,v,r*(1-eta),1,t])
    A,T=field(R,[x,y,1,u],(1,1,1,1))
    if eta==0:
        S=skew_covariance([[P(c) for c in row] for row in A])[-1]
        sy=S[1][1]
        check(len(sy)==31 and max(sy.values())<0 and any((j&63)==0 for j in sy))
    def cv(a):return collect(P(a),1+(1<<18),w-u*r)
    A=[[cv(i) for i in row] for row in A]
    T=[[[cv(i) for i in row] for row in L] for L in T]
    return A,T

def use_hopf(p,h,g):
    # g^5 p(h/g), computed by Horner, with a fixed degree bound.
    coeff=split(p,3)
    check(len(coeff)<=6)
    p.clear()
    result=P()
    for j in range(len(coeff)-1,-1,-1):
        q=coeff.pop()
        for _ in range(5-j):q=q*g
        result=result*h+q
    return result

def packed_sign(Z):
    # Substitute v=(1+u)(1+V), x=(2+u+y+V+w+r+X)/V.
    # Pack the two powers of u,V as digits of a single integer.
    def deg(m,i):return (m>>(6*i))&63
    check(all(0<=m<(1<<42) and deg(m,3)==0 for m in Z))
    V=max(deg(m,1) for m in Z)
    U=max(deg(m,0)+deg(m,1) for m in Z)
    D=max(deg(m,6) for m in Z)
    check(all(max(deg(m,i) for m in Z)+D<64 for i in (2,4,5,6)))
    N=U+D+1
    B=sum(abs(c) << (2*deg(m,1)+3*deg(m,6)) for m,c in Z.items()).bit_length()+2
    fac=[((1+(1<<B))*(1+(1<<(B*N))))**i for i in range(V+1)]
    layers=[{} for _ in range(D+1)]
    for m,c in Z.items():
        i,j,h=deg(m,0),deg(m,1),deg(m,6)
        k=(m%(1<<36))>>12
        z=layers[h]
        z[k]=z.get(k,0)+((c*fac[j])<<(i*B))
    Z.clear()
    mask=sum(1<<(B*i+B-1) for i in range((V+D+1)*N))
    z={}
    for i in reversed(range(D+1)):
        a=layers[i]
        L=(D-i)*N*B
        for k in a:a[k]<<=L
        for k,c in z.items():
            if not c:continue
            a[k]=a.get(k,0)+(c<<1)+(c<<B)+(c<<(B*N))
            for e in [1,1<<12,1<<18,1<<24]:
                a[k+e]=a.get(k+e,0)+c
        z=a
        layers[i]=None
    total=0
    boundary=False
    for k,c in z.items():
        if not c:continue
        L=-c
        check(L>0 and (L&mask)==0 and L.bit_length()<=B*N*(V+D+1))
        total+=1
        # A nonzero coefficient at u=w=0 gives strictness in the open case.
        if not ((k>>18)&63):
            boundary |= any((L>>(i*N*B))&((1<<B)-1) for i in range(V+D+1))
    check(boundary)
    return total,B

def exceptional():
    vtx=[P({1<<(6*i):1}) for i in range(7)]
    u,v,r,t,y,w,x=vtx
    rawpolys=[]
    for eta in (0,1,-1):
        A,T=raw(vtx,eta)
        p,H=signpoly(A,T)
        rawpolys.append(p)
        if not eta:
            h,mt=split(H,3)
            g=-mt
            check(g==y*((v-1-u)*x-(1+u)*(1+u+y+w+r)-v))
            check(len(h)==65 and min(h.values())>0)
            H0=H
            A0=A
        else:check(H0==H and A0==A)
    p0,p1,pm=rawpolys
    mid=4*p0+p1-pm
    del rawpolys,pm
    for j,p in enumerate((p0,mid,p1)):
        Z=use_hopf(p,h,g)
        sz=len(Z)
        groups,B=packed_sign(Z)
        print('Global l1 exclusion',j,sz,groups,B,flush=True)
        check(groups==5970 and (sz,B)==[(325942,92),(310667,94),(289272,91)][j])

# Row format: orientation ID, four symmetric fluxes, net scale, inverse state.
INTS="""
1 1 3 1 1 6 1 1 4
2 10 1 6 5 115 1 5 15
3 4 1 48 4 20 7 49 440
4 5 3 2 3 51 1 2 10
5 7 1 1 1 16 3 76 76
6 2 1 1 1 7 2 9 12
7 1 1 1 1 2 1 30 20
8 1 1 3 1 6 1 6 2
9 4 3 2 1 17 1 3 51
10 2 1 1 2 12 1 6 3
11 3 2 18 2 40 20 40 351
12 5 1 6 3 18 3 104 156
13 4 2 2 1 18 1 7 7
14 1 2 1 2 4 1 9 12
15 2 1 1 1 7 1 20 15
16 2 1 2 1 19 3 9 11
17 2 2 1 3 10 1 1 3
18 30 3 3 2 30 1 15 15
19 7 2 1 2 18 1 10 6
20 1 1 6 1 17 1 8 4
21 1 1 1 1 18 1 12 4
22 2 1 1 1 24 2 1 4
23 1 2 1 1 6 9 1 9
24 5 35 4 2 55 69 206 618
25 2 1 2 1 20 1 7 4
26 1 7 1 1 11 1 5 5
27 1 2 1 1 8 1 5 10
28 7 2 1 7 32 1 20 20
30 13 1 1 1 25 1 4 12
31 1 1 1 1 16 1 3 5
32 9 1 1 1 14 1 8 4
33 1 1 1 2 16 1 2 2
34 1 1 1 1 6 1 2 4
35 2 1 1 1 10 4 5 4
36 2 1 1 3 8 5 5 2
37 1 1 1 1 40 2 5 1
38 1 1 1 1 8 3 5 1
39 1 2 1 2 5 2 5 8
40 1 1 1 5 24 2 3 2
41 2 1 1 1 15 2 3 3
42 2 1 1 3 15 1 2 1
43 1 1 1 2 15 9 2 8
44 1 1 1 1 39 3 4 1
45 1 1 1 1 11 2 2 1
46 1 1 5 1 14 4 3 6
47 1 8 1 1 320 5 8 1
48 1 1 1 1 40 2 5 1
49 1 1 1 9 13 1 3 2
50 1 1 2 2 15 1 1 4
51 1 2 1 2 9 1 6 4
52 1 6 2 4 12 1 1 12
53 1 1 1 1 42 1 5 1
54 1 1 1 1 8 1 12 1
55 1 1 2 2 6 1 4 5
56 1 1 1 5 24 1 6 4
57 2 1 1 1 15 1 6 6
58 1 1 1 3 28 3 3 2
59 1 1 2 2 7 1 7 14
60 1 1 1 1 51 1 2 1
61 1 1 1 1 22 3 5 1
62 2 1 2 2 12 2 9 14
63 1 3 1 1 16 2 1 4
64 3 2 4 3 15 18 1 1
65 1 1 1 9 16 82 9 3
66 13 1 2 2 80 485 26 194
67 1 3 1 2 9 10 3 3
68 2 2 2 2 19 27 5 9
69 1 1 2 1 11 8 2 7
70 1 1 1 2 13 14 1 1
71 2 2 2 1 16 6 1 6
72 1 1 8 1 10 7 2 4
73 1 16 1 1 21 8 1 2
74 1 3 1 2 30 7 1 2
75 1 1 1 1 7 1 1 3
76 1 1 13 1 15 12 7 7
77 1 6 1 2 6 1 1 2
78 3 1 4 1 17 2 1 1
79 1 1 5 3 12 2 1 5
80 1 8 2 2 15 35 5 8
81 3 3 14 1 22 115 6 3
82 1 2 3 3 12 6 3 14
83 1 10 1 2 26 1 2 8
84 1 6 1 4 40 2 13 3
85 1 4 1 3 18 3 1 15
86 1 2 26 2 57 1 3 262
87 1 3 4 2 9 8 1 1
88 3 2 20 1 15 5 1 1
89 20 2 4 1 30 57 5 10
90 2 1 28 1 16 9 1 2
91 2 2 2 2 13 1 4 4
92 2 2 2 1 11 8 2 7
93 1 1 4 1 14 35 2 5
94 1 1 1 1 9 8 3 4
95 4 1 1 1 24 84 19 19
96 2 8 1 1 21 4 1 3
97 1 14 1 1 65 3 1 9
98 1 1 1 13 10 1 2 4
99 1 1 1 2 13 3 6 2
100 2 1 3 12 17 2 10 5
101 2 1 2 1 7 5 4 4
102 1 1 9 1 8 1 2 9
103 2 3 2 3 7 1 2 3
104 1 1 1 4 13 1 4 4
105 1 5 1 1 6 1 1 12
106 4 3 1 39 26 2 19 4
107 1 1 1 1 7 1 4 12
108 9 1 1 1 20 1 6 2
109 1 1 5 1 16 1 3 1
110 1 3 5 6 12 2 1 8
111 1 1 2 16 6 1 16 16
112 1 1 2 2 19 2 115 2
113 3 2 2 2 18 1 15 15
114 1 1 1 3 18 6 6 5
115 2 1 1 2 4 1 16 7
116 1 6 1 1 44 1 15 1
117 4 1 5 2 18 3 59 3
118 2 2 15 1 16 110 5 11
119 4 5 42 2 34 84 1 4
120 3 1 1 1 12 9 1 7
121 3 1 10 1 12 44 1 44
122 1 1 5 1 12 1 2 9
123 2 1 1 2 11 1 8 1
124 1 1 1 4 23 1 5 6
125 1 1 1 7 20 1 4 1
126 1 1 1 1 12 2 2 1
127 1 1 1 1 12 1 2 18
129 3 3 12 2 132 7 14 163
130 1 1 7 1 24 1 2 9
131 1 1 3 2 11 2 7 4
132 2 1 1 2 9 1 3 3
133 14 1 2 2 36 39 64 96
134 2 1 1 4 9 7 5 4
135 1 2 1 2 6 3 3 1
136 2 2 2 1 16 2 5 1
137 1 1 9 1 18 1 2 4
138 1 1 1 1 14 4 6 1
139 2 2 1 1 8 1 2 1
140 1 1 1 1 3 6 15 4
141 2 1 1 1 15 6 3 2
142 7 1 1 1 9 2 4 1
143 4 1 1 1 12 9 3 1
144 2 1 2 1 10 6 11 4
145 5 1 1 1 24 11 7 1
146 10 1 1 1 13 2 1 1
147 1 1 1 1 7 1 3 1
148 1 15 1 1 16 4 2 1
149 2 5 1 2 8 3 4 3
150 6 1 1 1 12 2 3 1
151 2 1 1 6 19 1 5 13 1
152 1 2 1 2 10 1 1 4 1
153 18 1 1 2 24 2 115 36 12
154 8 1 1 1 10 1 14 14 2
155 1 16 1 1 11 1 13 39 13
156 1 1 1 1 10 1 31 8 4
157 1 1 1 1 108 162 1 27 54
158 1 2 1 1 8 4 1 6 1
159 1 1 1 1 32 13 1 2 1
160 1 18 2 3 30 2 15 60 15
161 3 2 1 1 224 80 1 40 40
162 2 3 1 1 22 1 4 8 1
163 6 1 1 2 9 1 4 6 1
164 3 3 1 1 13 1 4 7 1
165 10 1 1 3 16 1 5 35 1
167 14 1 1 1 20 1 25 6 2
168 2 1 1 1 9 1 18 6 6
169 18 1 1 1 16 1 6 4 1
170 3 1 1 3 12 1 1 2 2
171 1 1 1 4 26 1 2 4 4
172 1 1 12 1 16 1 2 14 8
173 1 1 3 4 18 4 1 2 2
174 1 2 2 2 16 2 1 2 7
175 1 1 2 6 23 2 1 12 8
176 1 2 30 2 18 4 4 531 64
177 1 2 1 2 10 1 4 4 16
178 1 2 3 3 20 1 1 7 18
179 1 9 4 3 50 1 12 6 498
180 1 45 5 2 46 7659 30636 7659 535879
181 1 2 2 1 22 4 12 2 33
182 1 2 3 3 138 33 99 231 3062
183 1 4 1 2 120 61 61 1 61
184 1 8 1 2 1440 19855 3971 5 3971
185 1 1 1 6 10 2 12 1 6
186 1 1 1 3 20 3 3 3 7
187 1 1 1 10 27 1 4 2 6
188 2 1 4 2 20 2 3 1 6
189 1 1 1 1 10 2 9 1 17
190 1 1 1 1 75 54 108 1 27
191 1 1 1 4 15 2 6 4 9
192 1 2 2 1 28 1 1 1 7
193 1 2 4 3 8 2 3 3 18
194 1 1 1 6 14 1 2 1 6
195 1 1 1 2 9 1 2 1 4
196 1 1 1 2 10 1 26 2 1
197 1 2 1 2 128 52 52 1 52
198 2 2 1 2 12 6 5 1 12
199 1 1 1 10 30 1 1 5 5
200 1 2 26 2 18 1 8 32 40
202 1 1 1 14 20 1 16 1 10
203 1 1 12 1 19 1 12 1 6
204 1 2 2 2 19 1 29 1 7
205 1 2 2 1 92 24 168 1 24
206 1 2 1 11 42 18 61 6 54
207 1 4 5 2 44 1 7 1 11
208 1 1 7 1 7 1 9 3 45
209 1 1 1 6 14 2 16 1 10
210 1 1 1 2 9 1 10 1 10
211 1 1 1 1 21 1 17 1 3
212 1 1 1 1 96 35 98 1 70
213 1 1 2 6 28 3 15 6 38
214 1 1 1 1 16 3 5 7 5
215 2 3 1 1 22 1 3 3 3
216 2 1 2 3 16 1 1 8 4
217 2 1 1 1 18 1 2 8 2
218 1 1 1 1 13 1 4 3 2
219 1 1 3 1 14 1 3 6 3
220 1 5 6 3 15 1 65 3 3
221 1 1 1 1 12 2 1 42 2
223 12 2 2 5 32 1 6 78 3
224 10 1 1 1 34 1 2 7 2
225 1 1 1 1 11 1 1 6 2
226 5 1 1 1 18 1 1 7 2
227 1 1 1 1 26 24 6 421 18
228 1 4 1 1 10 4 5 80 16
229 1 1 1 1 10 2 1 32 6
230 1 3 1 1 12 2 1 233 4
231 2 1 1 2 12 2 1 6 21
232 1 1 2 2 9 1 1 7 5
233 1 1 6 1 8 4 4 8 29
234 1 1 8 1 21 1 1 82 2
235 4 2 1 1 13 1 1 7 15
236 3 1 2 1 65 52 13 964 26
237 1 1 20 2 33 15 5 1 5
238 2 1 2 14 40 9 3 2 3
239 2 3 18 1 42 66 2 1 10
240 1 3 10 3 114 8107 64856 96 32428
241 1 1 6 1 10 7 1 1 23
242 1 1 15 3 24 1 4 2 36
243 1 10 1 1 11 26 13 5 39
244 1 7 1 1 16 4 1 4 1
245 1 1 20 2 72 1 6 4 10
246 1 1 1 1 9 3 1 4 2
247 2 1 4 2 56 45 5 1 1
248 3 2 2 2 13 5 1 2 3
"""

# After the same template, append axis, second index, two center numerators
# (denominator 2^176) and the sign of the quintic. Each radius is 2^-174.
BAUTIN="""
1 1 1 2 3 9 4 5 15 0 6 228248746778630276790603828050630730140441089194962789 183793467445274119497037622009611502543496256784836234 -1
2 1 1 10 1 16 1 9 12 0 0 52401377322264818919991337540991019935637733894639684 338173837939103835859771412138717434669031113558431940 -1
3 1 1 14 1 42 1 13 30 0 0 43306180783337035156709264614136074376714190368631539 1138561779668173156088143486502097303577438926758905738 -1
4 3 2 5 4 39 3 9 20 0 6 273021811433915798629960359537975943816403471010383088 786125387669747644578392268936327872267430861160749696 -1
5 2 3 3 2 24 1 5 20 0 0 53696503670734889506025432418373534271032074099405807 550046131427209174432190159211546923963041602987019377 -1
6 3 4 45 3 72 151 906 16470 0 6 29943142109426527253397467679522235365411127602664982322 190518880343124736734379518218252970714944947837101744184 -1
7 2 1 2 2 8 7 28 3 0 4 109267700675733103239174891889340193232968114332620333 394545577544766316316891021518703004177723582922292512 -1
8 1 1 26 1 12 3 26 26 0 6 459986673141586355889531304275601229297129689703391553 4198058754207187674450171154836774742537737475341446537 -1
9 1 2 16 1 40 192 9847 39388 0 6 16531775189956832376541279515271869486876187350195827086 211767628806771268336346108119164065852436712212293317527 -1
10 1 9 1 1 23 272 45075 816 0 6 22900811334565793503054509327649868049601828064349087463 299981189909613676743554631497818195831745724876722160954 -1
11 2 4 4 3 35 3 9 40 0 6 71806471138567725708382068770001533186385578002763933 127960435813089598761320298357906685474145895135570328 -1
12 1 4 2 1 20 1 4 117 0 0 70746091512864992573995268793182489894279141454754427 332978152186202993501343945767695127333249124794855357 -1
13 1 1 3 1 20 1 5 4 0 6 18891896964022237464329563012885867879237262728869295 31578906578565881792822758164860253072316956289965566 -1
14 2 2 2 15 17 8 43 56 0 6 453824994943103145824382113468444286201095526729545497 1567318830608816414174284153063607817957042536503883337 -1
15 4 6 2 4 55 1 18 6 0 6 42013759779321662130553575608292848743199980578093541 98484290989453006471080364100349486398051789262566284 -1
16 8 4 4 1 30 86 215 3430 0 6 13821101176520364880208311231911415146106233721197436412 36025888051055781282819649901571330184296175432896999274 -1
17 2 1 4 5 16 2 3 6 0 4 35819943485717845035057263374891192541134151220390141 808413071980150777450822645726626114669685228599434340 -1
18 26 1 2 2 32 1 10 30 0 6 150690438629061242865329561610409172501407969055573513 1582580450705524333470081868975101044862012167237588716 -1
19 12 1 1 1 21 2 4 75 0 6 198254404269939050084099884728993669715454934566201861 397081002379712087546509425970544718693309745104491398 -1
20 2 2 1 2 18 2 18 9 0 6 66972049841345511320854383762959836046120656580798018 302005534356009499448231897924390508037633779199989132 -1
21 2 2 3 1 36 1 12 4 0 6 52825191517345378851039621334631660568077463591622433 516087177654299830504405757646126412280112026940259556 -1
22 1 1 1 6 36 10 6 105 0 0 1056074433556773879879756629417216818195889055896432413 218960074393240402888212505347468996075976017742048292 -1
23 1 1 15 1 40 54 4 27 0 1 1863952076600933844174421009369619771264939319249919697 924952414308617594099884547127451726649149117096019892 -1
24 1 1 1 1 9 2 7 14 0 0 175552212035791871181399189107477049617041952059370705 340028542909885188329178639381692461699355975181883191 -1
25 12 32 128 1 512 4 256 128 2 5 893512745544304879932789510255507074968593657086403301 444990954515800934967615666654739008688557628796743109 -1
26 1 1 1 4 9 1 3 6 0 6 37458261232334138903204023914402057372735103553335760 70410443164477407181181692264130230105517935159892155 -1
27 4 2 1 2 100 1476 1640 464955 0 6 244279439747714489420156084527073851903056476876925455824 271529222436324569784224505601342392508751985861192655276 -1
28 15 1 1 1 48 1 4 2 0 6 79866290229598027574935183041264843177906918587444747 238636293368395479680040808266143441871661156218802993 -1
30 8 2 1 4 4096 128 256 4 2 5 912398141683438017459445188257518469035050971885024363 525534842532319969737498375498544543588641105484683263 -1
31 2 3 9 1 65 4 78 13 0 6 76896585760953541102416806687783440429095304582403645 256759095068615796714090872939358598897634233296818559 -1
32 2 2 16 1 75 1 31 62 0 6 160364046804035098558078221703901141950893711972676455 7209803309593558851083331571199735940099205750093220327 -1
33 2 24 32 48 2048 256 2 1024 0 6 26793568741784284063406511239547053721863744155699595463 1579393546896752602708581309797184270773660520671354375 -1
34 256 1024 192 3 4096 96 64 4096 0 6 4966896287769001857773832291353685305524730105003503879 9938130230775209633050480468829926188566165060690664143 -1
35 5 4 2 2 40 27 63 8 0 6 2566181140531462283201481413477767918482866985261674899 5680828582264238456585198773203418439422680873482756991 -1
36 2 2 1 1 6 3 3 16 0 4 561217755680812548642708490622990266131197903956351597 780873227532499877650788520992636744529055766092091641 -1
37 48 256 1 16 65536 32 256 16 2 5 825033248049603314836169466422011984502657390309985167395 14620757016476492916943130163965165170914861560102838937 -1
38 10 1 1 1 15 7 88 4 0 4 2653260187457339143767716546797846194900776750834797772 2326639082596856795934693504006342498454667576618476706 -1
39 3 1 1 5 6 4 165 4 0 6 283322352722999775259668520307757914324319611718173302 2867313206357999163648715546720444502275748459902220989 -1
40 6 1 384 12 1536 8 2 384 0 6 6467717459020673166995320208402231835165698513995262057 2998640439412285939348651245235608193244696591764571580 -1
41 768 8 8 8 1024 4096 128 1024 0 6 2933500715172729156449323397234994241638809468570921030 13127232894500427932948497726456198127854893847505319289 -1
42 1 4 1 6 90 32 30 5 0 6 3271462526224650604468053271528212774379574951751020527 1452065070082834301422484840477253760979263060322817213 -1
43 1 1 1 1 6 1 2 4 0 4 486432872567732979021834146307152276535235007411349324 1043069580944626094228862596878954864248171362209865664 -1
44 16 2 1 2 6144 512 32 2 0 6 416143944944066427890954138382214379404981071377894465674 10341901715555754985220157425511179755543456399868426690 -1
45 6 1 1 1 12 2 36 3 0 6 170038265278244581607752516434596121011478391578387262 2850046445091937924862989374750412805273671208674254280 -1
46 3 2 1 1 14 2 9 6 0 4 2489901468457667690180945258828962412728870892666306643 3835465405773218017073837611463044913129611061017351352 -1
48 2 4 32 2 12288 4096 2 4 0 6 13088613269897579193280107838707025199193686080277982 745990384421261313320040988150947160521638170217508095 1
49 4 8 64 32 2048 24 1024 256 1 5 943925109485731259970925169858578327171525926961125807 4686922974533661039916801732974895496834117755264631268 -1
50 32 256 8 16 1024 16 1 32 0 6 27435725891471051937832688799267671575306655931228497 141682212693356590904562294455031876462411412973150761 -1
51 7 1 2 1 22 1 24 2 0 6 92767193158612863023353225414439218030090284282900961 2121151574982581294701238671666134097321725577263822041 -1
52 2 1 1 1 5 1 7 7 0 0 290185157994678744479052214863264403113679370746375234 69663632490034423312664574017141334322753732854149920 -1
53 8 256 12 16 4096 8 8 8 0 6 20608586476734928611300217818157678943000118328839020 1346359753280447396437442407011215614523031771896009846 -1
54 9 2 1 1 48 7 24 24 0 0 795349163829536706159170121559489236728120113406633616 734480233632776088041140237821986108887125642786853981 -1
55 3 2 2 1 21 5 16 4 0 6 237762436092439098607803826566135155324798668935091928 351825649829459662096498143290143024379457827305643048 -1
56 96 3 1 8 2048 24 48 2048 0 6 36356232759928850050810708664736376030628369016020272467 37386134360004240309485598802389752764029746296839829078 -1
57 256 4 3 4 65536 6 256 1024 0 6 59866527324099317248301239350863169654208841167291242319462 1173880125483658663769036951962097979495974657344144225654 -1
58 1 1 1 1 54 5 6 2 0 6 422177314008017575508062317617428333432935620094718148 437087947955005469398972272506593532006239641184466958 -1
59 1 1 1 1 6 1 8 16 0 1 678238743374314391847598471723309190425281991357445945 1767758156104987060020273719877676240547690697868247 -1
60 96 4 12 64 98304 96 192 128 1 5 749352977913246541659796224100749334324663653191839374376 2035954283374201631909626843942812676962537419665763826 -1
61 13 1 1 1 45 23 87 23 0 4 9855226678965579041012815185123429866814233032961444145 12384873523225753873357012517809561673575811382824782734 -1
62 1 1 1 1 25 4 14 1 0 2 302287176979835578339628525769417280154258999482627568 540594208256446874910216096649341027331232192811419746 -1
63 5 1 3 1 20 8 3 6 0 6 1705160244313496338027545972354448796977123252891013733 536729967052653622878882307781779279155427433438857850 -1
64 1 3 3 4 20 10 2 3 0 6 2570127377789197497924187048496641148298046035079561100 311590044386332949865666293581224264657704719536054838 -1
65 1 1 4 1 18 8 3 4 0 0 1449674177262089444032483878686116260811243169682273691 255073373696970285254688375801298346154760574243015594 -1
66 1 1 4 3 46 6 1 1 1 0 51082407798295510118025334383422067072219531566345352 666263493935933089825240327909444849169126841772237923 -1
67 1 1 22 1 12 20 2 15 0 4 574000384970938123211844270698333616604285554214504227 2145284078760216839929983311821804126755152928613965450 -1
68 1 1 1 1 24 23 6 2 0 6 38707539295598848277002739497839699821358302723403935 26457844709751778952175289636048653997736216534901179 -1
69 8 4 1024 24 768 128 2 256 2 4 300832692658509205209328275162348101202199616776276570 74984570674827474121585990892442076939655693001186428636 -1
70 1 1 1 1 80 78 32 13 0 6 4186976547311431053275160050136991368409819879864317772 1793020218987231884749408075708683368612200903802327849 -1
71 3 384 4 48 131072 32 4 1024 0 6 411022463836707291068906486828939990475737033486104411 408443903311184179820528366514623267678888134040477025 -1
72 4 96 512 4 128 64 2048 768 1 5 10401902456285990539752435946719263188003477918226400278 148509036158251055673962931224715458332777016809654732700 -1
73 1 14 1 1 216 13 6 3 0 6 9256152768435362012784163605689960828793116188481023749 1148273408815682057226950857634765868257568828283905317 -1
74 2 64 2 8 2048 8 1536 256 0 6 2551723439308834051170881554115414854651919889241456500104 502015858082283790970669587624194087034237098682537294258 -1
75 1 4 1 4 19 5 5 376 0 6 1508105156281825172354003663805308883190870274329692512 1438573089920720933715532181899967130375479947157097338 -1
76 1 1 10 2 27 40 1 40 0 4 127114453792143014959978008750010843257892707614542000 7149158764605540913131976689499965308850427071943106696 1
77 11 2 2 1 42 19 84 19 0 4 560227755721163583571650448469589328868655253723241772 9252769493752326820864039486904435452264706119331507132 -1
78 1 2 8 2 20 1 1 20 0 6 162487609100186345774685407174043722517470593645353744 161491408202152925997980702090175486227250417729069888 -1
79 256 12 512 2 24576 16 16 4096 0 6 725787206288048538033920780330240071761826206703569789 882529979330788348294507738729742114359165728715293536656 -1
80 1 1 2 1 5 13 4 13 0 6 25008602280640304354907637929012141750488862560574464053 1352695734406691328108847683052263366688663952934406757 -1
81 1 1 11 1 10 7 2 5 0 1 1509138051539618850510792799153082999096012433064692110 367123379965170730275151962022698495418170726518625754 -1
82 1 1 5 1 14 1 10 10 0 0 45379490445701336639962673700958495665200708244140487 4168972365420853477859318972072036666699344803410205 -1
83 64 128 2 8 1024 3072 192 512 0 6 960595928974294033771516215720604437276608649298381967 214929384911886353820525417566117410965629799918712203635 -1
84 1 4 1 2 40 5 9 18 1 4 2334074174895874507323280492288086177580365439025461749 4523874390064414524353015131994045436922471672493429882 1
85 1 2 2 1 45 1 8 40 0 0 36972472835476014632880957788613359476132798327147150 69297225852261611467003415101664649769826552412836649 -1
86 1 3 1 1 16 1 2 4 1 2 76173598640855934774337410324603549580318215468720999 705351593912778128089598815919459364138541843251167996 -1
87 1 1 2 2 4 12 1 4 0 4 341272143805222147567119812765406384210405687118887197 573024809947077092443468336192394125150448487927046914 -1
88 1 2 6 1 10 5 1 5 0 0 786628260441919893586366924414035959434161379949699169 214997758980416717226442591394158210869372222312608605 -1
89 1 1 15 1 14 22 8 11 1 0 345845817277595323473297193232581491392780817188475424 662014184731871703243456841856863110713884743514580141 -1
90 6 1 21 3 33 14013 364 1092 2 2 22202941850456028229704551846566415392441971557377909560 63963564235556645760212957473159434630014179675748993993 -1
91 1 1 30 2 20 2 7 4 0 4 20620379368241012296906477630189824075849358454255474 4363242876740039498136004317370030551231634957587725888 -1
92 3 1 3 21 42 272 57 171 0 6 34769322059799222551144368576936901675312340266039302403 6325847295938858858841682437693593660963345035189558579 -1
93 1 2 2 1 36 34 1 6 0 6 1728808386854645925068514453934172829089866730015329865 75724321119251133605441346819047619622271874432949104 -1
94 6 32 1024 16 512 8 768 256 1 4 191562512475904072270957280113214135168695455644373313 79580604209008704566937592488569248862841694621114263559 -1
95 2 2 2 1 40 946 602 1991 0 6 557932535163715718260528496390243550284046475559955064277 243656036780027495667128132666059205898968592521372911822 -1
96 8 1024 16 8 65536 256 2 16 1 5 36881382494344812993164397968363656723958127487020693092 174172111512452388193565701254622613705971590045998917013 -1
97 1 20 1 1 80 39 13 27 0 6 11948582838938689376861169820204416075075849078766359771 2175336269389705172850397807639398498292220254284625960 -1
98 1 3 2 3 9 1 3 1 0 6 80537783209111355634278612062121203968729397590829086 270664819333502074295102270140333593362308928384970438 -1
99 3 2 39 1 38 10 5 2 0 4 17710464869046285121372439156145449927879480499004049 7407543609865300240412145457778670882386218531113736384 -1
100 3 2 6 2 21 7 21 6 1 3 977760693407837636149516340113587136217581707908455293 896667215440852549729522627218177585583682915239597790 -1
101 4 25 1 5 63 230 230 83 0 6 6070433150203188064749828227861774895551154936506295382 18058684701034430781781076900845382212744287353325019618 -1
102 2 2 2 1 6 1 1 1 0 1 24845144222587466316835754558406727201946686250288232 38555636841615506597899776134143456692414660376371279 -1
103 3 1 65 2 24 465 910 546 0 6 36671595850219896260972486842069149878912719299006673224 62279255363103359725427061002212753284236691331677385232 -1
104 2 64 2 256 4096 4 512 6 2 5 540508253965861135177082139409789887219407492319026576 8184800548956544226337889930458025061919036168149136252 -1
105 1 8 1 1 8 5 4 36 0 6 398102356758473374636800705467927268752100156868828859 279881528950339830602689790146719109507226326247809663 -1
106 1 6 4 36 39 1 42 42 0 6 100623916341762824708414238142691265103965968053706327 4518709170587308208007939672097592782733785324020366786 -1
107 64 128 6 2 1536 512 6 96 0 6 449857133005153968428312149764217491826447477451208973 92764543018963817467290789007728957157056637359317913 -1
108 6 5 1 2 28 5 27 10 0 6 157948659074002126728143386313319545546825772261233794 339523142007218191274336976824268981684370797066542710 -1
109 1 9 1 1 20 16 21 21 0 6 1438745119984587519512601878745924882112777282087977899 1322758701324734210644041978269228006744111142066328321 -1
110 1 1 2 1 7 2 1 6 0 4 82261998725121887699038404221501042447018804271472199 401916300850264676944058172544079416025254086168213203 -1
111 5 2 30 4 88 10 61 30 0 6 3151006497351969538416332884870676226363865794642295453 45368219011488942118664835675871135433583937754669467999 -1
112 1 4 2 2 95 1 135 2 0 6 155242317835416766014024034644959142653277035115964748 22533679963527698757885237934402889286483166530924519558 -1
113 3 39 1 3 108 2 510 5 0 6 28743764102677189721345109447130438472368693240384049 335524853918362539753203882391095826634466256497191615 -1
114 3 4 4 1 51 13 9 9 0 6 166089370713619658085939861228679652561857498417506434 53807417693501749746741607312381992664721879683740665 -1
115 2 1 12 2 14 31 155 448 0 6 6570590029794526311481813053351307166011874526844520879 38693120675085037436224184079691418668312219733427921497 -1
116 2 1 2 3 32 8 35 10 0 6 1112929872429799751992012860539105843808514512399099864 6396529372468804219607419629274225939496164220244299733 -1
117 2 2 4 3 40 21 106 53 0 6 2916765266491212490926202354050815306883000190532688047 15850421544024421281691387594913321993992349667048397401 -1
118 1 1 2 3 23 34 3 8 0 3 1190833357541614500537356805580446663452655540110787543 8480985632221035488565045898969738334207543248635440 -1
119 4 2 25 2 64 19 1 19 0 1 5796054437679565333530748944704371996629588728799659347 1433824164534948882874604099202053174825398011476485394 -1
120 1 2 3 2 23 11 3 11 0 6 1635870793658754538494355393535286009387778475844638004 408115768057135328625029027854720111220754213243040735 -1
121 1 1 8 1 14 31 1 4 0 3 536861693630644322213431600340378432209174721835112566 14247258513956456048257567924230512054380867117582647 -1
122 2 24 384 2 128 4 1 48 2 5 9763729335834241982654275798664474416506976140737874 25628282584305867671407264218524968157154449358368258 -1
123 2 2 64 768 512 128 32 1024 2 5 26010057500852721514523727161506532765968645547805463214 346000558848553040766786678754732486585184869500406263 -1
124 7 1 1 1 19 4 2 15 0 0 19301647096219790007561413829305255000450939372019110 251502361977983985799497056296214271185594013484933047 -1
125 48 2 128 768 512 12 6 768 2 5 14962704798477372109121359358575887155602529334390720577 856451330052324049571858269641248015133184174271944130 -1
126 4 4 192 64 128 16 1024 4 1 5 217764749140347554938704542133299578736740116225482707 90920008712729668127022488667986872186424240870675988 -1
127 20 1 1 1 42 1 1 9 0 6 23064192141768131330632256519392039629366496873019718 87550260286449741050804281405872039276017459868073172 -1
129 1 6 1 1 18 1 2 2 0 3 381097479077222307696980735916439062839871172135805 2981084496371302661330985444833330620159998096631827 -1
130 7 1 2 2 28 1 1 9 1 2 67840935294594554738222131012364591306560351080783919 609523636935614356082927968769381145175104487854648193 -1
131 2 4 16 8 2048 32 2048 128 1 5 123670962719254562091126103602292737881907996638041140 703986908194611980829869186713536225602565953100380838 -1
132 1 2 2 3 12 1 2 2 0 6 55831543804714113352543942503189570136938926337138607 601046991028596490741451386336139608958984751614762580 -1
133 1 16 1 2 9 1 2 1 1 0 412417455652898314762549825128150267347321624804750293 179488603174891791898148433845661924198782237975512242 -1
134 1 2 2 4 9 4 12 3 0 0 682230842480769055297272508930935128533412383210781923 155737623114912218952400810631282228528995376580404866 -1
135 1 1 1 7 10 6 9 1 0 4 1911411479215183281764668629359703267792994468612820 6173555872055404733387840269353078432572867065807181227 -1
136 1 1 1 14 30 22 3 2 0 4 343528621111189593113048207155150278942899964432848223 7534625837363146458539446972920701872885619722644142867 -1
137 4 1 1 3 22 1230 615 119 0 6 53413242241342992683826524807077879663567436710543623021 155054778156928265013757449093372263132318445084752329042 -1
138 1 1 1 1 36 5 15 2 0 6 478705467473746814339652094051625337732296004941798633 1549579554733724088356871135626025264253425017822283777 -1
139 2 1 1 6 26 8 251 8 0 6 761894373964311735553120734928709108751168123045413588 18743709647019928997808142641819509401283596032349184437 -1
140 1 1 1 8 6 2 3 1 0 6 99424042808307384540105172287619734173272846380614661 1015355938590872458905260448946016619666186240235421370 -1
141 4 4 8 16 3072 1024 32 4 0 6 4154757708204676499417461863487001909761736041071654 8761268952440622991854823898560819130964455166564405475 -1
142 1 1 2 2 16 3 4 4 0 0 530041297464059137853254993230645187033970852027419129 173318417658536533026534957431205944952518455503366001 1
143 39 1 3 2 18 60 418 15 0 6 8195604175520819947016163021451139398844286493797233150 16784478795347963756883198240537354738628723010007668696 -1
144 3 11 2 1 35 3 19 3 0 6 1648856854388504629247223182426796011339368648586211792 500510260632653682502408582091848394516171004786908064 -1
145 16 8 3 3 262144 1 1024 16 2 5 27557548475087533244012798771018632599371643576890558 16541818768312304403302495751769602594382628854763118 -1
146 2 1 1 1 50 3 3 1 0 6 162788028407361019128440443510265540891947006162096425 1083598939688372829961048647058178839369688488723756666 -1
147 8 1 1 1 42 52 2361 182 0 6 4990083583405953421678920587804474708995061475135820593 142293963735418166986605012482117888097563308930924534320 -1
148 1 16 2 2 36 9 6 1 0 6 863566954069569582075407828642012684850818930554558728 566142078570010953356778807626682195062335028430951741 -1
149 1 2 11 2 16 80 80 11 0 0 6820970418541127201457860282289837150529771833145010577 143523542235084986054682718485320932668309810339478768 -1
150 9 1 1 2 16 4 40 1 0 6 412065451088155909058991395644442301081214030584410711 1940677672256481546019677681854603793437327427659039525 -1
151 3 64 12 3 1024 1 1536 3072 2 1 5 57181616007805212502742533860472723909533147099263375 41784697015653686454008948145631045404407187185818113 1
152 1 1 2 4 42 1 3 3 6 0 6 20540731223335711657010617486837935096708289221314405 50981036852642763657310087554814885387263755454444211 -1
153 4 4 4 1 512 3 2 384 48 1 5 1354084947717372917727561224698778915830072429561049976234 934536650180817335471360218572369419052779116126969634 -1
154 11 2 2 2 40 4 11 550 1 0 6 627648375541012865579269692974978263985666641228802712 1725979644091426083552941875649944116822791083731840147 -1
155 1 1 2 1 15 2 16 7 2 0 6 95730624500621376623971813073470145625304175471336156 476158711751299019855063701179698489042355028113600613 -1
156 1 1 1 1 63 5 65 13 13 0 6 168309463812647392655153195937521972703680132587498440 1553393242427424243021864403604676451594884259453394734 -1
157 3 8 6 3 65536 64 128 2 12 1 5 1960453353538404882702032079193467952647708935310321 21779189852836124612845146860306356932149413728040864791 1
158 2 1 2 12 60 58 3 58 116 0 4 1714782313868705330114877810427787005559831139362046010 22796348350043684927471766704932653198572950346043071353 -1
159 1 1 13 1 50 33810 426 5635 22540 0 6 2674188259629187079468371976002960237083112290404868562256 26073082903920607843474056460520975901286630506884427917 -1
160 1 1 1 1 18 4 10 17 2 0 0 356424596577206207860634782192109302338017248745811365 1125339328752827871490945864361377128763166361368959891 -1
161 24 4 4 4 131072 1024 8 256 64 1 5 34648709030530205751271424497316403718448778024276528 20065176844058178608742778898790085872692463751317893492 -1
162 1 2 128 2 512 64 1024 2 2 0 6 96227463397277341811177252552746409646495854416162037 3796402468011185663715487302804615499213372721658196289 -1
163 2 1 1 1 9 1 4 4 1 0 6 73093818456549225004923305803901718488073847000875168 244408806839623082065797066421763506977073184292171738 -1
164 8 32 3 384 2048 12 32 2048 64 0 6 2071063436945683244944088659016553887379901929000759361 7924976487482971447352743869328032168067948565959343981 1
165 8 1 4 1 30 2 15 10 5 0 6 184586566089491677514057170495552333687311230549431978 1353734861270383743336932985608589252622842532208569253 -1
167 32 48 8 16 131072 24 64 512 16 1 5 254576255185861992535984987193488273635036613707181544 82112893476534311821823840495739001633552147711507378 -1
168 1 13 1 1 84 3 15 17 6 0 0 407251878551715632547907178769621582479524391574420651 4361156490176619440379468221419089570825954806845746347 -1
169 4 1 1 2 90 116 580 56141 928 0 6 33808733594020471094415434053456071670529781637434883299 148972926081780094742817327348644204427384326450838269944 -1
170 1 14 1 1 18 848 33 2544 848 0 6 81127775321866384418861401315752023921884556329022522598 3261831257814621750994297217784490877351751439934284271 -1
171 192 2 256 16 12288 4 2 2048 8 2 6 2175527256633371007945031282750082546123063463201890889 608621365793159546029221118304654616445799814663017806 1
172 1 1 9 1 30 14 19 190 133 0 6 2328687402776326414137917107082274931162039871946246852 1582306616308511284602308701920142651982578333642029886 -1
173 5 1 1 1 8 6 23 6 36 0 6 321448290397052181573497227175126424496533385687213696 243361969740951465256722453326687329152853613187609087 -1
174 3 2 16 8 128 4 3 2 3072 1 5 501631836198597712260703654180078968451913901168265605 601989818097190502767713281843032368710889131496325270 1
175 4 2 512 4 8192 2 64 32 4 1 5 43701074979453416565768112265093736053647131105963337 160255995941084754043156802694926302079835452440048157 -1
176 4 4 48 2 4096 2 512 3072 512 1 5 1163781641845615836671604512449539674556912335276041428 1433443646090178908143937931266150689263022034578328136 -1
177 2 4 1 1 14 5 1 10 10 0 0 802849035324412006082900650633564229508624742230200210 19522320373875453404104886914761507721551470285846913 -1
178 5 3 30 2 105 23 23 138 10034 0 7 10427647666191514340016512786345791744034331520167311644 35000625972749440244644890895169374597124105126621793454 -1
179 1 6 1 1 54 1 12 3 36 0 0 306782912764117653017696258076520554200748099187692889 597441937098894028017121096504952611491433553845671 -1
180 1 15 1 4 45 1 9 1 69 0 0 177027645452520909505535144414550368682586725007906202 749698161875070146110755998311496672571342911836929 -1
181 1 3 1 1 16 22 162 9 117 0 6 902908614435704221920881767180457913328693765278723122 3361195742812168018433038716458164557174387788724326927 -1
182 1 4 2 2 32 2 11 2 33 0 6 92730573368073907306426341224920165899241046077130374 431828609497631606410578845560828384866042075902009407 -1
183 16 16 96 2 32768 16 64 128 128 2 5 6155507256258807126525185852539843077690978803032345 4528902438279601264654840847309884949745116758081222789 1
185 1 1 1 7 50 3 3 5 15 0 6 309802901370051940009999344690136698026294990839155625 300402026596611805879211224415742015840550311648981357 -1
186 1 1 1 1 9 4 6 3 12 0 8 77783188598536439287925693946184774162030728781139992 352833359741293880631294564784355751993247294353787794 1
187 12 12 2 128 49152 8 1 16 2 2 5 13600934134053126844695331437000118135217994487743518 1066702599270259504397078421791467198652146767242569019 -1
188 6 4 4 16 65536 4 3 768 8 3 5 82025545028894644987853144675114240759796141502404457890 309888665249345080817140617065056036608340152922300130 -1
189 3 1 1 1 13 70 11472 7 21 0 6 6293628711344978074240571310106248204897953910957538535 145500296047678549585753802649363144471257506810287886348 -1
190 3 6 2 4 65536 1024 1024 4 128 2 5 220667522439335720274590626430477976221626348128309408 933038587447385463430776161312837309576190295320378263115 1
191 1 2 1 1 24 10 10 10 53 0 6 1063317636094004443352149231673235016516233036146614185 1036769097540384916884542917368336725640293288599849520 -1
192 25 2 2 5 66 47 140 35 175 0 0 11286414040546808321904535617157298318748496962162749084 1578597837643961947049952286746920231776937954614285997 -1
193 4 6 4 1 22 12 24 17 36 0 7 1056225911004515088141898442900505494597412313091377458 1766692611173028942183821026243666946127217089517811555 -1
194 1 3 2 14 54 20 40 60 2097 0 6 10208521523983615505921521568381282942319995086796714846 6110331352499857632177067406256700710808739008632335277 -1
195 2 16 16 4 128 2 6 32 2048 1 5 1724500625085453687425939038912627722458319622930230593 4048310012699230666330241933368125612652892088681380325 -1
196 1 2 12 1 38 4 16 1 8 0 6 462208451115672103163295768695016177825363158619937235 1760352747012841410237502361432534289674024738173749521 -1
197 16 2 3 8 32768 32 8 24 64 2 5 8856039640337537279102838619195950624217138265541972 8236721201180706196344108600806552233894119582648421864 -1
198 14 3 6 2 30 4370 165745 874 2622 0 6 93236908201510119355333709134524930874725230706430065939 661544302483971969398709289029831852720540889084802278545 -1
199 1 2 1 4 60 4 2 10 19 0 6 1153912674885024277485898241088532002237060839222428800 80605618685699684252398089395781861614249989021295459 -1
200 1 1 2 2 19 2 2 6 23 0 2 168968799460453731951845145850577061464898984731254725 471494231287481790788006686280908205808659149486046586 -1
202 256 8 8 32 16384 1 768 48 16 3 6 15432949972981349568162301572502414373123476738816580894 276356677470514306090003370304457243434334774199970552640 -1
203 6 4 4 2 12288 1024 24 192 1536 1 5 30850927023119131996997815741582664582245162425236814608 16740986055603595593585763448318369161662747629052200188 -1
204 3 1 1 1 20 1 28 1 4 0 7 159562862452746445614935685525285931546397963077673665 80569493763095125523692937598657228453151963703641455 -1
205 2 48 16 8 65536 512 8 16 384 1 5 1113428900010712397706026382591879104393742528972191965101 59807377916347554180743318564658788017832302675465298729 1
206 10 1 1 2 27 2 29 2 20 0 2 170684854316902976020487780231237131154315985445031938 13613798929276681963905206533046596491504277278834913462 -1
207 3 3 1 4 36 4 99 1 4 0 6 94971358519622491849751652291750605729582583462552075 815283007652108761633337104650756025733008175270002214 -1
208 2 2 1 2 10 2 12 1 12 0 0 465148893858853967587068654075746263986643793560957246 31079840367808072990289137391176727236540841903499742 -1
209 1 2 3 5 36 3 16 1 172 0 6 599968166528745963716573370529190803517206822678033134 2400542146199029170183453513145030476268464243214422999 -1
210 1 2 3 2 35 9567 124371 86103 15797849 0 6 1264880904518275724116053936534196459591510446374525103410 12084752874150581176891172824572113253935970033069929189594 -1
211 8 1 1 1 18 4 179 4 32 0 6 38746098509937996724836647631961272851537735472558224 8902018851120220592874417539917097222389020580754765433 -1
212 12 3 2 2 32768 1024 2048 2 768 2 5 523083117500354104386274468451000226282797106509181352 424371015796746417296164990839423305655983396429536471979 -1
213 2 1 1 1 24 63 208 52 312 0 6 2248601116532487671048223650907769194643434850707355527 12604254342587228182667852245312178861804643788224142190 -1
214 2 2 8 1 12 1 1 5 2 0 6 134159488533318724776150178068925716191032232093964424 29928685478552817340404314917755528181516562843543421 -1
215 12 24 12 2 4096 16 192 3 32 0 6 53303314436644790601177159724157080478071840304237260 15432565180991590963693720841571244521152129220009590606 1
216 1 1 1 1 10 2 8 11 14 0 7 1584956737582184197652746206413052363871633131304183133 17463399710572121695846268287233277709536130301521747191 -1
217 96 6 2 1 128 8 8 3 12 0 7 651018543054922057006120372233756970701942327027115436 4135309601365590594174900247163923053218069615005707036 -1
218 25 5 5 1 33 11 44 72 88 0 4 3957192375419652581397254633995855089366927476443409197 9965391884679148194740433456062127546361336239687822710 -1
219 64 128 3 4 64 256 64 1024 3072 0 7 641218371008353418989663392855216588855005426758976013 180308724536610873954210355952856429018016701627356916203 -1
220 1 8 1 1 13 1 4 1 1 0 6 118103316095590178924700276062721783792153517533270120 480364219053108905739147644826537397346924283422867632 -1
221 1 2 1 1 288 17 17 233 17 0 6 225499432405878648271795051949805119540424006365872107 3154146887369135300045051086002248537615017377334755969 -1
223 4 1 1 1 40 1 2 10 1 0 3 50954184536832337547702004079062171854207501047618750 525691743678708645850181410942417742826486693269357907 -1
224 27 3 1 1 78 3 11 7 9 0 6 273539903515279368265756879988114478057770188163936172 1169277009442764108877383002787280736511707985845779266 -1
225 2 2 2 1 30 1 3 8 1 0 7 196341140430240224481067597613717843440767649860402896 3275941918062448937209719764858692814947638296664341414 -1
226 32 4 16 2 2048 256 8 512 4 3 5 2741549846471694639516500442925435221274677777787637436 19271149150503147715702997183138214338403524782353700768 -1
227 55 2 1 6 135 2608 1304 166455 5216 0 6 361835555967588436138015119299144247909422717848611087484 66547557241140072643778244264105731359036108667224002228 -1
228 14 3 4 1 52 375 375 3483 1375 0 6 49668871470127331821810753153608505072428558129580221305 27359022003685068710691068489293924410206107407573325933 -1
229 4 4 4 3 48 5 44 308 132 0 6 5377173950620957650048738817028775335820929157646538610 524864849942038635462730349812242555180341946487959936 -1
230 1 7 2 1 24 1 1 87 3 0 6 161230605451382288269670971752534402087336664097205368 70125495488603261370555152450846183319744396699055612 -1
231 2 2 1 1 19 12 2 435 12 0 7 844865415450478806919775069715455037532492419731597262 7672759830701552959100646616334978601237388839229470855 -1
232 2 22 1 1 44 2 9 9 27 0 8 3688746159113307705018874343370735724528421605068524440 42980749573005672952155237598445945954322855002031255909 -1
233 2 5 2 2 8 1 1 35 7 0 0 267929145403248708862226677660929306622854915016889779 788145220300665359610183263654763796683070468107930 -1
234 2 1 1 2 10 2 1 1542 7 0 6 188363342648114122040076426205752290853405011376908039 97729408301972283489129464056881820500393004552482978 -1
235 2 6 3 1 16 2 6 121 18 0 7 165685748506156596959381228904037639566217498423070225 9812954520363218770243431870358039665594480896247384143 -1
236 4 2 2 1 30 6 12 343 24 0 6 754640988506927059584491088745235213380318648680183089 1088205900120563432924048068984351532596094165172320219 -1
237 3 1 45 1 60 190 190 190 1683 0 6 27072681349715964323296470711673792738241497082915988401 264004855174342153603041265412762857764156597818954613158 -1
238 2 12 1 1 6 7 1 1 3 0 2 314182097652741654367888760882649287895540955011437200 13341739074876956987252611096958156796202904254157540 -1
239 1 5 2 1 20 5 1 2 8 0 2 940625472376579499079223925197177347039995338016539807 847850278770032173879090352711082127100806617170094206 -1
240 1 1 18 1 14 6 6 1 12 1 4 25564642634944482685348762625199944881948542745148433488 10028014908802884079228586618679810278058999564490225262 1
241 8 1 512 4 32 768 96 8 96 3 5 5611693153324730884992495628639011947077169358447667516 18052036620877240306826639558658765425209247527982697498 -1
242 1 2 4 3 26 4 1 2 20 0 6 364506364829139812833942880247370377641769003244467683 16563881261857447715909352037769507543696667433656821 -1
243 1 2 2 2 60 9 2 2 114 0 7 3802287428848569588919924027052396654212422551352239397 548847471875422762935966933054036314862975599445819672 -1
244 1 1 7 1 15 24 5 24 240 0 6 16243631953953015006952456904457130394270672520922425277 3595912381538580718786308284833109948032377427173226544 -1
245 1 1 1 1 114 1 15 2 3 0 7 40333763068113049567178634819238520358363078338110712 142975744452985578368114710090727712649249242095069026 -1
246 2 2 1 1 6 288 35 96 96 0 6 29686981384249084740024291732775208877776565621418954103 3494131369444874756499957011003453627309346293467987336 -1
247 1 2 2 2 18 8 2 1 4 1 2 86966327536264770047935222916231453965786415194345594 775215827642521698709257028283719730632827156436704860 -1
248 6 1024 6 2 192 64 2 24 2 3 4 510510345238927519731320273949709643008426290077318363 86508723802813457851778454977261749587859878204394229618 -1
"""

def records(s):
    out={}
    for line in s.strip().splitlines():
        i,*v=map(int,line.split())
        check(i not in out)
        out[i]=v
    return out

def main():
    import sys
    verbose='--catalog' in sys.argv
    expected={(): (228,48,4824,912,4128,148,147),
              (1,1,1,1):(228,16,1232,228,1040,77,76),
              (1,1,1,2):(60,4,324,60,120,18,18),
              (1,1,2,2):(6,1,37,6,0,0,0)}
    out=[]
    directed=[]
    c=Counter()
    for n in (3,4):
        graphs,count=census(n,directed)
        extra=disconnected(n)
        total=tuple(sum(v for (w,k),v in extra.items() if k==s) for s in ('labeled','disjoint'))
        check(total==((1770,315) if n==3 else (5100,252)))
        print('Disconnected rank three',n,total)
        out+=graphs
        c.update(count)
        c.update((w,'six') for w,U in simple_cycles(n))
    print("Six-cycle orbits",{w:v for (w,k),v in c.items() if k=="six"})
    check(sum(v for (w,k),v in c.items() if k=='trees')==6417)
    for w,row in expected.items():
        check(tuple(c[w,k] for k in ('sets','reps','trees','cycles','six'))==row[:5])
    check_five_cycles(directed)
    check_seven_rates()
    codim3()
    bt(3)
    bt(4)
    table,ways,solved=partition(out)
    waves=records(INTS)
    baut=records(BAUTIN)
    missed={29,166,201}
    duplicates={128,222}
    check(set(waves)==set(table)-missed-duplicates)
    check(set(baut)==set(waves)-{47,184})
    check(graph(table[47][3])=='Z-ZZ ZZ-XZ Y-YZ Y-XZ' and table[47][2]==(1,0,-1,0))
    check(graph(table[184][3])=='WW-ZW WW-XW YW-YZ YZ-XW' and table[184][2]==(-1,0,1,0))
    counts=Counter()
    for i,values in waves.items():
        w=tuple(sorted(table[i][1]))
        counts[w,'hopf']+=1
        L=witness(i,table[i],values,verbose)
        if i not in baut:check(L<0)
    for i,values in ((87,[1,1,2,2,4,12,1,4]),(225,[2,3,4,3,96,1,6,6,2])):
        check(witness(i,table[i],values,verbose)>0)
    for i,v in baut.items():
        sign=bautin(i,table[i],v,verbose)
        counts[tuple(sorted(table[i][1])),sign]+=1
    for w,row in expected.items():
        check(row[5]==counts[w,'hopf']==ways[w,1]+ways[w,2]-solved[w])
        check(row[6]==counts[w,-1]+counts[w,1])
    print('Witness counts by weight and quintic sign',counts,flush=True)
    exceptional()
    print('Trees only')
    print('Open 4676 Hurwitz, 148 Hopf, 147 Bautin. Closed 1498 Hurwitz, 95 Hopf, 94 Bautin.')
    print('Two minimal BT examples and a closed order-three weak focus. 0 failures.')

if __name__=='__main__':
    main()
