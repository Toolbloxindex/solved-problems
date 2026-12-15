#!/usr/bin/env python3
"""Exact finite checks for SWAP matching bounds and approximation ratios. Python 3.10+ on Linux."""
import resource
CAP = 240_000_000
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
cap = min([CAP] + [v for v in (soft, hard) if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
if not __debug__:
    raise RuntimeError("Run without -O")

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb

# A graph code with prescribed vertex classes. Refinement is invariant.
# Sorting the relabeled edges retains the class boundary k.
def canon(k,es,feat):
    adj=[[] for i in range(k)]
    for i,j in es:
        adj[i].append(j)
        adj[j].append(i)
    c=feat
    while True:
        t=[(c[i],tuple(sorted(c[j] for j in v))) for i,v in enumerate(adj)]
        keys=sorted(set(t))
        z=[keys.index(v) for v in t]
        if z==c: break
        c=z
    groups=[[i for i in range(k) if c[i]==j] for j in range(len(keys))]
    return min(tuple(sorted(edges)) for edges in relabs(groups,es))

def relabs(groups,es):
    for p in product(*(permutations(s) for s in groups)):
        r=[0]*sum(map(len,p))
        for i,j in enumerate(sum(p,())):r[j]=i
        yield [(min(r[i],r[j]),max(r[i],r[j])) for i,j in es]


def cases(limit=8):
    graphs={()}
    for k in range(1,limit):
        # Extend each internal graph by every possible last neighborhood.
        graphs={canon(k,es+tuple((i,k-1) for i in range(k-1) if m>>i&1),[0]*k) for es in graphs for m in range(1<<(k-1))}
        assert len(graphs)==(0,1,2,4,11,34,156,1044)[k]
        for es in sorted(graphs):
            deg=[sum(i in e for e in es) for i in range(k)]
            if min(deg)<2:continue
            for b in range(2,limit-1):
                if min(deg)+limit-k<=b:continue
                for l in range(0,limit-k+1):
                    if min(deg)+l<=b:continue
                    if not l and b*k%2==0:continue
                    sets=[t for j in range(1,min(k,b)+1) for t in combinations(range(k),j)]
                    seen=set()
                    # Nondecreasing neighborhood indices let outside vertices
                    # repeat a neighborhood without enumerating their orders.
                    def extend(cols,ct,start):
                        if len(cols)==l:
                            if (k*b+sum(ct))%2==0:return
                            edges=es+tuple((i,k+j) for j,t in enumerate(cols) for i in t)
                            key=canon(k+l,edges,[0]*k+[1]*l)
                            if key not in seen:
                                seen.add(key)
                                yield b,k,l,sum(ct),key
                            return
                        for h in range(start,len(sets)):
                            c=[ct[i]+(i in sets[h]) for i in range(k)]
                            if any(c[i]>=b or deg[i]+c[i]+l-len(cols)-1<=b for i in range(k)):continue
                            yield from extend(cols+[sets[h]],c,h)
                    yield from extend([], [0]*k,0)


def shapes(n,d,m):
    if not d:
        if n==0: yield ()
        return
    for a in range(min(m,n-d+1),0,-1):
        for s in shapes(n-a,d-1,a):yield (a,)+s


def needed(b,k,l,f,es):
    n=k+l
    t=(k*b+f-1)//2
    deg=[sum(i in e for e in es) for i in range(n)]
    for s in shapes(n,b+1,n):
        c=sum(r*(r-1-2*i)//2 for i,r in enumerate(s))
        if sum(min(n-1-z,s[0]-1) for z in deg)<=2*(t+c):continue
        yield s


def tableaux(s):
    if not s:
        yield ()
    for i,r in enumerate(s):
        if i+1==len(s) or s[i+1]<r:
            for t in tableaux(s[:i]+((r-1,) if r>1 else ())+s[i+1:]):
                yield t+((i,r-1),)

def signed_perms(n):
    for p in permutations(range(n)):
        yield p, (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])

@lru_cache(maxsize=5)
def gram(s):
    """Lower triangles of the tabloid Gram form and transposition forms.

    In the packed word a four-bit field holds the row of each entry.
    Column antisymmetrization gives a sparse list of signed words.
    """
    n=sum(s)
    u=tuple(sum(r>j for r in s) for j in range(s[0]))
    sign=1
    if len(u)<len(s):
        s,u,sign=u,s,-1
    cols=list(product(*(tuple(signed_perms(a)) for a in u)))
    rows={}
    basis=[]
    for h,t in enumerate(tableaux(s)):
        words=[]
        for perm in cols:
            v=sum(perm[j][0][i]<<(4*k) for k,(i,j) in enumerate(t))
            a=1
            for _,b in perm:a*=b
            rows.setdefault(v,[]).append((h,a))
            words.append((v,a))
        basis.append(words)
    size=len(basis)
    def matrix(i,j):
        out=[0]*(size*(size+1)//2)
        for h,words in enumerate(basis):
            base=h*(h+1)//2
            for v,a in words:
                q=((v>>(4*i))^(v>>(4*j)))&15
                w=v^(q<<(4*i))^(q<<(4*j))
                for g,b in rows.get(w,()):
                    if g>h:break
                    out[base+g]+=a*b
        if i!=j and sign<0:return [-x for x in out]
        return out
    return size,matrix(0,0),{e:matrix(*e) for e in combinations(range(n),2)}

def quotient(numerator, divisor):
    value, remainder = divmod(numerator, divisor)
    assert remainder == 0, (numerator, divisor)
    return value


def psd(m):
    # Reverse elimination, exact fraction-free updates. Entries in the
    # active matrix are bordered minors, so old divides every numerator.
    old=1
    for j in range(len(m)-1,-1,-1):
        col=m[j]
        p=col[j]
        if p<0:return False
        if p==0:
            if any(col):return False
            continue
        for i in range(j):
            a=col[i]
            if a:m[i]=[quotient(x*p-a*y, old) for x,y in zip(m[i],col)]
            elif p!=old:m[i]=[quotient(x*p, old) for x in m[i]]
        old=p
    return True


def check(s,t,es):
    size,A,B=gram(s)
    data=list(map(sum,zip([x*t for x in A],*(B[e] for e in es))))
    return psd([data[j*(j+1)//2:(j+1)*(j+2)//2] for j in range(size)])

def census():
    # Process one Specht shape at a time. Skip height below d by stars,
    # then use the sign-twisted star bound on the complement, if sufficient.
    todo={}
    by_b=Counter()
    for z in cases():
        b,k,l,f,es=z
        assert k+l<=8 and (k*b+f)%2==1
        assert f==sum(j>=k for i,j in es)
        assert all(sum(i in e for e in es)>=b+1 for i in range(k))
        by_b[b]+=1
        for s in needed(*z):
            todo.setdefault(s,[]).append(z)
    total=sum(map(len,todo.values()))
    print("Cores by capacity",dict(sorted(by_b.items())), "total",sum(by_b.values()),
          "exact block tests",total,flush=True)
    for s,ls in sorted(todo.items(), key=lambda z:len(z[1]), reverse=True):
        size,g,_=gram(s)
        assert psd([g[j*(j+1)//2:(j+1)*(j+2)//2] for j in range(size)])
        for b,k,l,f,es in ls:
            assert check(s,(k*b+f-1)//2,es),(s,b,k,l,f,es)
    return sum(by_b.values()),total

def mean_pair_gains(n,coeff):
    d=n-2
    table=[[0]*n for _ in range(n)]
    assert len(coeff)==comb(n,2)
    for (i,j),v in zip(combinations(range(n),2),coeff):
        table[i][j]=table[j][i]=v
    assert all(sum(row)==0 for row in table)
    norm=sum(v*v for v in coeff)
    out=[]
    for h in range(1,n//2+1):
        loss=sum((table[i][k]-table[(i+h)%n][k])**2
                 for i in range(n) for k in range(n) if k not in (i,(i+h)%n))
        out.append(1-Q(d*loss,(d+1)*n*norm))
    return out

def eta(d):
    return Q(5,8) if d==3 else Q(d+1,d+3)

def scaling(d):
    return Q(14,15) if d==3 else Q(2*(d+2),(d-1)*(d+2)+1)

def cycle_checks():
    for n,v in [(5,[2,0,-1,-1,-1,-1,0,1,0,1]),
                (6,[0,0,0,0,0,-2,0,1,1,0,1,1,0,0,-2]),
                (7,[0,-2,-2,1,1,2,-1,0,0,1,0,1,1,1,0,1,0,0,-2,-1,-1])]:
        gains=mean_pair_gains(n,v)
        assert min(gains)>=0 and gains[0]>=eta(n-2)
        print("Two marked sites, n =",n,"normalized gains",*map(str,gains))
    # For n>=8 the cosine bound uses pi^2<10. Check coefficients after n=8+h.
    def translate(a,c):
        return [sum(comb(j,i)*v*c**(j-i) for j,v in enumerate(a) if j>=i)
                for i in range(len(a))]
    assert min(translate([80,40,-40,-3,1],8))>=0
    # Prove (d-1)^2*(d+3) > 2*(d+1)^2 and the pair comparison.
    assert min(translate([1,-9,-1,1],4))>0
    assert min(translate([-1,-4,0,1],4))>=0
    specials=set()
    for d in range(3,121):
        m=d+1
        x=[-1]*(m//2)+[0]*(m%2)+[1]*(m//2)
        assert sum(x)==0
        L=Q(d,(d+1)*sum(v*v for v in x))
        assert L*(max(x)-min(x))**2<=1
        cycleloss=L*sum((x[i]-x[i-1])**2 for i in range(m))
        assert 1-cycleloss/m>=eta(d)
        pathloss=L*sum((x[i]-x[i-1])**2 for i in range(1,m))
        for k in range(d+3,10*d+1):
            q,r=divmod(k,d)
            loss=q+int(r>0)
            if k-loss>=k*eta(d):continue
            if d==3:
                assert r==1 and q>=2
                assert 2*(q-1)+Q(49,20)>=k*eta(d)
            else:
                specials.add((d,k))
                assert r<=q and k-q-r*pathloss>=k*eta(d)
    assert specials=={(4,9),(4,10),(4,13),(4,17),(5,11),(6,13)}
    assert 2>Q(7,5)**2  # sqrt(2)>7/5 for the four-site path
    print("Cycle and path checks passed")

def rational_checks():
    # Machin's identity, alternating series enclosures.
    def atan_bounds(m):
        a=sum(Q((-1)**i,(2*i+1)*m**(2*i+1)) for i in range(8))
        return a,a+Q(1,17*m**17)
    l,u=atan_bounds(5)
    v,w=atan_bounds(239)
    lo,hi=16*l-4*w,16*u-4*v
    assert Q(314,100)<lo<hi<Q(3142,1000) and hi**2<10
    a,b,c,r=Q(358,1000),Q(571,10000),Q(4475,100000),Q(207,1000)
    assert 9/(8*hi)>a and 9/(16*lo**2)<b and a/8==c
    assert Q(2,3)-81/(64*hi)-9/(16*hi**2)<r
    assert 36*(9/(64*lo))**2<4*(18/(16*hi**2))*12*(Q(2,3)-81/(64*lo)-9/(16*lo**2))
    t=Q(15689,100000)
    ratios=[]
    for z in [0,1]:
        h=Q(1+3*z,8)
        cut=Q(2,3)+a*h-b*h*h+c*h**3-r*h**4
        value=t*cut+(1-t)*(Q(2,3)+Q(7,9)*z)
        ratios.append(value/(1+z))
    assert min(ratios)>Q(67355,100000)+Q(2,10**6)
    print("Qutrit lower bounds at z=0,1", *map(str,ratios))
    # Small odd cases in the qutrit scaling.
    assert max(k+f for k in range(7) for f in range(1,k+1,2) if 2*k+f<=13)<=8
    for d in range(4,101):
        s=scaling(d)
        B=Q(d-1,2*d)
        C=(1-B)*s*eta(d)
        assert B>C and B+C>Q(1,2)
        assert s*eta(d)>Q(2*d,(d-1)*d+1)*Q(d,d+2)
        for k in range(1,d+2):
            cap=(min(comb(k,2)+1,Q((d-1)*k+1,2)) if k<d
                 else (comb(d,2)+int(k==d+1)))
            assert s*cap<=k
        for f in range(3,22,2):
            assert f*Q(1,d-1)<=(f-1)//2
        if d in (4,5,6,10,20,100):
            print("Matching ratio d =",d,B+C)
    # The general inequalities are proved analytically in the text.
    print("Rational scalar checks passed")

def marked_checks():
    # Test the energy decomposition on harmonic ordered tuples. Each factor
    # in the witness is a difference of two distinct coordinate vectors.
    # Their disjoint supports ensure cancellation for each omitted slot.
    count=0
    for r in range(1,5):
        for n in (2*r+2,2*r+3):
            for k in range(3,n+1):
                ell=n-k
                for shift in range(3):
                    v={}
                    for offset in range(3):
                        for bits in product(range(2),repeat=r):
                            a=tuple((shift+offset+2*i+b)%n for i,b in enumerate(bits))
                            v[a]=v.get(a,0)+(offset+1)*(-1)**sum(bits)
                    v={a:x for a,x in v.items() if x}
                    for i in range(r):
                        marginal=Counter()
                        for a,x in v.items():
                            marginal[a[:i]+a[i+1:]]+=x
                        assert not any(marginal.values())
                    base=[(i,j) for i in range(k) for j in range(i+1,n)]
                    missing=[]
                    inc=[0]*n
                    for i,j in sorted(base,key=lambda e:(e[0]+3*e[1]+shift)%7):
                        if inc[i]>=r-1 or (j<k and inc[j]>=r-1):
                            continue
                        missing.append((i,j))
                        inc[i]+=1
                        inc[j]+=1
                    h=sum(inc[:k])
                    def energy(edges):
                        value=0
                        for i,j in edges:
                            for a,x in v.items():
                                z=tuple(j if q==i else i if q==j else q for q in a)
                                value+=x*(x-v.get(z,0))
                        return value
                    weights=Counter()
                    for a,x in v.items():
                        weights[sum(i<k for i in a)]+=x*x
                    norm=sum(weights.values())
                    assert norm>0
                    a,c=energy(base),energy(missing)
                    assert a>=sum(p*(k*r+u*(ell-2*r+1+u)) for u,p in weights.items())
                    assert c<=(h+r*r)*norm
                    if r==2:
                        assert c<=(h+2)*norm
                    if r>1:
                        L=3*(r-1)
                        assert L*c<=sum(p*(L+1)*(h+L*(r-1)*u) for u,p in weights.items())
                    count+=1
    for r in range(2,32):
        assert (4*r*r-2*r)+(3*r*(r-1))-1==7*r*r-5*r-1
        assert (1+3*(r-1))*(r-1)==3*r*(r-1)-2*r+2
    print("Ordered tuple checks",count)


def metric_certificates():
    # At t=1/j the survival bound uses only a (j-1)st root.
    # Bisection to a rational lower endpoint requires only integer powers.
    def node(N,j):
        if j==1:
            return Q(0)
        low,high=0,10**12
        while high-low>1:
            mid=(low+high)//2
            if N*mid**(j-1)<=10**(12*(j-1)):
                low=mid
            else:
                high=mid
        return Q(j-1,j)*Q(low,10**12)

    for d,N,target in [
        (4,4,65779),(5,5,61889),(6,6,59575),(10,13,55624),
        (20,40,53375),(50,100,52311),(100,200,52147),
        (1000,2000,51762),(10000,20000,51486),(1000000,2000000,50944)]:
        v=Q(target,10**5)
        R2=Q(N-d+1,2*N)
        B=Q(d-1,2*d)
        M=(1-B)*Q(d*(d-1)+(N-d)*(N-d-1),N*(N-1))
        C=(1-B)*scaling(d)*eta(d)
        # The matching estimate suffices above xmax.
        assert v>2*C
        xmax=min(Q(1,2),(v-B-C)/(v-2*C))
        assert xmax>0
        # The baseline suffices for x >= 1-B/v.
        xmax=min(xmax,1-B/v)
        assert xmax<=R2
        # Below t=1/10, monotonicity suffices.
        assert B+M*node(N,10)>v
        # Upper rational enclosure of sqrt(xmax/R2).
        lo,hi=Q(0),Q(1)
        for _ in range(60):
            mid=(lo+hi)/2
            if mid**2*R2<xmax:
                lo=mid
            else:
                hi=mid
        assert hi**2*R2>=xmax
        for j in range(1,10):
            l,r=Q(1,j+1),Q(1,j)
            upper=min(r,hi)
            if upper<l:
                continue
            left,right=node(N,j+1),node(N,j)
            slope=(right-left)/(r-l)
            t=min(upper,max(l,-M*slope/(2*v*R2)))
            assert B+M*(left+slope*(t-l))>=v*(1-R2*t*t),(d,j,t)
        print("Certified metric ratio d =",d,v)


def obstructions():
    # Triangle and one boundary edge. All allowed shapes, exact tight value 3.
    tri=((0,1),(0,2),(1,2),(0,3))
    assert all(check(s,3,tri) for h in range(1,4) for s in shapes(4,h,4))
    assert not check((2,1,1),2,tri)
    # The sign-twisted standard vector has equal coordinates on the
    # two leaves of the complementary star and achieves 3 exactly.
    x=[0,1,1,-2]
    assert sum(x)==0 and sum((x[i]-x[j])**2 for i,j in tri)==sum(i*i for i in x)
    # On a qubit P4 test D=4I+2 sum S. Its least eigenvalue is in (0,1).
    path=((0,1),(1,2),(2,3))
    for h in [1,2]:
        for s in shapes(4,h,4):
            assert check(s,2,path)
            assert check(s,19,path*10)
    assert not check((2,2),3,path*2)
    # S_e squared, diagonal, and alternating triple checks by word action.
    for d in range(2,6):
        for x in product(range(d),repeat=3):
            def swap(y,i,j):
                z=list(y)
                z[i],z[j]=z[j],z[i]
                return tuple(z)
            a,b,c=(0,1),(0,2),(1,2)
            v=Counter()
            for e,f in ((a,b),(b,a)):
                y=swap(x,*f)
                v[y]+=1
                v[swap(y,*e)]-=1
                assert swap(y,*f)==x
            v[x]-=1
            v[swap(x,*c)]+=1
            for p,sgn in signed_perms(3):
                v[tuple(x[i] for i in p)]+=sgn
            assert not any(v.values())
    print("Obstruction and local identity checks passed")

if __name__=="__main__":
    obstructions()
    rational_checks()
    cycle_checks()
    metric_certificates()
    marked_checks()
    count,tests=census()
    assert (count,tests)==(3138,5933)
    print("0 failures, peak RSS (KiB)",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
