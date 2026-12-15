"""All-r temperature-initialized Moran Bd certificate. Run on Linux with Python 3.10+.
All comparisons in the proof use integer or rational arithmetic.
The examples and the two uniform certificates require no input files.
"""
import resource
CAP = 240 * 1024**2
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
resource.setrlimit(resource.RLIMIT_AS, (min(x for x in (CAP, soft, hard) if x >= 0), hard))
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm, prod, comb
if not __debug__:
    raise RuntimeError("Run without -O")

def solve(matrix):
    """Fraction-free elimination, with a final exact check against all rows."""
    n = len(matrix)
    a = [row[:] for row in matrix]
    last = 1
    for j in range(n):
        base = a[j]
        assert base[j]
        for i in range(j+1,n):
            row = a[i]
            for k in range(j+1,n+1):
                row[k], rem = divmod(base[j]*row[k]-row[j]*base[k], last)
                assert rem == 0
            row[j] = 0
        last = base[j]
    v = [Q(0)]*n
    for i in reversed(range(n)):
        v[i] = (Q(a[i][n])-sum(a[i][j]*v[j] for j in range(i+1,n)))/a[i][i]
    assert all(sum(x*y for x,y in zip(row,v)) == row[n] for row in matrix)
    return v

def example(core, arms):
    """Solve the orbit chain at the stated fitnesses and differentiate at 1."""
    # Hub 0 is in a clique of size core. Attach arms of length two at 0.
    n = core+2*arms
    assert n>=10 and core-1+arms>=4
    adj = [set() for _ in range(n)]
    for i,j in list(combinations(range(core),2))+[
            e for a in range(core,n,2) for e in [(0,a),(a,a+1)]]:
        adj[i].add(j)
        adj[j].add(i)
    scale = lcm(*(len(a) for a in adj))
    p = [scale//len(a) for a in adj]
    t = [sum(p[j] for j in a) for a in adj]
    assert sum(t)==n*scale
    def orbit(mask):
        return (mask&1, ((mask % (1<<core))>>1).bit_count(),
                tuple(sorted((mask>>i)&3 for i in range(core,n,2))))
    indices = {}
    representatives = []
    for mask in range(1<<n):
        key = orbit(mask)
        if key not in indices:
            indices[key] = len(indices)
            representatives.append(mask)
    top = len(indices)-1
    assert top+1==2*core*comb(arms+3,3)
    weights = [sum(z for i,z in enumerate(p) if mask>>i & 1)
               for mask in representatives]
    rows = []
    for mask in representatives[1:-1]:
        rates = Counter()
        for i,a in enumerate(adj):
            for j in a:
                up = (mask>>i)&1
                if up != ((mask>>j)&1):
                    rates[indices[orbit(mask^(1<<j))],up] += p[i]
        rows.append(rates)
    def average(values):
        return sum(t[i]*values[indices[orbit(1<<i)]] for i in range(n))/sum(t)
    def compute(r, slope=False):
        assert not slope or r==1
        matrix = []
        for i,rates in enumerate(rows,1):
            row = [0]*top
            for (j,up),w in rates.items():
                v = w*(r.numerator if up else r.denominator)
                row[i-1] += v
                if 0 < j < top:
                    row[j-1] -= v
                if slope:
                    if up:
                        row[-1] += w*(weights[j]-weights[i])
                elif j==top:
                    row[-1] += v*sum(p)
            matrix.append(row)
        values = [Q(0)]+solve(matrix)+[Q(0 if slope else sum(p))]
        if r==1 and not slope:
            assert values==weights
        return average(values)/sum(p)
    neutral = compute(Q(1))
    slope = compute(Q(1),True)
    expected = {(8,1):(Q(25,294),Q(12105781,32170460),[88839,174451,225067,241922]),
                (1,5):(Q(60,847),Q(2373870,4971043),[75682,180648,233967,250435])}
    v0,v1,floors = expected[core,arms]
    assert neutral==v0 and slope==v1 and neutral<Q(1,n) and slope>Q(1,3)
    print("clique",core,"arms",arms,"neutral",neutral,"derivative",slope)
    for r,bound in zip((Q(101,100),Q(6,5),Q(13,10),Q(4,3)),floors):
        v = compute(r)
        assert neutral<v<Q(1,3) and int(10**6*v)==bound
        print("r =",r,"fixation floor in millionths",int(10**6*v))

# packed exponents, coordinates s,a,b,x,y,p,q
class Poly:
    """Sparse integer numerator and a positive common denominator.
    Exponents occupy seven byte fields. Check for carries on each product.
    """
    def __init__(self, value=0, den=1):
        if isinstance(value,dict):
            self.terms={i:v for i,v in value.items() if v}
            self.den=den
        else:
            self.terms={0:value.numerator} if value else {}
            self.den=value.denominator
        assert self.den > 0
        self.bounds = [max(((i>>(8*j))&255 for i in self.terms),default=0)
                       for j in range(7)]
    def __add__(self,other):
        if not isinstance(other,Poly): other=Poly(other)
        d=lcm(self.den,other.den)
        f=d//self.den;g=d//other.den
        vals={i:v*f for i,v in self.terms.items()}
        for i,v in other.terms.items():
            vals[i]=vals.get(i,0)+g*v
        return Poly(vals,d)
    __radd__=__add__
    def __neg__(self):
        return self*(-1)
    def __sub__(self,other): return self+(-other)
    def __rsub__(self,other): return other+(-self)
    def __mul__(self,other):
        if not isinstance(other,Poly): other=Poly(other)
        assert all(self.bounds[j]+other.bounds[j]<256 for j in range(7))
        vals={}
        for i,v in self.terms.items():
            for j,w in other.terms.items():
                vals[i+j]=vals.get(i+j,0)+v*w
        return Poly(vals,self.den*other.den)
    __rmul__=__mul__
    def __pow__(self,n):
        return prod([self]*n, start=Poly(1))

def variable(i):return Poly({1<<(8*i):1})
s,f,g,x,y,P0,Q0=map(variable,range(7))
l=1-s
k=l*s
c=1-k
half=Q(1,2)
tax=Q(5,2)

# Sections 2 through 6, for 0 < s <= 3/7.

def vertex(a,x,theta=1):
    D=1+s*a
    T=c*(1+a)+theta*k*(1-x)
    F=l*l*c*a*a-s*(alpha*a*D+theta*k*(1-x)*x)
    return D,T,F

def leaf(q,b):
    # Scaled contribution of a leaf and its pair term, excluding C at neighbor
    d=1+s*(q-1)
    h=l*(1-q)*d+s*s*q*b
    w=l*((q-1)*d+q*b)
    cost=l*l*c*(q-1)**2-s*alpha*(q-1)*d
    return d,h,w,cost

def leaf_case():
    q=Q0
    b=g
    E,T,F=vertex(b,y)
    d,h,w,cost=leaf(q,b)
    return (h*(E*(2+b)*cost+(1+q)*d*F) + s*(2+b)*(w*q*(c*E+d*T)-k*c*d*E*h*tax*q*(1-q)**2))

def edge(p,q,a,b,ma,mb,first=False,second=False,extra=0):
    # ma, mb are deficit bounds, sometimes capped when only the fee is used.
    # first and second indicate degree-two endpoints with a leaf.
    # p and q are fixed at half for degree two, symbolic for higher degrees.
    # extra=1,2,3 select the factors for the triple contribution.
    D,T,F=vertex(a,x,Q(1,5) if first else 1)
    E,U,G=vertex(b,y,Q(1,5) if second else 1)
    A=2-p-q
    H=A+s*(a+b)
    B=l*(a+b)*D*E+(1+b-p)*(l*l*a+k*x)*E+(1+a-q)*(l*l*b+k*y)*D
    W=p*T*E+q*U*D
    L=(2+a if first else p+q)*(2+b)*E*F+(2+b if second else p+q)*(2+a)*D*G
    fee=tax*((p*mb**2 if p!=half else 0)+(q*ma**2 if q!=half else 0))
    if p!=half and q!=half:
        # Apply the zero-sum redistribution at vertices of degree >= 3.
        fee=Q(5,4)*((p+q*(1+b))*mb**2+(q+p*(1+a))*ma**2)
    V=-fee*H*D*E
    if p==half and not first:
        V+=Q(1,5)*(q-p*(1+a))*H*D*E
    if q==half and not second:
        V+=Q(1,5)*(p-q*(1+b))*H*D*E
    if extra:
        if extra==2:
            V+=(c0-ma-mb)*W*A
        else:
            V+=(c0-ma-mb)*(p+q)*A*H*D*E*half
    ans=H*L*D*E+s*(2+a)*(2+b)*(W*B+k*c*D*E*V)
    if extra==3:
        # Multiply by 2+a and replace the factor from case 1 with
        # that same factor multiplied by (5/2)/(2+a).
        assert not first and not second
        ans=ans*(2+a)+(c0-ma-mb)*(p+q)*A*H*D*E*half*(tax-2-a)*s*(2+a)*(2+b)*k*c*D*E
    fac=(2+a)*(2+b)*H*D*D*E*E
    for attach,r,v,J,I in [(first,p,a,D,T),(second,q,b,E,U)]:
        if attach:
            d,h,w,cost=leaf(r,v)
            # If attaching both, update common denominator after each term
            add=h*J*cost+s*w*r*(c*J+d*I)
            ans=ans*d*h*J+fac*add
            fac=fac*d*h*J
    return ans

def degree(values,j):
    return max((i>>(8*j))&255 for i in values)

def transform(values,j,lo,hi,n=None):
    # substitute (lo + hi*z)/(1+z) and homogenize, hi=None gives z+lo
    if n is None:n=degree(values,j)
    assert n>=degree(values,j)
    l0=Q(lo)
    h0=Q(hi) if hi is not None else Q(1)
    d=lcm(l0.denominator,h0.denominator)
    u,v=int(l0*d),int(h0*d)
    bit=1<<(8*j)
    mat=[]
    for i in range(n+1):
        row=[]
        for a in range(i+1):
            t=comb(i,a)*u**(i-a)*v**a*d**(n-i)
            if t:
                for b in range(1 if hi is None else n-i+1):
                    row.append(((a+b-i)*bit,t*comb(n-i,b)))
        mat.append(row)
    result={}
    for i,v in values.items():
        for jump,w in mat[(i//bit)&255]:
            result[i+jump]=result.get(i+jump,0)+v*w
    return {i:v for i,v in result.items() if v}


def check_quad(c,b,a,e,d,h):
    # c+bX+aX^2+eY+dXY+hY^2 on [-1,1]^2.
    # Corners, edge minima, then the possible strict interior minimum.
    for u in (-1,1):
        v=c+a+b*u
        w=e+d*u
        if v+h<abs(w):return False
        if 2*h>abs(w) and 4*h*v<w*w:return False
        v=c+h+e*u
        w=b+d*u
        if 2*a>abs(w) and 4*a*v<w*w:return False
    det=4*a*h-d*d
    if a>0 and det>0 and abs(2*h*b-d*e)<det and abs(2*a*e-d*b)<det:
        if c*det<h*b*b+a*e*e-d*b*e:return False
    return True

def split(vals,shape,j):
    # F(1+2z) and (2+z)^n F(z/(2+z)), covering z_old >= 1 and <= 1.
    n=shape[j]-1
    step=prod(shape[:j])
    left=[0]*len(vals)
    right=[0]*len(vals)
    for i in range(n+1):
        for a in range(i+1):
            off=(a-i)*step
            mult=comb(i,a)<<a
            for base in range(i*step,len(vals),step*(n+1)):
                for z in range(base,base+step):
                    left[z+off]+=mult*vals[z]
        for a in range(n-i+1):
            off=a*step
            mult=comb(n-i,a)<<(n-i-a)
            for base in range(i*step,len(vals),step*(n+1)):
                for z in range(base,base+step):
                    right[z+off]+=mult*vals[z]
    return left,right

st=Counter()
def certify_box(vals,shape,rec=()):
    stride=len(vals)//6
    for i in range(stride):
        if not check_quad(*vals[i::stride]):
            break
    else:
        st['final boxes']+=1
        st['quadratics']+=stride
        return
    assert len(rec)<30, ("Uncertified box",rec,i,shape)
    axes=[j for j in range(3) if shape[j]>1]
    j=axes[len(rec)%len(axes)]
    for side,sub in enumerate(split(vals,shape,j)):
        certify_box(sub,shape,rec+((j,side),))

def certify_poly(poly,ab):
    v=poly.terms
    for j,(lo,hi) in enumerate([interval]+ab+[(-1,1),(-1,1),(0,Q(1,3)),(0,Q(1,3))]):
        if j not in (3,4):
            v=transform(v,j,lo,hi)
    shape=[1+degree(v,j) for j in range(3)]+[6]
    st["polynomials"]+=1
    arrays={}
    for key,value in v.items():
        i,j,h,a,b,p,q=[(key>>(8*k))&255 for k in range(7)]
        assert a+b<=2
        t=a+(0,3,5)[b]
        if (p,q) not in arrays: arrays[p,q]=[0]*prod(shape)
        arrays[p,q][i+shape[0]*(j+shape[1]*(h+shape[2]*t))]+=value
    for z,vals in arrays.items():
        st['coefficient arrays']+=1
        certify_box(vals,shape)



def test_interval(bounds, slope, triple):
    global interval, alpha, c0
    interval, alpha, c0 = bounds, l*(slope+l), triple
    st.clear()
    H=(0,None)
    M=(-1,0)
    L=(-half,0)
    N=(-half,Q(-1,6))
    O=(0,0)
    # A. Both degrees at least three. In the first interval use a=s*f
    # or b=s*g on positive half-lines, which still covers them for s>0.
    factor = s if interval[0]==0 else 1
    for i,j in [(H,H),(H,L),(H,(-1,-half)),(M,M)]:
        a = factor*f if i==H else f
        b = factor*g if j==H else g
        ma = 0 if i==H else -f
        mb = 0 if j==H else half if j[1]==-half else -g
        # When both deviations are nonnegative the second endpoint
        # factor follows from case 3 by swapping endpoints.
        for z in ((0,) if j[1]==-half else (1,2,3) if i==H else (1,2)):
            certify_poly(edge(P0,Q0,a,b,ma,mb,extra=z),[i,j])
    # B. Degree two without a leaf, against degree at least three.
    certify_poly(edge(half,Q0,f+Q0-1,g,1-f-Q0,0),[(0,half),(-half,None)])
    # C. Two degree-two vertices without attached leaves.
    for i,j in [(N,N),(N,O),(O,O)]:
        certify_poly(edge(half,half,f,g,0,0),[i,j])
    # D. The two-edge tail.
    qrange=(0,Q(1,3))
    certify_poly(edge(half,f,f,g,0,0,True),[qrange,(-half,None)])
    # E. Two degree-two vertices, at least one with a leaf.
    certify_poly(edge(half,half,half,g,0,0,True),[O,L])
    certify_poly(edge(half,half,half,half,0,0,True,True),[O,O])
    # F. Leaf next to a vertex of degree at least three.
    certify_poly(leaf_case(),[O,H])
    assert st['polynomials']==17
    print("s interval",interval,dict(st),flush=True)


# Coefficients in units of 1/100000, interpolated in s. Per type there are
# six coefficients for M and nine for V. The final entry is the growth cap.
KNOTS = [
    (Q('3/7'), [11912, 19971, 14571, 98400, 0, 0, 17575, -18336, 0, -39461, -41077, 0, 49109, 0, 0, 4000, 0, 0, 94714, 31352, 0, 0, 0, 0, 9262, 0, 0, 5828, 0, 0, 3744]),
    (Q('.45'), [14384, 9214, 61173, 94440, 0, 0, 19625, -17614, 1893, -29045, -36268, 0, 43189, 0, 0, 4000, 0, 0, 94527, 29951, 0, 1658, 0, 0, 19806, 0, 0, 0, 0, 0, 3857]),
    (Q('.47'), [7204, 16522, 21280, 127220, 0, 0, 57070, -34980, 9559, -121297, 0, 0, 120229, -8739, -4363, 29005, 0, 0, 58906, 0, 0, 9192, -9521, 0, 17213, 0, 0, 0, 0, 0, 3933]),
    (Q('.48'), [25056, 21056, 0, 113914, 9375, 0, 58909, -30815, 4496, -116592, 0, 37109, 126693, -15820, -44285, 4000, 0, 0, 94228, -7701, 0, 19719, -26963, 0, 0, 0, 0, -336, 0, 0, 4154]),
    (Q('.49'), [5290, 11288, 24188, 162499, 22950, 0, 49306, -30185, 14809, -72042, 0, 2806, 105600, -16351, 0, 4000, -63989, -57397, 94117, -83072, 0, 59239, -51767, 0, 0, -101359, 0, -80665, 0, 0, 4585]),
    (Q('.5'), [26999, 14831, 43519, 153391, 0, 0, 59552, -32091, 1483, -86636, 15744, 34410, 132583, -36147, 0, 4000, -238695, -238695, 94000, -156000, -250000, 58444, 0, -250000, 0, -250000, -124474, -74824, -250000, 0, 4770]),
]

def bad(q):
    # Return a rational negative witness on [0,1]^2, or None.
    c,a,b,d,e,h=q
    if c<0:return 0,0,1
    if c+a+b<0:return 1,0,1
    if c+d+h<0:return 0,1,1
    if c+a+b+d+e+h<0:return 1,1,1
    if 0 < -a < 2*b and 4*b*c<a*a:return -a,0,2*b
    if 0 < -d < 2*h and 4*h*c<d*d:return 0,-d,2*h
    if 0 < -a-e < 2*b and 4*b*(c+d+h)<(a+e)**2:return -a-e,2*b,2*b
    if 0 < -d-e < 2*h and 4*h*(c+a+b)<(d+e)**2:return 2*h,-d-e,2*h
    det=4*b*h-e*e
    if b>0 and det>0:
        X=d*e-2*a*h
        Y=a*e-2*b*d
        if 0<X<det and 0<Y<det and 2*c*det+a*X+d*Y<0:return X,Y,det

def ev(q,x,y,z):
    c,a,b,d,e,h=q
    return ((c*z+a*x+d*y)*z+(b*x+e*y)*x+h*y*y)

def common(P,S):
    """Seek one integer blend on the entire box. Only a full pass succeeds.

    P and S are parallel lists of coefficient quadratics. On failure return
    indices for the subdivision heuristic. Each negative witness gives a
    necessary linear constraint on w, with the denominator squared cleared.
    """
    assert len(P)==len(S) and len(P)>0
    scale=8192
    lo=0;hi=scale;w=scale
    L=R=-1
    for _ in range(25):
        assert 0<=w<=scale
        for i,p in enumerate(P):
            if w==scale: u=bad(p)
            elif w==0: u=bad(S[i])
            else: u=bad(tuple(w*a+(scale-w)*b for a,b in zip(p,S[i])))
            if u is not None:
                a=ev(p,*u);b=ev(S[i],*u)
                assert w*a+(scale-w)*b<0
                if a<0 and b<0:return i,i,u
                if a<0:hi=b*scale//(b-a);R=i
                else:lo=scale-a*scale//(a-b);L=i
                if lo>hi:return L,R,u
                if lo==0:w=0
                elif hi==scale:w=scale
                else:w=(hi+lo)//2
                break
        else:
            return None
    return i,i,u

def splitq(vals,j):
    """Substitute z/2 and (1+z)/2 for x or y and multiply through by 4."""
    assert j in (3,4)
    if j==3:
        return ([(4*c,2*a,b,4*d,2*e,4*h) for c,a,b,d,e,h in vals],
                [(4*c+2*a+b,2*a+2*b,b,4*d+2*e,2*e,4*h) for c,a,b,d,e,h in vals])
    return ([(4*c,4*a,4*b,2*d,2*e,h) for c,a,b,d,e,h in vals],
            [(4*c+2*d+h,4*a+2*e,4*b,2*d+2*h,2*e,h) for c,a,b,d,e,h in vals])

def splitbox(vals,shape,j):
    if j>=len(shape):return splitq(vals,j-len(shape)+3)
    # transforms F(1+2z) and (2+z)^n F(z/(2+z)).
    n=shape[j]-1
    step=prod(shape[:j])
    left=[None]*len(vals)
    right=[None]*len(vals)
    for i in range(n+1):
        m=[comb(a,i)<<i for a in range(i,n+1)]
        k=[comb(n-a,i-a)<<(n-i) for a in range(i+1)]
        for base in range(0,len(vals),step*(n+1)):
            for z in range(base,base+step):
                idx=z+i*step
                w=vals[z:idx+1:step]
                left[idx]=tuple(sum(a*b for a,b in zip(k,v)) for v in zip(*w))
                w=vals[idx:z+(n+1)*step:step]
                right[idx]=tuple(sum(a*b for a,b in zip(m,v)) for v in zip(*w))
    return left,right

stats=Counter()
def certify(P,S,shape,Z=None,rec=()):
    """Prove max(P,S[,Z]) >= 0. Z is the optional zero-growth alternative."""
    assert len(P)==prod(shape)
    assert Z is None or len(Z)==len(P)
    res=common(P,S)
    if res is None or (Z is not None and common(Z,S) is None):
        stats['terminal']+=1
        stats['slots']+=len(P)
        return
    l,r,_=res
    # The choice of split does not affect validity. Always prove both halves.
    assert len(rec)<50, ("Uncertified",rec,l,r,shape)
    n=len(shape)
    def coord(i):return [(i//prod(shape[:j]))%m for j,m in enumerate(shape)]
    a=coord(l);b=coord(r)
    if l!=r:
        j=max(range(n),key=lambda j:Q(abs(a[j]-b[j]),max(1,shape[j]-1)))
    else:
        mid=[j for j in list(range(1,n))+[0] if a[j]!=0 and a[j]+1!=shape[j]]
        if mid:
            j=min(mid,key=lambda j:sum(k==j for k,_ in rec))
        else:
            j=n if sum(k==n for k,_ in rec)<=sum(k==n+1 for k,_ in rec) else n+1
    tally=Counter(k for k,_ in rec)
    if tally[j]>=min(tally[a] for a in range(n+2) if a>=n or shape[a]>1)+4:
        j=min((a for a in list(range(1,n+2))+[0] if a>=n or shape[a]>1),key=lambda a:tally[a])
    stats[j]+=1
    for i,(p,s0,z0) in enumerate(zip(splitbox(P,shape,j),splitbox(S,shape,j),splitbox(Z,shape,j) if Z else (None,None))):
        certify(p,s0,shape,z0,rec+((j,i),))

def check(P,S,ranges,Z=None):
    """Apply the Section 13 substitutions, then certify the coefficient arrays."""
    # All alternatives must use the same maps and powers in every coordinate.
    A=P.terms;B=S.terms;C=Z.terms if Z else None
    assert len(ranges) in (2,3)
    axes=[0,1,2,5][:len(ranges)+1]
    for j,(lo,hi) in zip(axes,[interval]+ranges):
        n=max(degree(A,j),degree(B,j))
        if C:
            n=max(n,degree(C,j))
            C=transform(C,j,lo,hi,n)
        A=transform(A,j,lo,hi,n)
        B=transform(B,j,lo,hi,n)
    shape=[1+max(degree(A,j),degree(B,j),degree(C,j) if C else 0) for j in axes]
    def vec(v):
        out=[[0]*6 for i in range(prod(shape))]
        for key,val in v.items():
            i,j,h,a,b=[(key>>(8*k))&255 for k in range(5)]
            assert a+b<=2 and key<(1<<48)
            t=key>>40
            assert not t or len(shape)==4
            slot=i+shape[0]*(j+shape[1]*(h+shape[2]*t))
            index=a+(0,3,5)[b]
            assert out[slot][index]==0
            out[slot][index]=val
        return out
    stats['checks']+=1
    den=lcm(P.den,S.den,Z.den if Z else 1)
    def scaled(values, divisor):
        return vec({i:z*(den//divisor) for i,z in values.items()})
    certify(scaled(A,P.den),scaled(B,S.den),shape,
            scaled(C,Z.den) if Z else None)

def setup(i):
    global coeff,interval,fee
    (start,A),(end,B)=KNOTS[i:i+2]
    assert len(A)==len(B)==31 and start<end and min(A[18],B[18],A[30],B[30])>0
    interval=start,end
    coeff=[(a+(b-a)*Q(1,end-start)*(s-start))*Q(1,100000) for a,b in zip(A,B)]
    fee=coeff[-1]

def node(t,z,two=False):
    # M denominator (1+t)^2, V denominator (1+t)^3. All numerators scaled by c.
    a=t-1;d=t+1;D=l+s*t
    m=coeff[15:30] if two else coeff[:15]
    def comp(Y):
        return sum(y*Z for y,Z in zip(Y,[d*d,a*d,a*a]))
    M=c*(comp(m[:3])+z*comp(m[3:6]))
    # For ordinary degree two, force M(1,lambda/c)=lambda/c.
    if two:M+=d*d*(l*(1-m[3])-c*m[0])
    V=c*sum(z**i*comp(m[6+3*i:9+3*i]) for i in range(3))
    # U = T - t*f + z*M - t*V
    U=(l*l*D-c*t*l*z)*d**3+(z*M*d-t*V)*D
    return D,d,M,V,U

def Astart(p,q):
    # Section 11, case A. Source temperature f, target temperature g.
    # The last three polynomials multiply the squared deficit or C.
    # The corner correction H*A - 1/9 lower bounds the affine minorant.
    D,d,M,V,U=node(f,x)
    E,e,N,W,R=node(g,y)
    H=l*(2-p-q)+s*(f+g-p-q)
    F=l*((2-p-q)*D*E+s*((f-q)*y*D+(g-p)*x*E))
    base=(U*e**3+W*D*d**3)*E*H
    factor=M*d*e**3
    P=base-factor*F
    S=base-factor*H*l*(x*E+y*D)
    dx=c*d**3*e**3*D*E
    return P,S,dx*H*fee*tax,dx*fee*(H*(2-p-q)-Q(1,9))*half,factor*l*(2-p-q)*s**3*D*E
def parts(t):
    # First interval forces C < 0 regardless of the other endpoint.
    return [((0,Q(7,25)), None, Q(18,25)),
            ((Q(7,25),1), Q(123,100)*(t-1), 1-t),
            ((1,Q(4,3)), Q(3,5)*(t-1), 0),
            ((Q(4,3),None), Q(1,5), 0)]

def testA(p,q):
    P,S,cost,cap,full=Astart(p,q)
    for i,(a,da,_) in enumerate(parts(f)):
        for j,(b,db,hb) in enumerate(parts(g)):
            L=P-cost*hb**2
            R=S-cost*hb**2
            if i==0 or j==0:
                opts=[(L,R)]
            else:
                cr=Q(61,100)+da+db
                opts=[(L+full*cr,R),(L+cap*cr,R)]
                for ii,t in [(i,f),(j,g)]:
                    if ii==3:opts.append((L*(1+t)+tax*cap*cr,R*(1+t)))
            for h,(w,v) in enumerate(opts):
                z0=None
                if min(i,j)==1:
                    z0=L
                    if h>=2:z0=L*(1+(f if i==3 else g))
                try:check(w,v,[a,b],z0)
                except AssertionError:
                    print('A',interval,p,q,i,j,h,flush=True)
                    raise

def small(B,t,u,q,hb=0):
    """Equation (25) for an ordinary vertex facing a high or ordinary one."""
    p=half
    D,d,M,V,U=node(t,x,True)
    E,e,N,W,R=node(u,y,not B)
    H=l*(2-p-q)+s*(t+u-p-q)
    F=l*((2-p-q)*D*E+s*((t-q)*y*D+(u-p)*x*E))
    A=p*(U*e**3+W*D*d**3)*E + q*(R*d**3+V*E*e**3)*D
    factor=p*M*d*e**3+q*N*e*d**3
    if B:A-=c*d**3*e**3*D*E*fee*tax*q*hb**2
    return A*H-factor*F,A*H-factor*H*l*(x*E+y*D)

def tail(q,u,two=False):
    """Both alternatives in (18), including the triple return in (17)."""
    E,e,N,W,R=node(u,y,two)
    dl=l+half*s
    L=l*l*(1-q)*dl
    den=L+q*s*s*(l*(1-q)+s*(u-half))
    n=half*l;d=1+s*q
    start=(2*l*l*den-half*c*l**3*(1-q))*e**3*E+(q*R+half*W*E)*den
    def lhs(A,B,H):
        # A is multiplied by E
        return start*(d*H-B*n)-(1+q)*c*e**3*n*(L*H*E+A*den)-q*N*e*(A*d*den+B*n*L*E)
    return lhs(l*((1+half-q)*E+s*y),s*(u-half),l*(1+half-q)+s*(u+half)),lhs(l*y,1,1)

def leafedge(q,u):
    """Equation (19) after the charge from (23)."""
    E,e,N,W,R=node(u,y)
    den=l*(1-q)*(l+s*q)+(u-1)*s*s*q
    val=(l*l*den-q*c*l*l*(1-q))*e**3*E+(q*R+W*E)*den-q*N*e*l*(1-q)*(l+s*q)*E
    return val-fee*tax*q*Q(18,25)**2*c*e**3*E*den

def testrest():
    """Check M and cases B to F. The case t=u=1 is analytic in Section 12."""
    O=(0,0)
    L=(half,1)
    H=(half,None)
    qrange=(0,Q(1,3))
    for two in [False,True]:
        D,d,M,V,U=node(f,x,two)
        positive=M-Q(1,1000)*c*d*d
        check(positive,positive,[(0,1 if two else None),O])
    check(*tail(f,g),[qrange,H])
    check(*tail(half,g,True),[O,L])
    w=leafedge(f,g)
    check(w,w,[qrange,(1,None)])
    M=(half,Q(5,6))
    check(*small(False,f,g,half),[M,M])
    check(*small(False,f,Poly(1),half),[M,O])
    for i,(l0,h0) in enumerate([(0,Q(7,25)),(Q(7,25),Q(1,3)),(Q(1,3),half),(half,Q(5,6))]):
        q=P0*f if i<2 else P0*Q(1,3) if i==2 else f-half+P0*(Q(5,6)-f)
        check(*small(True,f,g,q,Q(18,25) if i==0 else 1-f),[(l0,h0),H,(0,1)])

def test_triples():
    """Prove (21) where its right side is positive, as detailed in Section 10."""
    global interval
    # Here s is a formal variable for the third deficit.
    v=s
    third=Q(1,3)
    for case in range(3):
        if case==0:
            a=-f*g;b=-f*(1-g)
            dom=[(0,half),(half,1)]
            C=Q(61,100)-Q(123,100)*f
        elif case==1:
            a=-f;b=g
            dom=[(0,2*third),(0,third)]
            C=Q(61,100)-Q(123,100)*f+Q(3,5)*g
        else:
            a=f*g;b=f
            dom=[(0,third),(0,1)]
            C=Q(61,100)+Q(3,5)*(a+b)
        for vr,B0 in [((0,third),2*third),((third,2*third),2*v),((2*third,Q(18,25)),4*third)]:
            interval=vr
            for z1 in ([v,-a] if case<2 else [v]):
                for z2 in ([v-a,-a-b] if case==0 else [v-a] if case==1 else [v-a,0]):
                    for b0,s0 in [(B0,Q(3,7)),(3,half)]:
                        z3=v-a-b
                        den=(1-Q(3,7)*z1)*(Q(7,6)-Q(3,7)*z2)*(b0-s0*z3)
                        numer=(1-z1)*(Q(7,6)-z2)*(b0-z3)
                        P=numer+den*(2*v*v-C)
                        check(P,den*(2*v*v-C),dom)
    assert stats['checks']==48
    print("Triple estimates",stats["checks"],"terminal",stats["terminal"],
          "slots",stats["slots"],flush=True)

def verify():
    example(8,1)
    example(1,5)
    total=0
    test_interval((0,Q(2,5)),Q(19,10),Q(2,5))
    total+=st['polynomials']
    test_interval((Q(2,5),Q(3,7)),2,half)
    total+=st['polynomials']
    stats.clear()
    test_triples()
    total+=stats['checks']
    assert KNOTS[0][0]==Q(3,7) and KNOTS[-1][0]==half
    for i in range(len(KNOTS)-1):
        stats.clear()
        setup(i)
        testrest()
        assert stats['checks']==11
        for p in (0,Q(1,3)):
            for q in (0,Q(1,3)):
                testA(p,q)
        assert stats['checks']==135
        total+=stats['checks']
        print("s interval",interval,"checks",stats["checks"],"terminal",stats["terminal"],
              "slots",stats["slots"],flush=True)
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert 1024*rss<300000000
    print("Peak RSS (KiB)",rss)
    assert total==757
    print(total,"uniform checks, 0 failures")

if __name__=="__main__":
    verify()
