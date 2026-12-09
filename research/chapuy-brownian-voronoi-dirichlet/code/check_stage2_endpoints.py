#!/usr/bin/env python3
"""Symbolic endpoint evaluation for Sun's k=3 integral (Python standard library)."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, lcm
import sys


class Polynomial:
    """Sparse polynomial over Q in the three shared-edge rates."""
    __slots__ = ("terms", "_integer_form")

    def __init__(self, value=0):
        self._integer_form = None
        if isinstance(value, dict):
            self.terms = {key: coef for key, coef in value.items() if coef}
        else:
            self.terms = {(0, 0, 0): value} if value else {}

    def __bool__(self):
        return bool(self.terms)

    def __eq__(self, other):
        return self.terms == poly(other).terms

    def __hash__(self):
        return hash(frozenset(self.terms.items()))

    def __add__(self, other):
        other = poly(other)
        if not self.terms:
            return other
        if not other.terms:
            return self
        terms = self.terms.copy()
        for key, coef in other.terms.items():
            terms[key] = terms.get(key, 0) + coef
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -coef for key, coef in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def integer_form(self):
        if self._integer_form is None:
            denominator = lcm(*(v.denominator for v in self.terms.values()))
            terms = {key: v.numerator * (denominator // v.denominator)
                     for key, v in self.terms.items()}
            degree = sum(next(iter(terms)))
            assert all(sum(key) == degree for key in terms)
            bits = max(abs(v).bit_length() for v in terms.values())
            self._integer_form = denominator, terms, degree, bits
        return self._integer_form

    def __mul__(self, other):
        if not self or not other:
            return Polynomial()
        if not isinstance(other, Polynomial):
            return Polynomial({key: v*other for key,v in self.terms.items()})
        a, b = self.terms, other.terms
        if len(a) > len(b):
            a, b = b, a
        if len(a) == 1:
            (i,j,k), v = next(iter(a.items()))
            if (i,j,k) == (0,0,0):
                return Polynomial({key: v*w for key,w in b.items()})
            return Polynomial({(i+u,j+y,k+z): v*w for (u,y,z),w in b.items()})
        if len(a)*len(b) >= 100:
            return self.packed_product(other)
        terms = {}
        for ((i,j,k), a), ((u,v,w), b) in product(a.items(), b.items()):
            key = i+u,j+v,k+w
            terms[key] = terms.get(key, 0) + a*b
        return Polynomial(terms)

    def packed_product(self, other):
        """Kronecker substitution with a coefficient bound and balanced digits."""
        da, a, degree_a, va = self.integer_form()
        db, b, degree_b, vb = other.integer_form()
        degree = degree_a + degree_b
        stride = degree + 1
        # Each coefficient is a sum of at most min(len(a),len(b)) products.
        width = (va + vb + min(len(a),len(b)).bit_length() + 8)//8
        base = 1 << (8*width)
        half = base//2

        def pack(terms):
            length = max(i + j*stride for i,j,_ in terms) + 1
            positive = bytearray(length*width)
            negative = bytearray(length*width)
            for (i,j,_), coef in terms.items():
                target = positive if coef > 0 else negative
                offset = (i+j*stride)*width
                target[offset:offset+width] = abs(coef).to_bytes(width,'little')
            return int.from_bytes(positive,'little') - int.from_bytes(negative,'little')

        packed = pack(a)*pack(b)
        if not packed:
            return Polynomial()
        sign = 1 if packed > 0 else -1
        packed = abs(packed)
        digits = packed.to_bytes((packed.bit_length()+7)//8,'little') + bytes(width)
        denominator = da*db
        terms = {}
        carry = 0
        for index, offset in enumerate(range(0,len(digits),width)):
            value = int.from_bytes(digits[offset:offset+width],'little')+carry
            carry = int(value >= half)
            value -= carry*base
            if value:
                j,i = divmod(index,stride)
                k = degree-i-j
                assert k >= 0
                terms[i,j,k] = Fraction(sign*value,denominator)
        assert not carry
        return Polynomial(terms)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * (1/Fraction(other))

    def __pow__(self, power):
        ans = Polynomial(1)
        for _ in range(power):
            ans = ans * self
        return ans


def poly(x):
    return x if isinstance(x, Polynomial) else Polynomial(x)


ONE = poly(1)
ZERO = poly(0)
KEY = (0,0,0,0,0)
EDGES = ((0,1),(0,2),(1,2))


def change(key,i,j):
    return key[:i]+(j,)+key[i+1:]


def add(*summands):
    out = {}
    for summand in summands:
        for key, coef in summand.items():
            out[key] = out.get(key,ZERO) + coef
    return {key:coef for key,coef in out.items() if coef}


def scale(a, f):
    if not a:
        return {}
    if a == 1:
        return f
    return {key:coef*a for key,coef in f.items()}


def mono(coef=ONE, key=KEY):
    return {key:poly(coef)} if coef else {}


def basis(i, code):
    return mono(key=change(KEY,i,code))


# A denominator is a multiset of monic polynomial factors, indexed in FACTORS.
FACTORS = []
FACTOR_INDEX = {}


def factor(p):
    p = poly(p)
    lead = p.terms[min(p.terms)]
    unit = 1/Fraction(lead)
    normalized = p * unit
    if normalized == 1:
        return unit, Counter()
    if normalized not in FACTOR_INDEX:
        FACTOR_INDEX[normalized] = len(FACTORS)
        FACTORS.append(normalized)
    return unit, Counter({FACTOR_INDEX[normalized]:1})


@lru_cache(maxsize=256)
def expand_factors(items):
    ans = ONE
    for i, power in items:
        ans = ans * FACTORS[i]**power
    return ans


def expanded(denominator):
    return expand_factors(tuple(sorted(denominator.items())))


def combine(summands):
    denom = Counter()
    for _, ds in summands:
        denom |= ds
    return add(*(scale(expanded(denom-ds), f) for f, ds in summands)), denom


def quotient_factors(divisors):
    scalar, denom = Fraction(1), Counter()
    for parameter, power in divisors:
        unit, fs = factor(parameter)
        scalar *= unit**power
        for i in fs:
            denom[i] += power
    return scalar, denom


class Ring:
    """Finite sums in A_0,A_1,A_2,x,s_i with at most one fixed pole B_i or C_i.

    A_i'=c_i-A_i^2, B_i=1/(A_i^2-c_i), C_i=A_i B_i.
    Codes -1 and -2 represent B_i and C_i. The final index is 0 or i+1
    for the one explicit shift factor s_i in a bridge.
    """
    def __init__(self, c):
        self.c = c

    @lru_cache(maxsize=None)
    def power_product(self, i, p, q):
        if p >= 0 and q >= 0:
            return ((p+q, ONE),)
        p,q = (q,p) if p < 0 else (p,q)
        assert p >= 0 and q < 0
        if p == 0:
            return ((q,ONE),)
        if q == -1:
            return self.power_product(i,p-1,-2)
        # A C = 1 + c B.
        return ((p-1,ONE),) + tuple((j,self.c[i]*a) for j,a in self.power_product(i,p-1,-1))

    def multiply(self, f, g):
        result={}
        for (x,a),(y,b) in product(f.items(),g.items()):
            assert not (x[4] and y[4])
            coeff = a*b
            for ((p,i),(q,j),(r,k)) in product(*(self.power_product(m,x[m],y[m]) for m in range(3))):
                dest=(p,q,r,x[3]+y[3],x[4]+y[4])
                result[dest]=result.get(dest,ZERO)+coeff*i*j*k
        return {key:coef for key,coef in result.items() if coef}

    def mul(self, *terms):
        ans=mono()
        for term in terms:
            ans=self.multiply(ans,term)
        return ans

    def shift_derivative(self, f, i):
        out={}
        for key, coef in f.items():
            p=key[i]
            if p>0:
                terms=((p-1,p*self.c[i]),(p+1,-p))
            elif p==-1:
                terms=((-2,2),)
            elif p==-2:
                terms=((-1,2*self.c[i]),(0,1))
            else:
                terms=()
            for k, scale_ in terms:
                dest=change(key,i,k)
                out[dest]=out.get(dest,ZERO)+coef*scale_
        return {key:coef for key,coef in out.items() if coef}

    def derivative(self, f, rate):
        time={change(key,3,key[3]-1):coef*key[3] for key,coef in f.items() if key[3]}
        return add(scale(rate,f),time,*(self.shift_derivative(f,i) for i in range(3)))

    def primitive(self, f, rate, description):
        """Return Q,d such that (d/dx+rate) Q = expanded(d) f."""
        current=f
        principal={}
        for i in range(3):
            top=max((key[i] for key in current),default=0)
            for power in range(top,1,-1):
                sub={change(key,i,power-1):coef/(1-power)
                     for key,coef in current.items() if key[i]==power}
                principal=add(principal,sub)
                current=add(current,scale(-1,self.derivative(sub,rate)))
            assert not any(key[i]>0 for key in current), (description, i, len(current))
        summands=[(principal,Counter())]
        constant_terms=[(key,coef,Counter()) for key,coef in current.items()
                        if not any(key[:3])]
        for i in range(3):
            for shift in range(4):
                b_key=change(change(KEY,i,-1),4,shift)
                c_key=change(b_key,i,-2)
                b=current.get(b_key,ZERO)
                c=current.get(c_key,ZERO)
                if b or c:
                    assert not any(key[3] and any(k<0 for k in key[:3]) for key in current)
                    inv, d = factor(rate**2-4*self.c[i])
                    beta=(rate*b-2*self.c[i]*c)*inv
                    gamma=(rate*c-2*b)*inv
                    summands.append((add(mono(beta,b_key),mono(gamma,c_key)),d))
                    constant_terms.append((change(KEY,4,shift),-gamma,d))
        assert all(sum(k<0 for k in key[:3])<=1 for key in current)
        for key, coef, denom in constant_terms:
            n=key[3]
            if not rate:
                summands.append((mono(coef/(n+1),change(key,3,n+1)),denom))
                continue
            for j in range(n,-1,-1):
                unit, extra=quotient_factors(((rate,n-j+1),))
                prefactor=unit*((-1)**(n-j))*(factorial(n)//factorial(j))
                summands.append((mono(coef*prefactor,change(key,3,j)),denom+extra))
        numerator, denom=combine(summands)
        assert self.derivative(numerator,rate)==scale(expanded(denom),f), description
        return numerator,denom

    def modes(self, i, j, rate):
        c,d=self.c[i],self.c[j]
        x,y=basis(i,1),basis(j,1)
        x2,y2,xy=basis(i,2),basis(j,2),self.mul(x,y)
        beta=(2*c+4*d)/3
        gamma=(4*c+2*d)/3
        # This is rate times P_rate. The caller corrects the sign for P_-rate.
        ans=add(scale(rate,self.mul(xy,add(x,y))),scale(beta,x2),
                scale(rate**2,xy),scale(gamma,y2),
                scale(rate*(2*c+d)/3,x),scale(rate*(c+2*d)/3,y),
                mono(2*(c-d)**2/9))
        return ans

    def bridge(self, i):
        a=self.c[i]
        decaying=add(basis(i,3),scale(-a,basis(i,1)))
        regular=add(scale(-15,basis(i,2)),mono(10*a),scale(2*a**2,basis(i,-1)),
                    scale(15,self.mul(decaying,add(mono(key=change(KEY,3,1)),
                                                     mono(key=change(KEY,4,i+1))))))
        unit, ds=quotient_factors(((a,3),))
        return regular,decaying,unit/8,ds


def convolution(a,b,cap):
    out=[ZERO]*(cap+1)
    for i, x in enumerate(a[:cap+1]):
        if not x:
            continue
        for j,y in enumerate(b[:cap+1-i]):
            if y:
                out[i+j]=out[i+j]+x*y
    return tuple(out)


def boundary(f, rate, c):
    """Extract the common-cutoff constant after the mark differentiations."""
    alphas=[0]*20
    alphas[0]=Fraction(1)
    for j in range(1,len(alphas)):
        alphas[j]=Fraction(int(j==1)-sum(alphas[k]*alphas[j-k] for k in range(1,j)),2*j+1)

    @lru_cache(None)
    def dimensionless_power(code, cap):
        aj=tuple(poly(a) for a in alphas[:cap+1])
        if code==0:
            return (ONE,)+(ZERO,)*cap
        if code==1:
            return aj
        if code==-1:
            d=list(convolution(aj,aj,cap))
            if cap:
                d[1]=d[1]-1
            out=[ONE]
            for j in range(1,cap+1):
                out.append(-sum((d[k]*out[j-k] for k in range(1,j+1)),ZERO))
            return tuple(out)
        if code==-2:
            return convolution(dimensionless_power(-1,cap),aj,cap)
        return convolution(dimensionless_power(code-1,cap),aj,cap)

    @lru_cache(None)
    def power(i, code, cap):
        values=dimensionless_power(code,cap)
        return tuple(v * c[i]**j for j,v in enumerate(values))

    @lru_cache(None)
    def exponential(j):
        return rate**j/factorial(j)

    total=ZERO
    for key,coef in f.items():
        assert not key[4]
        order=sum(k if k>=0 else {-1:-2,-2:-1}[k] for k in key[:3])-key[3]
        if order<0:
            continue
        cap=order//2
        assert cap<len(alphas)
        vals=(ONE,)+(ZERO,)*cap
        for i in range(3):
            vals=convolution(vals,power(i,key[i],cap),cap)
        value=sum((v*exponential(order-2*j) for j,v in enumerate(vals)),ZERO)
        total=total+coef*value
    return total


def evaluate(kappa):
    p,q,r=kappa
    c=((p*p+q*q-r*r)/4,(p*p+r*r-q*q)/4,(q*q+r*r-p*p)/4)
    ring=Ring(c)
    rates=dict(zip(EDGES,kappa))
    plus,minus,weights,slopes={}, {}, {}, {}
    for i,j in EDGES:
        k=rates[i,j]
        a,b=c[i],c[j]
        plus[i,j]=ring.modes(i,j,k)
        minus[i,j]=scale(-1,ring.modes(i,j,-k))
        unit,ds=quotient_factors(((k,1),(a-b,2),(a+2*b,1),(2*a+b,1)))
        weights[i,j]=(81*unit/8,ds)
        slopes[i,j]={i:-(8*a+4*b)/3,j:-(4*a+8*b)/3}

    groups={mask:[] for mask in range(8)}
    shared_bits={edge:1<<i for i,edge in enumerate(EDGES)}
    total_rate=sum(kappa,ZERO)
    theta_denom=sum((w[1] for w in weights.values()),Counter())
    theta_weight=2
    for w,_ in weights.values():
        theta_weight*=w
    gy=ring.mul(*(plus[edge] for edge in EDGES))
    for mask in groups:
        selection=[edge for edge in EDGES if mask&shared_bits[edge]]
        rate=total_rate-2*sum((rates[edge] for edge in selection),ZERO)
        fx=ring.mul(*(plus[edge] if edge in selection else minus[edge] for edge in EDGES))
        groups[mask].append((theta_weight*(-1)**len(selection),theta_denom,rate,fx,-total_rate,gy))
    for i in range(3):
        f,g,bw,bd=ring.bridge(i)
        a,b=[edge for edge in EDGES if i in edge]
        wa,da=weights[a]
        wb,db=weights[b]
        loops={edge:(ring.mul(minus[edge],plus[edge]),ring.mul(plus[edge],plus[edge]))
               for edge in (a,b)}
        for ma,mb in product((0,1),repeat=2):
            mask=ma*shared_bits[a]+mb*shared_bits[b]
            aa,bb=loops[a][ma],loops[b][mb]
            ra,rb=-2*ma*rates[a],-2*mb*rates[b]
            w=bw*wa*wb*(-1)**(ma+mb)
            den=bd+da+db
            groups[mask].append((w,den,ra,ring.mul(aa,f),rb,ring.mul(bb,g)))
            groups[mask].append((w,den,rb,ring.mul(bb,f),ra,ring.mul(aa,g)))

    endpoints=[]
    for mask,terms in groups.items():
        print(f"evaluating reflection subset {mask}", flush=True)
        selection=[edge for edge in EDGES if mask&shared_bits[edge]]
        rate=-2*sum((rates[edge] for edge in selection),ZERO)
        moving, fixed=[],[]
        for weight,den,rx,fx,ry,gy in terms:
            assert rx+ry==rate
            ax,dx=ring.primitive(fx,rx,('inner',mask))
            cy,dy=ring.primitive(gy,ry,('outer-fixed',mask))
            moving.append((scale(weight,ring.mul(ax,gy)),den+dx))
            fixed.append((scale(weight,ring.mul(ax,cy)),den+dx+dy))
        moving,den=combine(moving)
        assert all(min(key[:3])>=0 for key in moving), ('fixed pole after moving endpoint',mask)
        moving,extra=ring.primitive(moving,rate,('outer-moving',mask))
        joint,den=combine(fixed+[(scale(-1,moving),den+extra)])
        for i in range(3):
            explicit={change(key,4,0):value for key,value in joint.items() if key[4]==i+1}
            diff=add(ring.shift_derivative(joint,i),explicit)
            multiplier=[(scale(unit,scale(slopes[edge][i],joint)),ds)
                        for edge in selection if i in edge
                        for unit,ds in [factor(rates[edge])]]
            joint,extra=combine([(diff,Counter())]+multiplier)
            den+=extra
        joint={key:value for key,value in joint.items() if not key[4]}
        constant=boundary(joint,rate,c)
        endpoints.append((mono(constant),den))
        print(f'reflection subset {mask}: {len(joint)} basis terms, '
              f'{len(constant.terms)} endpoint numerator monomials',flush=True)

    targets=[]
    for i in range(3):
        divisors=[(c[i]-c[j],1) for j in range(3) if j!=i]
        divisors.extend((c[i]+c[j],1) for j in range(3) if j!=i)
        unit,den=quotient_factors(divisors)
        # (4c_i^2)^(3/2)/(27*product_j(4c_i^2-4c_j^2)).
        targets.append((mono(unit*c[i]**3/54),den))
    if all(len(x.terms)==1 and (0,0,0) in x.terms for x in kappa):
        result,den=combine(endpoints)
        assert not den
        print('exact specialized integral:',result[KEY].terms[(0,0,0)],flush=True)
    residual,_=combine(endpoints+[ (scale(-1,f),den) for f,den in targets ])
    assert not residual, ('endpoint identity failed', len(residual.get(KEY,ZERO).terms))
    print('Exact endpoint identity: I = [eta_0,eta_1,eta_2] z^(3/2) / 27',flush=True)


if __name__=='__main__':
    if len(sys.argv)==4:
        evaluate(tuple(poly(Fraction(a)) for a in sys.argv[1:]))
    else:
        variables=tuple(Polynomial({tuple(int(i==j) for j in range(3)):1}) for i in range(3))
        evaluate(variables)
