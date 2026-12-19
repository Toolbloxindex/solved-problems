"""Exact verifier for both bounds. All arithmetic on certificate values is integral or rational."""
from array import array
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
import json
import lzma
import multiprocessing
import sys

HERE = Path(__file__).resolve().parent
D = 10**15
FREQ = [314*D//100, 25*D, 30*D, 55*D//2, 23*D, 143*D//4]
SMALL, BIG = 384*D//1000, 395*D//1000
VCAP = 63*D//10000
MCAP = Q(45, 10000)
BUDGET = Q(380685, 10**6)
EPS = Q(77, 10**6)
ETA = Q(4, 10**6)
BASE = 1 << 80
ERR = Q(1, 10**14)


def check(test, why):
    if not test:
        raise ValueError(why)


def ceil(x):
    return -((-x.numerator)//x.denominator)


def integer_tree(x):
    if type(x) is dict:
        return all(integer_tree(y) for y in x.values())
    if type(x) is list:
        return all(integer_tree(y) for y in x)
    return type(x) is int


def load_data(path):
    with lzma.open(path, 'rt', encoding='ascii') as f:
        data = json.load(f, parse_float=reject, parse_constant=reject)
    check(integer_tree(data), 'noninteger data')
    return data


def reject(value):
    raise ValueError(value)


@lru_cache(maxsize=96)
def trig(t, n):
    u = Q(t, D*n)
    check(0 < u <= Q(1, 2) and 20*(n+1)*ERR.denominator <= BASE, 'phase')
    check(u**23 * BASE < factorial(23), 'Taylor error')
    c = int(BASE*sum((-u*u)**j / factorial(2*j) for j in range(12)))
    s = int(BASE*u*sum((-u*u)**j / factorial(2*j+1) for j in range(12)))
    a, b = BASE, 0
    table = [a]
    for j in range(1, 2*n+2):
        a, b = (a*c-b*s) >> 80, (b*c+a*s) >> 80
        table.append(a)
        if j == n:
            sine = b
    return table, sine


def cubic(a, b, c, d):
    return (18*b, 15*b+6*c-2*a-d, 6*b+15*c-a-2*d, 18*c)


def controls(values):
    return [cubic(values[j-1] if j else values[1], values[j],
                  values[j+1], values[j+2]) for j in range(len(values)-2)]


def split(v):
    a,b,c,d = v
    m = a+3*b+3*c+d
    return (8*a,4*(a+b),2*(a+2*b+c),m), (m,2*(b+2*c+d),4*(c+d),8*d)


def pos_sum(v, depth=2):
    if min(v) >= 0:
        return sum(v)
    if max(v) <= 0:
        return 0
    if depth == 0:
        return sum(max(q,0) for q in v)
    l,r = split(v)
    return (pos_sum(l,depth-1)+pos_sum(r,depth-1)+15)//16


def abs_low(v, err):
    return max(0, min(v)-err, -max(v)-err)


def pair_cuts(X, pairs, n, d, H):
    # The smooth functions use H as well. Split before adding to their controls.
    scale = H//D
    width = n//d
    check(width in (2,4,8,16) and scale%(16*width**3)==0, 'pair grid')
    def add(i, v):
        parts = [v]
        while len(parts)<width:
            parts = [tuple(x//8 for x in z) for w in parts for z in split(w)]
        for t, w in enumerate(parts):
            j = width*i+t
            X[j] = tuple(x+y for x,y in zip(X[j],w))

    for i,j,*a in pairs:
        check(min(i,j)>=0 and i+j+2<=2*d and len(a)==4 and min(a)>=0, 'pair')
        v = tuple(scale*q for q in a)
        add(i,v)
        add(j,v)
        for k,w in enumerate(split(v)):
            add(i+j+k,tuple((-x)//16 for x in w))


def add_samples(acc, tab, factor):
    if factor:
        for i, v in enumerate(tab):
            acc[i] += factor*v


def cost_of_lift(r, n, terms, weights, residuals, errors, G, G0, H):
    B = r['B']
    # Bound the largest eigenvalue of the weighted Gram matrix by its Frobenius norm.
    norm2 = Q(0)
    for i, p in enumerate(weights):
        for j in range(i+1):
            if p and weights[j]:
                entry = sum(Q(x*y,w) for x,y,(_,w,_,_) in zip(B[i],B[j],terms) if x*y)
                norm2 += (1 if i==j else 2)*p*weights[j]*entry**2
    S = Q(1+isqrt(int(norm2)), D**2)
    check(S < 1, 'matrix norm')
    squares = [0]*n
    for p, values, error in zip(weights, residuals, errors):
        if not p:
            continue
        e = ceil(18*BASE*error)
        for j, v in enumerate(controls(values)):
            squares[n-1-j] += p*(max(map(abs,v))+e)**2
    # Residual scale is 18*BASE*D^2. G and G0 use H.
    ratio = EPS*H*H / ((1-S)*D*(18*BASE*D**2)**2)
    num, den = ratio.numerator, ratio.denominator
    e0 = int(H*ETA)
    total = peak = 0
    for j, sq in enumerate(squares):
        lift = max(0, -((-num*sq)//(den*(G0[j]+e0))) - G[j])
        total += lift*min((j+1)*BUDGET.denominator,n*BUDGET.numerator)
        peak = max(peak, lift)
    return min(Q(total, 2*n*n*H*BUDGET.denominator),
               Q(peak,H)*(BUDGET-Q(1,4)))


def evaluate(r, n, mlo=Q(0), mhi=Q(0), G0=None):
    guard = G0 is not None
    d = r['d']
    check(d > 0 and n%d == 0 and n >= 100, 'mesh')
    a, c, h, b = r['abcd']
    check(c <= 0 and mlo <= mhi, 'moment')
    left = min((a+c*(Q(2,3)+m*m/2)+b*m)/D for m in (mlo,mhi))
    waves, chords = r['waves'],r['chords']
    if guard:
        check(b == 0 and not r['goals'] and len(G0) == n, 'guard')
        check(all(z[0] in FREQ and z[3] == 0 for z in chords), 'guard chord')
        check(all(w > 0 and v == 0 for _,w,_,v in waves), 'guard wave')
        B = r['B']
        weights = [z[4] for z in chords]+[(-c+1)//2]
        check(len(B) == len(weights) and all(len(line)==len(waves) for line in B), 'shape')
        residuals = [[0]*(n+2) for _ in chords]+[[4*BASE*D**2]*(n+2)]
        errors = [Q(0)]*len(weights)
    X = [0]*(2*n+2)
    W = [0]*(n+2)
    Z = [0]*(n+2)
    ex = ew = ez = Q(0)

    def allowance(t):
        return ERR+Q(t,D*n)**4/24

    for i, (t,w,u,v) in enumerate(waves):
        check(w >= 0, 'wave sign')
        tab, sn = trig(t,n)
        si = (Q(abs(sn),BASE)+ERR)*D/t
        left -= Q(w,D)*(si*si+Q(u*u+v*v,D*D))
        cx,cw,cz = -2*w,-4*w*u,-4*w*v*t
        add_samples(X,tab,cx)
        add_samples(W,tab[:n+2],cw)
        add_samples(Z,tab[:n+2],cz)
        err = allowance(t)
        ex += abs(cx)*err
        ew += abs(cw)*err
        ez += abs(cz)*err
        if guard:
            for j,line in enumerate(B):
                if weights[j] and line[i]:
                    coeff = -2*t*line[i]
                    add_samples(residuals[j],tab[:n+2],coeff)
                    errors[j] += abs(coeff)*err

    for j,(t,l,rgt,R,p,q,s) in enumerate(chords):
        check(l<=rgt and min(R,p,q,s)>=0, 'chord sign')
        tab,sn = trig(t,n)
        si = max(Q(0),Q(abs(sn),BASE)-ERR)*D/t
        left += Q(p,D)*(si*si+Q(l*rgt-R*R,D**2))+Q(q*l-s*rgt,D**2)
        cx,cw = 2*p,2*(p*(l+rgt)+D*(q-s))
        add_samples(X,tab,cx)
        add_samples(W,tab[:n+2],cw)
        err = allowance(t)
        ex += abs(cx)*err
        ew += abs(cw)*err
        if guard and p:
            add_samples(residuals[j],tab[:n+2],2*t*D)
            errors[j] += 2*t*D*err

    for t,R,w in r['goals']:
        check(w>=0, 'goal')
        tab,_ = trig(t,n)
        left += Q(w*R,D**2)
        add_samples(Z,tab[:n+2],2*w*t*D)
        ez += 2*w*t*D*allowance(t)

    # Common scale for all three kernels, including cubic control denominators.
    unit = 60*D**3*BASE*n*n
    H = 18*unit
    X = controls([x*(unit//(BASE*D)) + 2*(a*n*n+c*i*i)*(unit//(D*n*n))
                  for i,x in enumerate(X)])
    W = controls([x*(unit//(BASE*D**2)) + h*(unit//D) for x in W])
    ex = ceil(ex*H/D)
    ew = ceil(ew*H/D**2)
    ez = ceil(ez*H/D**3)
    steps = [0]*(2*n+1)
    for k,j,w in r['sub']:
        check(w>=0 and 2<=k<=6 and j>=0 and k*(j+1)<=2*d, 'cut')
        i0,i1 = j*(n//d),(j+1)*(n//d)
        z = 2*w*(H//D)
        steps[i0] += k*z
        steps[i1] -= k*z
        steps[k*i0] -= z//k
        steps[k*i1] += z//k
    shift = 0
    for i,v in enumerate(X):
        shift += steps[i]
        if shift:
            X[i] = tuple(x+shift for x in v)
    if 'pair' in r:
        pair_cuts(X,r['pair'],n,d,H)
    form = sum(2*pos_sum(v)-sum(v) for v in W)
    left -= Q(form+4*n*ew,8*n*H)
    G = [abs_low(X[i],ex)+abs_low(X[2*n-1-i],ex) for i in range(n)]
    if b or ez:
        check(not guard, 'nonzero odd kernel')
        Z = controls([x*(unit//(BASE*D**3)) + 4*b*(unit//D) for x in Z])
        value = sum(x+y+max(abs(x)+abs(y),abs(z))
                    for i in range(n) for x,y,z in zip(X[i], X[2*n-1-i][::-1], Z[n-1-i][::-1]))
        T = Q(value,8*n*H)+Q(2*ex+ez,H)
    else:
        T = Q(sum(pos_sum(v) for v in X),4*n*H)+Q(2*ex,H)
    check(T>0, 'kernel integral')
    cost = Q(0)
    if guard:
        cost = cost_of_lift(r,n,waves,weights,residuals,errors,G,G0,H)

    return left,T,cost,G


MESH = 2400
LOWER = Q(38068489175,10**11)
RECORD_LOW = Q(38068352,10**8)


def preliminary(base):
    for k in ('odd1','odd2','V3'):
        check(not base[k]['chords'], 'premature chord')
    for k,r in base.items():
        if k != 'V3':
            check(not r['goals'], 'premature goal')
    for t,R,w in base['V3']['goals']:
        check(t == FREQ[0] and R<=VCAP, 'conditional frequency')
    for k,x,y in (('low',0,SMALL),('high',BIG,D),('pre',SMALL,BIG)):
        for t,l,h,R,p,q,s in base[k]['chords']:
            check(t==FREQ[0] and l<=x and y<=h and R>=VCAP, 'chord domain')
    check(base['pre']['abcd'][3]==0 and all(v==0 for t,w,u,v in base['pre']['waves']),
          'pre odd part')
    for k in ('odd1','odd2','V3','low','high','pre'):
        n = dict(V3=7000,high=5400,low=6000).get(k,MESH)
        lo,hi = {'odd1':(MCAP,Q(1,20)), 'odd2':(Q(1,20),Q(1))}.get(k,(-MCAP,MCAP))
        left,T,_,G = evaluate(base[k],n,lo,hi)
        margin = left-BUDGET*T
        if k=='pre':
            margin += EPS-BUDGET*ETA/2
        check(margin>0, 'preliminary '+k)
        print(k, 'margin in trillionths, rounded down', (margin*10**12)//1)
    return G


def certify_row(r):
    a,T,cost,_ = evaluate(r,MESH,G0=COMMON)
    constant = ((a-LOWER*T-cost)*D**3)//1
    square,linear = [0]*6,[0]*6
    for t,l,h,R,p,q,s in r['chords']:
        i = FREQ.index(t)
        square[i] -= p
        linear[i] += p*(l+h)+D*(q-s)
        constant -= p*l*h+D*(q*l-s*h)
    return constant,square,linear


def cover(node, box, rows):
    check(type(node) is list and node, 'tree')
    if type(node[0]) is int:
        j,m,first,second = node
        check(0<=j<6, 'dimension')
        low,high = box[j]
        check(low<m<high, 'split')
        a,b = box.copy(),box.copy()
        a[j],b[j] = (low,m),(m,high)
        n1,k1,v1 = cover(first,a,rows)
        n2,k2,v2 = cover(second,b,rows)
        return n1+n2,max(k1,k2),min(v1,v2)
    total = mass = 0
    p,q = [0]*6,[0]*6
    for i,w in node:
        check(0<=i<len(rows) and w>0, 'mixture')
        c,a,b = rows[i]
        total += c*w
        mass += w
        for j in range(6):
            p[j] += w*a[j]
            q[j] += w*b[j]
    for j,ends in enumerate(box):
        check(p[j]<=0, 'concavity')
        total += min((p[j]*x+q[j])*x for x in ends)
    check(total>0, 'nonpositive leaf')
    return 1,len(node),Q(total,D**3*mass)


def lower_bound():
    global COMMON
    check(RECORD_LOW<LOWER<BUDGET, 'lower comparison')
    base,guards,tree = load_data(HERE/'lower.xz')
    COMMON = preliminary(base)
    trig.cache_clear()
    with multiprocessing.get_context('fork').Pool(4) as pool:
        rows = pool.map(certify_row,guards,chunksize=1)
    box = [(SMALL,BIG)]+[(-D,D)]*5
    leaves,size,margin = cover(tree,box,rows)
    print(len(rows),'rows,',leaves,'leaves, largest mixture',size)
    print('Minimum normalized margin in units of 10^(-18), rounded down', (margin*10**18)//1)
    print('Certified lower bound', LOWER, 'gain at least', LOWER-RECORD_LOW, flush=True)


N = 3506176
DEN = 1 << 53
PEAK = 54167998630051383848934264537427681368
SHIFT = -1286862
UPPER = Q(6770999828756422981116783067178460171,
          17778424443623249800088419431249608704)
RECORD_HIGH = Q(6770999828756424029819547100524133649,
                17778424443623249800088419431249608704)


def multiply(left, right):
    """Multiply equally long, little endian sequences of 64 bit limbs."""
    import ctypes as ct
    n = len(left)
    check(n == len(right) and n > 0, 'integer sizes')
    try:
        gmp = ct.CDLL('libgmp.so.10')
        if ct.c_int.in_dll(gmp, '__gmp_bits_per_limb').value != 64 or ct.sizeof(ct.c_long)!=8:
            raise OSError('incompatible limbs')
        mul = gmp.__gmpn_mul_n
    except (OSError, ValueError, AttributeError):
        product = int.from_bytes(left,'little') * int.from_bytes(right,'little')
        out = array('Q')
        out.frombytes(product.to_bytes(16*n,'little'))
        return out
    mul.argtypes = [ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_long]
    mul.restype = None
    out = array('Q',[0])*(2*n)
    mul(out.buffer_info()[0],left.buffer_info()[0],right.buffer_info()[0],n)
    return out


def upper_bound():
    check(sys.byteorder=='little' and array('Q').itemsize==8, 'expected little endian uint64')
    with lzma.open(HERE/'upper.xz','rb') as f:
        h = array('Q')
        h.frombytes(f.read(8*N+1))
    check(len(h)==N and max(h)<=DEN and 2*sum(h)==N*DEN, 'heights and mass')
    check(N*DEN**2 < (1<<128), 'digit width')
    a = array('Q',[0])*(2*N)
    b = array('Q',[0])*(2*N)
    for i,x in enumerate(h):
        a[2*(N-1-i)] = x
        b[2*i] = DEN-x
    product = multiply(a,b)
    check(product[-1]==product[-2]==0, 'extra coefficient')
    maximum = -1
    for j in range(2*N-1):
        m = product[2*j]+(product[2*j+1]<<64)
        if m > maximum:
            maximum,k,ties = m,j+1-N,1
        elif m==maximum:
            ties += 1
    check((maximum,k,ties)==(PEAK,SHIFT,1), 'maximum or multiplicity')
    direct = sum(h[i]*(DEN-h[i+k]) for i in range(max(0,-k),min(N,N-k)))
    check(maximum==direct, 'direct sum')
    value = Q(2*maximum,N*DEN**2)
    check(value==UPPER and value<RECORD_HIGH, 'upper comparison')
    print(2*N-1, 'overlap knots, unique maximum', maximum, 'at shift', k)
    print('Certified upper bound', value, 'gain', RECORD_HIGH-value)


if __name__ == '__main__':
    lower_bound()
    upper_bound()
    print('PASS')
