"""Exact certificates for PROOF.md. Requires only the Python standard library."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, lcm


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def rat(s):
    return [Q(x) for x in s.split()]


def bernstein_row(v):
    """Unnormalized Bernstein coefficients from power coefficients."""
    d = len(v) - 1
    return [sum(v[j] * comb(d-j, i-j) for j in range(i+1))
            for i in range(d+1)]


class Poly:
    """Rational univariate polynomials in ascending order."""

    def __init__(self, a):
        if isinstance(a, Poly):
            self.c = a.c
            return
        if isinstance(a, (int, Q)):
            a = [a]
        self.c = list(a) or [0]
        while len(self.c) > 1 and not self.c[-1]:
            self.c.pop()

    def __add__(self, b):
        v, w = self.c, Poly(b).c
        c = [0]*max(len(v), len(w))
        for x in (v, w):
            for i, t in enumerate(x):
                c[i] += t
        return Poly(c)

    __radd__ = __add__

    def __neg__(self):
        return Poly([-x for x in self.c])

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        v, w = self.c, Poly(b).c
        a = [0]*(len(v)+len(w)-1)
        for i, t in enumerate(v):
            if t:
                for j, s in enumerate(w):
                    if s:
                        a[i+j] += t*s
        return Poly(a)

    __rmul__ = __mul__

    def __pow__(self, k):
        check(isinstance(k, int) and k >= 0, 'exponent')
        a = Poly(1)
        x = self
        while k:
            if k % 2:
                a = a*x
            k //= 2
            if k:
                x = x*x
        return a

    def integral(self):
        return Poly([0]+[Q(t, i+1) for i, t in enumerate(self.c)])

    def total(self):
        return sum(self.integral().c)

    def __call__(self, t):
        a = 0
        for c in reversed(self.c):
            a = a*t+c
        return a

    def positive(self, name, depth=0):
        den = lcm(*(x.denominator for x in self.c))
        v = [int(x*den) for x in self.c]
        if min(bernstein_row(v)) > 0:
            return 1
        check(depth < 12, name)
        left = Poly([c << (len(v)-i-1) for i, c in enumerate(v)])
        right = left(1+X)
        return left.positive(name, depth+1) + right.positive(name, depth+1)


X = Poly([0, 1])


def tay(n):
    return Poly([Q((-1)**i, factorial(i)) for i in range(n+1)])


def density(v):
    check(min(v) >= 0, 'density')
    n = len(v)-1
    return sum(c*comb(n, i)*X**i*(1-X)**(n-i) for i, c in enumerate(v))


def powers(t, n):
    a = [1]
    for _ in range(n):
        a.append(a[-1]*t)
    return a


def li_upper(a, b, point, poly, c, bound, published=False, fee=Q('1.11')):
    """Exact majorant for the continuum of step queries."""
    g = a + (b-a)*X
    jms = 1-point-poly.total()
    check(1 < a < b < 3 and jms > 0 and point > 0, 'primal distribution')
    check(fee*jms+point*a+(poly*g).total() < bound, 'facility payoff')
    n = 20
    pg = powers(g, n)
    moment = [point*a**k+(poly*power).total()
              for k, power in enumerate(pg)]
    series = tay(n)
    upper = Poly([x*t for x, t in zip(series.c, moment)])
    eg = series(g)
    ea = series(a)
    const = bound-c*jms-point*a*ea-(poly*g*eg).total()
    lo = tay(n+1)
    plus = point*lo(a)+(poly*lo(g)).total()
    jump = point*(3-a)*ea+(poly*(3-g)*eg).integral()
    # q = 0 and q = 1/b delimit the concave part.
    for q in (0, Q(1, b)):
        check((1-q)*const+plus-upper(q)-jump(1) > 0, 'outer query')
    if published:
        val = c*jms+1-jms+2*plus
        check(Q('1.48799258') < val < bound, 'printed mixture at zero')
    # Substitute q = 1/g, clear g**n.
    cert = (g-1)*pg[n-1]*const + pg[n]*(plus-jump)
    cert -= sum(pg[n-k]*t for k, t in enumerate(upper.c))
    return cert.positive('middle queries')


def li_lower(a, b, opening, dens, c, target, augmentation=False):
    """Verify one dual distribution against every scaling and the extra row."""
    q = Q(1, a) + (Q(1, b)-Q(1, a))*X
    mass = ((1-q)*dens).total()
    flat = 1-opening-mass
    total = dens.total()
    check(0 < opening < 1 and flat >= 0 and 2*flat >= total, 'dual mass')
    if augmentation:
        s = Q((1-opening)*(c-1), opening)
        check(1 < s < 2, 'critical scaling')
        check(1+opening*(Q('1.11')+log_near_one(s, 8)) > target,
              'dual augmented row')
    else:
        check(Q('1.11')*opening+c*(1-opening) > target, 'dual extra row')
    check(4*opening > target, 'large scaling')
    n = 25
    ex = tay(n)
    smooth = Poly([d*(dens*(q**k)).total() for k, d in enumerate(ex.c)])
    base = opening*X+flat-target+smooth
    base += ex*(2*flat+X*mass-total)
    tail = total-dens.integral()
    znum = (X-a)*Q(b, b-a)
    k = len(tail.c)-1
    xp = powers(X, k)
    zp = powers(znum, k)
    mid = sum(t*zp[i]*xp[k-i] for i, t in enumerate(tail.c))
    count = 0
    if augmentation:
        h = Q(9, 8)
        check(h < a and 1+opening*h > target, 'slope cutoff')
        extra = Q(1, 200)
        check(opening*Q(1, 112) < extra and 2-opening > target+extra,
              'scaling slack')
        count += (base+ex*(3-X)*total-extra)(1+(h-1)*X).positive('early scalings')
    for l, h, p in ((1, a, base+ex*(3-X)*total),
                    (a, b, base*xp[k]+ex*(3-X)*mid), (b, 4, base)):
        count += p(l+(h-l)*X).positive('dual scalings')
    return count


def game():
    # Density coefficients in the normalized Bernstein basis.
    rows = [
        ('1.78 1.477228949848 2.020249704002 0.501484614143 '
         '0.435958650158 1.48790770 1.48790771',
         '0.319011301810 0.310303778121 0.304035651186 0.299857812309 '
         '0.297594921148 0.297176842928 0.298646688659 0.302157507933 0.308105267784',
         '0 0.014259960532 0.031992503718 0.054082186236 0.081688386696 '
         '0.116309572258 0.160039219029 0.215503514978 0.286744140832 '
         '0.378829441193 0.500019277255 0.661626331142 0.883035987053 '
         '1.194817569090 1.664573266479'),
        ('1.7764 1.478463995410 2.018844872088 0.502399477239 '
         '0.433507071517 1.48751088 1.48751089',
         '0.316747342746 0.308170315888 0.301988411482 0.297861577211 '
         '0.295618475251 0.295190448357 0.296619060708 0.300053236187 0.305876963661',
         '0 0.014112791933 0.031650401222 0.053482229281 0.080746324340 '
         '0.114914373739 0.158034194231 0.212685600884 0.282807365559 '
         '0.373368722322 0.492402195502 0.650946207240 0.867800868398 '
         '1.172624550508 1.630473728533')]
    for args, pri, dual in rows:
        c, a, b, point, opening, lo, hi = rat(args)
        check(Q('1.4875') < lo < hi < Q('1.488'), 'game window')
        m = li_upper(a, b, point, density(rat(pri)), c, hi)
        n = li_lower(a, b, opening, density(rat(dual)), c, lo)
        print('Profile game', c, lo, hi, 'leaves', m, n)
    a, b, point, d = rat('1.479311 2.016569 0.503357 0.560365')
    k = li_upper(a, b, point, Poly(d*(b-a)), Q('1.78'), Q('1.48799259'), True)
    print('Printed parameters checked, leaves', k)


# Sparse quadrivariate rational polynomials with one common denominator.
ZERO = (0, 0, 0, 0)


class Box:
    def __init__(self, value=0, den=1):
        if isinstance(value, Box):
            self.w, self.den = value.w, value.den
        elif isinstance(value, dict):
            self.w = {k: v for k, v in value.items() if v}
            self.den = den
        else:
            self.w = {ZERO: value.numerator} if value else {}
            self.den = value.denominator

    def __add__(self, rhs):
        b = Box(rhs)
        den = lcm(self.den, b.den)
        v = {}
        for term in (self, b):
            f = den // term.den
            for key, c in term.w.items():
                v[key] = v.get(key, 0) + f*c
        return Box(v, den)

    __radd__ = __add__

    def __neg__(self):
        return Box({key: -v for key, v in self.w.items()}, self.den)

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, lhs):
        return (-self) + lhs

    def __mul__(self, rhs):
        b = Box(rhs)
        v = {}
        for (i, j, k, l), c in self.w.items():
            for (p, q, r, s), d in b.w.items():
                key = i+p, j+q, k+r, l+s
                v[key] = v.get(key, 0) + c*d
        return Box(v, self.den*b.den)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Box(1)
        for _ in range(n):
            out = out*self
        return out

    def bern(self):
        shape = tuple(max(k[i] for k in self.w)+1 for i in range(4))
        v = [self.w.get(k, 0) for k in product(*(range(d) for d in shape))]
        for axis in range(4):
            v = transform(v, shape, axis, bernstein_row)
        return shape, v


def transform(v, shape, axis, func):
    stride = 1
    for d in shape[axis+1:]:
        stride *= d
    size = stride*shape[axis]
    out = [0]*len(v)
    for i in range(0, len(v), size):
        for j in range(i, i+stride):
            out[j:j+size:stride] = func(v[j:j+size:stride])
    return out


def half(v, right):
    """Integer-scaled restriction of unnormalized Bernstein data."""
    if right:
        v = v[::-1]
    d = len(v)-1
    a = [sum(v[j]*comb(d-j, i-j) for j in range(i+1)) << (d-i)
         for i in range(d+1)]
    return a[::-1] if right else a


def box_leaves(shape, v, depth=0):
    if min(v) >= 0:
        return 1
    check(depth < 28, ('subdivision', shape, min(v)))
    axis = depth % 4
    if shape[axis] == 1:
        return box_leaves(shape, v, depth+1)
    return sum(box_leaves(shape, transform(v, shape, axis,
                          lambda row: half(row, side)), depth+1)
               for side in (False, True))


def comparison():
    v, u, z, r = (Box({tuple(int(i == j) for j in range(4)): 1})
                  for i in range(4))
    cap = Q(1, 2)-Q(1, 3)*v+Q(1, 8)*v**2-Q(1, 30)*v**3+Q(1, 144)*v**4
    p = Q(1, 4)+(cap-Q(1, 4))*z
    w = (1-v)*u
    y = v+w
    D = 1+v
    N = 1+3*v-2*v*p+2*p*w*D
    E = 20-11*p
    muD = N-D-2*p*y*D
    lam = Q(1, 2)-Q(1, 3)*v
    eps = lam*p*w*w
    B = (2-lam)*p*w*w
    H = [Q(2, 5)-Q(4, 5)*v*v*(1-v)**2, Q(4, 15)]
    d = [Q(13, 25), Q(2, 5)]
    for s in range(2):
        C = 1-s*p
        b = (2-s)*p*y
        kE = (1-s)*5*p
        LD = ((C-b)*D-muD)*r+eps*D
        KE = (C+B-b*r)*E-kE
        GD = N*(1-r)
        T = (C*H[s]-b)*r+B
        tests = [D*KE-d[s]*GD*E, KE*LD+T*GD*E]
        for j in range(2):
            tests.append((KE-E*H[j]+d[j]*kE)*(1-p*r)
                         -d[j]*E*p*(1-r)*(r-s))
        for x in ((1-v)*r, (1-v)+v*r):
            tests.append((((C-b)*D-muD)*x+eps*D)*(1-p*x)-C*D*p*x*(1-x))
        for i, t in enumerate(tests):
            shape, co = t.bern()
            leaves = box_leaves(shape, co)
            counts = ((1, 20, 10, 1, 9, 1), (4, 1, 7, 3, 1, 1))
            sizes = [(13, 3, 3, 2), (20, 5, 4, 3)]
            sizes += [(16, 3, 4, 3)]*2 + [(14, 3, 3, 3)]*2
            check(leaves == counts[s][i] and shape == sizes[i], "leaf table")
            print('Comparison', s, i, shape, leaves)


def constants():
    u, v = rat('0.46305551336 0.46305551337')
    check(u < 2*tay(25)(1+u) and 2*tay(24)(1+v) < v, 'root signs')
    check(u < v and 1+v < Q('1.4875'), 'ratio')
    check(2*tay(20)(Q(1)) < Q(3, 4), 'slope range')
    check(Q('0.23000')**2*(1+v)**2 < u**4*(2+u), 'general coefficient')
    check(Q('0.56009')**2 < u*u*(1+u) < v*v*(1+v) < Q('0.56010')**2,
          'bounded range coefficient')
    t = Q('0.43')
    check(t < u and 2*tay(19)(1+t+Q(t*t, 2)) > t, 'left endpoint')
    check(2*t**4 > Q('0.182')**2*(1+t)**2 and 8 < 49*t*t,
          'finite numerator and denominator')
    check(Q('0.182')-8*Q('0.00001') > Q('0.18'), 'finite slack')
    delta = Q(1, 10**7)
    check((Q(3, 2)+8*delta)*(1+delta) < Q(3, 2)+100*delta, 'roundoff')
    check(Q(1, 2)+Q(1, 4-delta)+Q(delta, 8) < 1, 'cover error')
    print('Threshold between', 1+u, 'and', 1+v)


def identities():
    # The quadratic that bounds kappa, and the common tangent drift.
    p = X
    E = 20-11*p
    k = 5*p
    check((4*k*E-p*(E+k)**2-4*p*p*(5-9*p)).c == [0], 'kappa')
    V, Y, P, A = (Box({tuple(int(i == j) for j in range(4)): 1})
                  for i in range(4))
    a = A+2*P*(Y-V)
    drift = 1+3*Y-(1+Y)*a-2*P*Y
    drift -= 1+3*V-(1+V)*A-2*P*V
    drift -= (3-A-(4+2*V)*P)*(Y-V)-2*P*(Y-V)**2
    check(not drift.w, 'tangent identity')
    r, y, p, d = V, Y, P, A
    for s in range(2):
        residue = r*(2*p*y*d+2*p*y)+p*s*(1-y*r)*(d+1)
        residue -= (r*(2-s)*p*y+p*s)*(d+1)
        check(not residue.w, 'client identity')
    # Substitute x = 1/H. Check the gain coefficient after clearing 1+x.
    check((1-3*X*(1+X)-(1-4*X)*(1+X)-X**2).c == [0], 'range rounding')
    # Half-interval transform checked independently on every input monomial.
    for d in range(20):
        for j in range(d+1):
            v = [0]*j+[1]+[0]*(d-j)
            for right in (False, True):
                h = half(v, right)
                p = sum(a*X**i*(1-X)**(d-i) for i, a in enumerate(h) if a)
                z = X+int(right)
                check((p-z**j*(2-z)**(d-j)).c == [0], 'halving identity')


def subset_instance(m, k, t):
    n = comb(m, k)
    price = Q(t*n*k, m)
    check(1 <= k <= m and 0 < t < 2, 'subset parameters')
    check(price == t*comb(m-1, k-1), 'dual budget')
    check(1+t <= 3 and Q(m*price, k)+n == n*(1+t), 'dual price')
    return n, price


def large_gap():
    m, k, s = 400000000, 24191, 24192
    t = Q('0.46305551336')
    n, price = subset_instance(m, k, t)
    # Exact successive binomial differences on the two sides.
    unserved = comb(m-s, k)
    check(2*comb(m-s-1, k-1) < price < 2*comb(m-s, k-1), 'minimum')
    check(2*unserved*k < price*(m-s) and price*(m-s+1-k) < 2*unserved*k,
          'neighbor ratios')
    ip = n+s*price+2*unserved
    lp = n*(1+t)
    check(Q('1.46302750')*lp < ip < Q('1.46302751')*lp, 'large gap')
    print('Exact symmetric instance', m, k, s, 'gap in (1.46302750,1.46302751)')


def family(m, k, t):
    n, price = subset_instance(m, k, t)
    C = list(combinations(range(m), k))
    check(len(C) == n, 'client count')
    V = range(m+n)
    D = [[0 if i == j else 2 for i in V] for j in V]
    for j, S in enumerate(C):
        for i in range(m):
            D[i][m+j] = D[m+j][i] = 1 if i in S else 3
    for i, j in product(V, repeat=2):
        check(D[i][j] == D[j][i] and D[i][j] >= 0 and
              (D[i][j] == 0) == (i == j), 'metric')
        check(all(D[i][j] <= D[i][r]+D[r][j] for r in V), 'triangle')
    d = [row[:m] for row in D[m:]]
    x = [[Q(int(i in S), k) for i in range(m)] for S in C]
    y = [Q(1, k)]*m
    dual = [[t*int(i in S) for i in range(m)] for S in C]
    for j in range(n):
        check(sum(x[j]) == 1, 'client demand')
        for i in range(m):
            check(0 <= x[j][i] <= y[i] <= 1, 'capacity')
            check(0 <= dual[j][i] and 1+t <= d[j][i]+dual[j][i], 'dual')
    for i in range(m):
        check(sum(row[i] for row in dual) == price, 'price')
    lp = price*sum(y)+sum(a*b for r, s in zip(x, d) for a, b in zip(r, s))
    check(lp == n*(1+t), 'LP equality')
    costs = []
    for size in range(1, m+1):
        for T in combinations(range(m), size):
            value = size*price+sum(min(row[i] for i in T) for row in d)
            check(value == size*price+n+2*comb(m-size, k), 'integer objective')
            costs.append(value)
    gap = Q(min(costs), lp)
    check(1 <= gap < Q('1.46305551336')-Q(18, 100*(isqrt(m)+7)),
          'finite test bound')
    print('Exhaustive metric', m, k, 'LP', lp, 'IP', min(costs), 'gap', gap)
    return D, x, y, [price]*m


def log_near_one(s, n):
    check(1 <= s < 2, 'log range')
    return sum(Q((-1)**(j+1), j)*(s-1)**j for j in range(1, n+1))


def augmented_game():
    a, b, o, p, lo, hi = rat(
        '1.478492825657 2.018811988484 0.498469924933 0.433450259419 '
        '1.48750168 1.48750169')
    pri = density(rat(
        '0.314204149469 0.305697577724 0.299566271625 0.295473069449 '
        '0.293248060207 0.292823173161 0.294239600683 0.297645006074 0.303420082474'))
    dual = density(rat(
        '0 0.014109371770 0.031642450458 0.053468291800 0.080724432276 '
        '0.114881975168 0.157987620892 0.212620182583 0.282715983551 '
        '0.373242012427 0.492225520298 0.650698595512 0.867447870760 '
        '1.172110706670 1.629685199980'))
    c = Q('1.7764')
    s = Q((1-p)*(c-1), p)
    f = Q('1.11')+log_near_one(s, 9)
    m = li_upper(a, b, o, pri, 1+Q(c-1, s), hi, fee=f)
    n = li_lower(a, b, p, dual, c, lo, augmentation=True)
    check(Q('1.4875') < lo < hi < Q('1.488'), 'augmented window')
    print('Augmented game', lo, hi, 'leaves', m, n)


def bins(pairs):
    """Categorical draws. Negative label denotes unoccupied space."""
    row = {}
    free = Q(1)
    for i, a in pairs:
        while a:
            b = min(free, a)
            row[i] = row.get(i, 0)+b
            free -= b
            a -= b
            if not free:
                yield row
                free, row = Q(1), {}
    if row:
        row[-1] = free
        yield row


def plan(y, t, rho, H):
    # H equal to zero denotes the sorted rule.
    n = len(y)
    p = [Q(1) if rho*v == 1 else min(Q(1), Q(t*v, 1-rho*v)) for v in y]
    fixed = frozenset(i for i, v in enumerate(p) if v == 1)
    active = [(i, v) for i, v in enumerate(p) if 0 < v < 1]
    if H == 0:
        check(rho == 1, 'sorted rule flag')
        return p, fixed, [], list(bins(sorted(active, key=lambda a: a[1])))
    groups = {}
    for i, v in active:
        l = Q(1, n)
        if v < l:
            l = Q(0)
        else:
            while l*Q(H+1, H) <= v:
                l *= Q(H+1, H)
        groups.setdefault(l, []).append((i, v))
    uniform, draws, small = [], [], []
    for l, seq in sorted(groups.items()):
        if not l or sum(v for i, v in seq) < H:
            small.append(seq)
            continue
        N = len(seq)
        k = (N*l)//1
        check(k >= 1, 'full ordinary group')
        uniform.append((frozenset(i for i, v in seq), k))
        draws.extend(bins((i, v-Q(k, N)) for i, v in seq))
    if not uniform:
        small = [[pair for seq in small for pair in seq]]
    for seq in small:
        draws.extend(bins(seq))
    return p, fixed, uniform, draws


def miss(B, fixed, uniform, draws):
    if B & fixed:
        return Q(0)
    prob = Q(1)
    for V, k in uniform:
        prob *= Q(comb(len(V-B), k), comb(len(V), k))
    for row in draws:
        prob *= 1-sum(row.get(i, 0) for i in B)
    return prob


def root_up(x):
    base = 10**20
    a = isqrt(x.numerator*base**2//x.denominator)
    check(Q(a*a, base**2) <= x < Q((a+1)**2, base**2), 'radical bounds')
    return Q(a+1, base)


def bonus_up(n, t, rho, H):
    if not H:
        return Q(1, Q(1, t*root_up(Q(2, n)))+Q(2, t*t))
    J = (n-1).bit_length()
    M = 1+(H+1)*H*J
    R = rho+Q(t, 2)*(1-Q(4, H))
    d = Q(t*root_up(Q(2*R, n)), 1+Q(1, H))
    return Q(1, Q(1, d)+Q(2*M, t*t))


def test_sampler():
    cases = 0
    low = tay(23)
    for rho, H in ((1, 0), (1, 6), (0, 6)):
        t = Q(9, 20) if rho else Q(7, 5)
        for ps in (rat('0 0.015 0.2 0.31 0.5 0.64 0.72 1'),
                   rat('0.74 0.75 0.76 0.77 0.78 0.789 0.795 0.8 0.81'),
                   rat('0.02 0.07 0.23 0.25 0.41 0.47 0.69 0.81')):
            y = [Q(v, t+rho*v) for v in ps]
            n = len(y)
            p, fixed, uniform, draws = plan(y, t, rho, H)
            check(p == ps, 'sampler input')
            check(all(sum(row.values()) == 1 and min(row.values()) > 0
                      for row in draws), 'draw distributions')
            if n == 9 and H:
                check(bool(uniform), 'ordinary group exercised')
            if not rho and sum(y) >= 1:
                check(not miss(set(range(n)), fixed, uniform, draws), 'nonempty')
            bonus = bonus_up(n, t, rho, H)
            for mask in range(1 << n):
                B = {i for i in range(n) if (mask >> i) & 1}
                a = min(1, sum(y[i] for i in B))
                prob = miss(B, fixed, uniform, draws)
                check(0 <= prob <= low(t*a+bonus*a*a), 'subset exponent')
                check(prob <= 1-a+a*low(t+bonus), 'subset chord')
                if len(B) == 1:
                    check(1-prob <= p[next(iter(B))], 'marginal cap')
                cases += 1
    print('Sampler subsets', cases)


def expected_cost(d, f, fixed, uniform, draws):
    cost = sum(price*(1-miss({i}, fixed, uniform, draws))
               for i, price in enumerate(f))
    for row in d:
        B = set()
        last = 0
        for i in sorted(range(len(row)), key=row.__getitem__):
            cost += (row[i]-last)*miss(B, fixed, uniform, draws)
            B.add(i)
            last = row[i]
    return cost


def realize(d, f, fixed, uniform, draws):
    start = expected_cost(d, f, fixed, uniform, draws)
    value = start
    while uniform or draws:
        if uniform:
            V, k = uniform[0]
            options = []
            for i in sorted(V):
                rest = ([(V-{i}, k-1)] if k > 1 else [])+uniform[1:]
                options.append((Q(1, len(V)), fixed | {i}, rest, draws))
        else:
            options = [(p, fixed | ({i} if i >= 0 else set()), [], draws[1:])
                       for i, p in draws[0].items()]
        costs = [expected_cost(d, f, *a[1:]) for a in options]
        check(value == sum(a[0]*b for a, b in zip(options, costs)), 'conditioning')
        value = min(costs)
        _, fixed, uniform, draws = options[costs.index(value)]
    actual = sum(f[i] for i in fixed)+sum(min(row[i] for i in fixed) for row in d)
    check(value == actual and value <= start, 'realized cost')
    return actual


def column(z, distances, i, p):
    """Solve the radius equation using inverse radius."""
    col = [Q(0)]*len(z)
    order = [i]+[j for j in range(len(z)) if j != i]
    gap = Q(1)
    for h in order:
        if not distances[h] and z[h]:
            col[h] = min(1, Q(gap, z[h]))
            gap -= z[h]*col[h]
    if not gap:
        return col, Q(0)

    def vals(r):
        return [min(Q(1), max(Q(0), Q(1-d*r, p))) for d in distances]

    def mass(r):
        return sum(a*b for a, b in zip(z, vals(r)))

    breaks = sorted({Q(a, d) for d in distances if d > 0 for a in (1, 1-p)})
    lo = Q(0)
    for hi in breaks:
        if mass(hi) <= 1:
            val = mass(lo)
            r = hi if mass(hi) == 1 else lo+Q((val-1)*(hi-lo), val-mass(hi))
            check(r > 0 and mass(r) == 1, 'radius equation')
            return vals(r), Q(1, r)
        lo = hi
    raise ArithmeticError('radius missing')


def base_test(D, x, y, g, w):
    """Small rational executions on supplied LP solutions."""
    m, n = len(y), len(x)
    d = [row[:m] for row in D[m:]]
    I = range(m)
    big = max(max(row) for row in d)
    z = list(y)
    grid = lcm(*(v.denominator for v in y))*10**15
    O = frozenset()
    lists = [sorted((i for i in I if row[i]), key=ds.__getitem__)
             for row, ds in zip(x, d)]
    frac = [[Q(a, b) if b else Q(0) for a, b in zip(row, y)] for row in x]

    def data(j, seq, vector):
        sizes = [(frac[j][i]*vector[i], d[j][i]) for i in seq]
        return sum((a for a, b in sizes), Q(0)), sum(a*b for a, b in sizes)

    def expense(S):
        return sum(g[i] for i in S)+w*sum(min(row[i] for i in S) for row in d)

    while sum(z) >= 1:
        state = [data(j, seq, z) for j, seq in enumerate(lists)]
        total = sum(b for a, b in state)
        v = Q(sum(a*b for a, b in state), total) if total else Q(0)
        A = 3-2*sum(Q((-v)**i, factorial(i)*(i+1)) for i in range(18))
        p = sum(Q((-v)**i, factorial(i)*(i+2)) for i in range(18))
        check(Q(1, 4) < p <= Q(1, 2), 'slope estimate')
        q = []
        for i in I:
            if not z[i]:
                q.append([0]*m)
                continue
            col, rad = column(z, D[i][:m], i, p)
            check(col[i] == 1 and sum(a*b for a, b in zip(z, col)) == 1,
                  'opening normalization')
            for h in I:
                if not z[h]:
                    continue
                rhs = rad*(1-p*col[h])
                check(col[h] == 1 or rhs <= D[h][i], 'inner radius')
                check(col[h] == 0 or rhs >= D[h][i], 'outer radius')
            q.append(col)
        best = None
        for h in I:
            if not z[h]:
                continue
            nz = [z[i]*(1-q[i][h]) for i in I]
            new = O | {h}
            obj = sum(g[i] for i in new)+sum(a*b for a, b in zip(nz, g))
            keep = []
            for j, seq in enumerate(lists):
                b = min(d[j][i] for i in new)
                seq = [i for i in seq if nz[i]]
                choices = []
                for k in range(len(seq)+1):
                    a, V = data(j, seq[:k], nz)
                    choices.append(((A+2*p*(a-v))*V+(1-a)*b, k))
                phi, k = min(choices)
                obj += w*phi
                keep.append(seq[:k])
            if best is None or obj < best[0]:
                best = obj, nz, new, keep
        _, nz, O, lists = best
        z = [Q((a*grid)//1, grid) for a in nz]
        lists = [[i for i in seq if z[i]] for seq in lists]
        check(len(O) <= m and all(not z[i] for i in O), 'residual state')
    choices = ([O] if sum(z) < 1 else [])+[O | {i} for i in I if z[i]]
    S = min(choices, key=expense)
    C = sum(sum(a*b for a, b in zip(row, ds)) for row, ds in zip(x, d))
    F = sum(a*b for a, b in zip(y, g))
    eps = Q(1, 10**14)
    check(grid*eps >= m and Q(2, factorial(18)) < eps, 'test precision')
    check(expense(S) <= F+w*(1+2*tay(20)(Q(1)))*C+10*m*n*big*eps,
          'base guarantee')
    return S


def run_example(inputs, both=True):
    D, x, y, prices = inputs
    m = len(y)
    d = [row[:m] for row in D[m:]]
    F = sum(a*b for a, b in zip(prices, y))
    C = sum(sum(a*b for a, b in zip(ds, xs)) for ds, xs in zip(d, x))
    t = Q(9, 20)
    p, fixed, uniform, draws = plan(y, t, 1, 0)
    g = [a*(1-b) for a, b in zip(prices, p)]
    weight = tay(20)(t)
    S = base_test(D, x, y, g, weight)
    value = realize(d, prices, fixed | S, uniform, draws)
    check(value <= (1+t)*F+(1+2*weight*tay(20)(Q(1)))*C+Q(1, 10**7),
          'augmented guarantee')
    if both:
        t = Q(73, 50)
        _, fixed, uniform, draws = plan(y, t, 0, 6)
        check(all(max(row) <= 3*min(row) for row in d), 'distance range')
        value = realize(d, prices, fixed, uniform, draws)
        check(value <= t*F+(1+2*tay(20)(t))*C, 'direct guarantee')
    print('Deterministic execution checked', m, len(d))


def separated_example():
    # Two components, different scales, identical optimal support patterns.
    m = 6
    D = [[0 if i == j else 20 for i in range(12)] for j in range(12)]
    x = [[Q(0)]*m for j in range(m)]
    y = [Q(1, 2)]*m
    t = Q(9, 20)
    f = [2*t]*(m//2)+[4*t]*(m//2)
    a = [1+t]*3+[2+2*t]*3
    for i, j in product(range(m), repeat=2):
        if i//3 != j//3:
            continue
        scale = 1+i//3
        D[i][j] = D[m+i][m+j] = 2*scale*int(i != j)
        D[i][m+j] = D[m+j][i] = scale*(3 if i == j else 1)
        if i != j:
            x[j][i] = Q(1, 2)
    for i, j, k in product(range(12), repeat=3):
        check(D[i][j] == D[j][i] and D[i][j] <= D[i][k]+D[k][j] and
              D[i][j] >= 0 and (D[i][j] == 0) == (i == j), 'separated metric')
    for i in range(m):
        check(sum(max(0, a[j]-D[m+j][i]) for j in range(m)) == f[i],
              'separated dual')
    check(all(sum(row) == 1 and all(0 <= b <= v <= 1 for b, v in zip(row, y))
              for row in x), 'separated primal')
    lp = sum(v*price for v, price in zip(y, f))
    lp += sum(x[j][i]*D[m+j][i] for i, j in product(range(m), repeat=2))
    check(lp == sum(a), 'separated optimum')
    ip = min(sum(f[i] for i in T)+sum(min(row[i] for i in T) for row in D[m:])
             for k in range(1, m+1) for T in combinations(range(m), k))
    check(ip == Q(72, 5), 'separated integer optimum')
    print('Separated metric LP', lp, 'IP', ip)
    return D, x, y, f


def flat_examples():
    # The metric is a path. Test different radii and unequal neighborhood masses.
    centers = [0, 2, 6, 8, 12]
    clients = [1, 4, 7, 10]
    points = centers+clients
    for i, j, k in product(points, repeat=3):
        check(abs(i-j) <= abs(i-k)+abs(k-j), 'path triangle')
    m = len(centers)
    I = range(m)
    d = [[abs(j-i) for i in centers] for j in clients]
    r = [min(row) for row in d]
    supp = [frozenset(i for i in I if row[i] == b) for row, b in zip(d, r)]
    check(all(len(S) == 2 for S in supp), 'path supports')
    price = [sum(i in S for S in supp) for i in I]
    # Dual prices r_j+1. Credits on incident pairs only.
    for row, b, S in zip(d, r, supp):
        for i in I:
            check(b+1 <= row[i]+int(i in S), 'path dual')
    lp = Q(sum(price), 2)+sum(r)
    check(lp == sum(v+1 for v in r), 'path LP value')
    ip = min(sum(price[i] for i in T)+sum(min(row[i] for i in T) for row in d)
             for k in range(1, m+1) for T in combinations(I, k))
    check(ip == lp, 'path IP value')
    y = rat('0.6 0.5 0.6 0.5 0.75')
    t = Q(73, 50)
    L = 4*(2*m-1).bit_length()
    check(sum(y) < L and min(y) >= Q(1, 2), 'path openings')
    N = [{i}.union(*(S for S in supp if i in S)) for i in I]
    mass = lambda S: sum(y[i] for i in S)
    pair = {(i, j): Q(mass(N[i] & N[j]), mass(N[i] | N[j]))
            for i, j in product(I, repeat=2)}
    for S in supp:
        check(all(pair[i, j] >= Q(1, 2*L) for i, j in product(S, repeat=2)),
              'shared neighborhood')
    primary = []
    used = set()
    for j in sorted(range(len(r)), key=r.__getitem__):
        if not (used & supp[j]):
            primary.append({i: Q(1, 2) for i in supp[j]})
            used.update(supp[j])
    v = [Q(int(i in used), 2) for i in I]
    for j, S in enumerate(supp):
        check(any(S.intersection(row) and max(d[j][i] for i in row) <= 3*r[j]
                  for row in primary), 'primary fallback')
    complement = [{i: y[i]-v[i], -1: 1-y[i]+v[i]} for i in I if y[i] > v[i]]
    hits = {key: Q(0) for key in pair}
    total = Q(0)
    count = 0
    low = tay(23)
    best = None
    for perm in permutations(I):
        prob = Q(1)
        for a, i in enumerate(perm):
            prob *= Q(y[i], mass(perm[a:]))
        total += prob
        leader = [next(j for j in perm if j in N[i]) for i in I]
        groups = [{i for i in I if leader[i] == j} for j in set(leader)]
        for i, h in hits:
            if leader[i] == leader[h]:
                hits[i, h] += prob
        draws = primary+complement
        for group in groups:
            check(mass(group) <= L, 'group mass')
            draws.extend(bins((i, (t-1)*y[i]) for i in sorted(group)))
        score = 0
        for j, S in enumerate(supp):
            squares = sum(Q(len(S & g), 2)**2 for g in groups)
            score += r[j]*squares
            z = Q((t-1)**2*squares, 2*L)
            check(miss(S, set(), [], draws) <= low(t+z), 'group miss')
        if best is None or score > best[0]:
            best = score, draws
        count += 1
    check(count == factorial(m) and total == 1 and pair == hits, 'pair probabilities')
    check(best[0] >= Q(sum(r), 2*L), 'partition objective')
    value = realize(d, price, frozenset(), [], best[1])
    bound = t*sum(a*b for a, b in zip(y, price)) + sum(r)*(1+2*tay(22)(t)-Q(1, 200*L**2))
    check(ip <= value <= bound, 'partition cost')
    check(tay(15)(Q(3, 2)) > Q(1, 5), 'exponential for flat assignments')
    check(Q(1, 5)*Q(2, 5)**2*Q(1, 4) >= Q(1, 200), 'group gain')
    check(Q(1, 200)-Q(2, 1000) == Q(3, 1000), 'mixture gain')
    print('Path LP and IP', lp, 'weighted orders', count)

    # Two blocks. In each, every facility pair has its own client.
    # Here "pair" means one part of a fixed partition into pairs.
    m = 400
    L = 4*(2*m-1).bit_length()
    y = [Q(1, 2)]*m
    first = frozenset(range(0, m, 5))
    second = frozenset(range(m))-first
    blocks = [first, second]
    pairs = [frozenset(sorted(B)[i:i+2]) for B in blocks for i in range(0, len(B), 2)]
    check(all(len(B) == 2 for B in pairs) and len(pairs) == m//2, 'pair sizes')
    check(sorted(i for B in pairs for i in B) == list(range(m)), 'pair cover')
    # Metric distances between distinct points are 2 on one side,
    # 1 on incidence, 3 on other cross pairs in a block, 10 across blocks.
    for a, b in product((1, 3), repeat=2):
        check(a <= 2+b and 2 <= a+b, 'within block triangles')
    for a in (1, 2, 3):
        check(10 <= a+10 and a <= 10+10, 'across block triangles')
    # Unit prices, dual value 2 per client, credit 1 only on incidence.
    for B in pairs:
        check(sum(y[i] for i in B) == 1, 'ball assignment')
        check(2 <= 1+1 and 2 <= min(3, 10), 'ball prices')
    check(all(sum(i in B for B in pairs) == 1 for i in range(m)), 'ball credit')
    chosen = {min(B) for B in pairs}
    check(all(B & chosen for B in pairs) and len(chosen)+len(pairs)
          == sum(y)+len(pairs) == 2*len(pairs), 'ball primal and integer equality')
    check(all(y[0] < L <= Q(len(B), 2) for B in blocks), 'finite radius threshold')
    _, fixed, uniform, draws = plan(y, t, 0, 6)
    check(bool(uniform), 'range sampling in ball test')
    first_miss = miss(first, fixed, uniform, draws)
    check(first_miss > 0, 'nontrivial repair')
    for B in blocks:
        prob = miss(B, fixed, uniform, draws)
        check(prob <= tay(21)(Q(t*len(B), 512))**256, 'ball miss exponent')
        check(len(B)*prob <= Q(sum(y), m**3), 'repair cost')
    print('Ball repairs', m, 'facilities, threshold', L, 'LP and IP', m)


TREE_DATA = """
130 101482 178866
229 230 232 233 234 236 237 239*2 241 242 244 246*2 249 250 251 253 254 255
257 258 261 262 263 265 267 268 270 271 273 274 277 278 280 282 284*2 287
288 290 293 294 296 298 300 302 303 305 307 310 311 314 316 317 320 321 324
325 329 330 333 335 336 339 341 344 346 348 351 354 355 357 361 362 366 368
371 373 375 378 381 383 387 389 308 310 311 314 315 317 319 321 324 325 327
329 331 333 335 338 339 342 344 346 348 350 353 355 357 360 362 364 367 369
371 374 376 379 382 384 386 389 392 395 397 400 402 405 409 119 121 122 123
125 126 128*2 130 132 133 134 136 137 139 140 142 143 145 147 148 150 151
153 155 157 159 160 162 164 166 168 170 172 174 175 178 181 182 184 187 189
191 194 196 198 201 203 206 208 211 214 216 219 222 225 228 230 234 237 239
243 246 250 252 256 260 263 267 270 274 277 282 285 290 293 298 302 306 310
315 320 324 329 334 338 344 348 354 359 365 370 376 382 387 393 400 406 412
418 426 432 439 446 453 461 468 476 484 492 500 508 517 526 536 544 553 564
573 583 594 604 616 626 638 649 661 674 686 699 712 726 739 754 768 783 799
815 830 847 865 881 900 919 937 957 976 998 1019 1040 1063 1086 1110 1135
1159 1186 1212 1240 1268 1298 1328 1359 1390 1424 1459 1493 1530 1568 1606
1647 1688 1720 1734 1750 1765 1780 1797 1812 1828 1845 1863 1879 1897 1914
1933 1952 1971 1989 2010 2030 2050 2071 2092 2115 2136 2159 2183 2206 2230
2255 2281 2306 2333 2360 2388 2416 2446 2475 2506 2537 2569 2602 2636 2670
2707 2742 2781 2443 0*71

127 97794 173671
228 229 231*2 233 234 236 237 238 240 241 243 245*2 247 248 250 251 253 254
257*2 259 260 262 264 265 267 269 271 272 273 275 277 279 280 282 284 287*2
289 291 293 295 297 299 301 302 304 307 308 310 313 315 317 319 320 322 325
328 329 332 334 336 338 340 343 345 348 351 352 354 357 360 362 365 368 370
372 374 378 381 383 386 388 391 394 397 400 403 324 316 317 320 321 324 325
328 329 332 333 336 338 340 342 345 346 349 351 353 356 358 360 363 365 367
370 372 375 377 379 383 385 387 390 393 395 127*2 129 131*2 134*2 136 137
139 140 142 143 145 147 148 149 152*2 155 156 158 160 162 163 165 167 169
171 173 174 177 179 181 183 185 187 190 192 194 196 199 201 203 206 209 211
213 216 219 222 224 227 230 233 236 239 242 245 248 251 255 258 261 265 268
272 276 279 283 286 291 295 298 303 307 311 315 320 325 329 333 339 343 349
353 358 364 369 375 380 385 392 397 404 410 415 423 429 435 442 449 457 463
471 479 486 494 502 511 519 527 536 545 555 564 573 583 593 604 614 625 636
647 659 670 683 695 708 721 734 748 762 776 791 806 822 837 854 871 887 906
923 942 962 980 1001 1022 1043 1065 1087 1111 1134 1159 1184 1210 1236 1264
1293 1321 1352 1382 1414 1448 1481 1516 1552 1565 1577 1591 1603 1616 1630
1644 1657 1672 1686 1701 1715 1731 1747 1762 1778 1794 1811 1828 1845 1863
1881 1898 1918 1936 1956 1976 1996 2016 2037 2059 2081 2103 2126 2149 2174
2197 2223 2248 2274 2301 2329 2356 2385 2415 2445 2476 2507 2540 2574 2261
0*28 72 0*45

127 96118 170944
226 227 229 230 231 232 234 235 237 238 239 241 243*2 245 246 248 250 251
253 254 256 257 258 260 262 263 266*2 269 270 271 273 275 277 279 280 283*2
286 287 289 291 293 295 297 299 300 302 304 307 308 311 313 314 317 318 321
323 325 328 330 331 334 336 338 341 344 346 347 350 352 356 357 361 363 364
368 370 373 375 379 381 383 386 389 392 395 398 400 403 406 410 316 319 320
323 324 327 328 331 332 335 337 339 341 343 346 348 350 352 355 356 360 361
364 366 369 371 374 376 379 381 384 387 389 391 131 132 133 134 136 138*2
141 142 143 145 146 148 149 151 153 155 156 157 160 161 163 165 167 169 170
173 174 176 179 180 182 185 187 189 191 193 196 198 200 203 205 207 210 213
215 218 220 223 226 229 231 235 237 241 243 247 249 253 256 260 263 266 270
273 277 280 285 288 292 296 300 304 308 312 317 321 326 330 335 340 344 349
355 359 365 370 375 381 387 392 398 404 411 416 423 429 436 442 450 456 464
471 479 486 494 501 510 519 527 535 544 554 563 572 582 592 602 612 623 634
645 656 668 680 692 705 717 731 744 758 771 787 801 816 833 848 864 881 899
916 935 953 972 992 1013 1033 1055 1076 1099 1122 1147 1170 1196 1222 1249
1277 1304 1334 1364 1395 1427 1460 1490 1502 1514 1525 1538 1550 1563 1576
1589 1602 1615 1629 1643 1658 1671 1686 1702 1716 1732 1747 1764 1780 1797
1813 1831 1848 1867 1885 1903 1922 1942 1962 1981 2003 2023 2045 2068 2089
2113 2135 2160 2185 2210 2235 2261 2289 2316 2344 2374 2403 2433 2465 2496
1769 0*75
"""


def jms_trees():
    """Exact witnesses for every fixed JMS pair, including rebalancing."""
    p = Q('0.433450259419')
    target = Q('1.48608')
    intervals = [(1, Q('1.08')), (Q('1.08'), Q('1.10')), (Q('1.10'),)]
    totals = [(35064259, 42000199, 113369258),
              (33134899, 41999862, 111278265),
              (32113586, 42000027, 110155798)]
    rows = TREE_DATA.strip().split(chr(10)*2)
    check(len(rows) == len(intervals), 'tree count')
    for data, ends, expected in zip(rows, intervals, totals):
        words = data.split()
        k, d0, a0 = map(int, words[:3])
        a = [a0]
        for word in words[3:]:
            delta, _, count = word.partition('*')
            for _ in range(int(count or '1')):
                a.append(a[-1]+int(delta))
        n = len(a)
        check(n == 420 and a == sorted(a), 'ordered times')
        d = [d0]*k+[v-2*d0 for v in a[k:]]
        r = [max(1, 2*d0+1-v) for v in d]
        price = [v-u for v, u in zip(a, r)]
        check(min(price) > 0 and min(d) > 0 and min(r) > 0, 'positive tree')
        check(all(a[i] > d[i] for i in range(n)), 'strict connection slack')
        check(all(d[i]+d[j]+r[j] > a[i] for i in range(n)
                  for j in range(n) if i != j), 'other branches')
        offers = [sum(max(0, (r[j] if j < i else v)-d[j]) for j in range(n))
                  for i, v in enumerate(a)]
        F, C, A = 1+max(offers), sum(d), sum(a)
        check((F, C, A) == expected, 'tree totals')
        check(F+C < A and A == sum(price)+sum(r), 'greedy cost')
        theta = Q(F, A-C)
        dual = [D+theta*(T-D) for D, T in zip(d, a)]
        check(sum(dual) == F+C and sum(b-D for b, D in zip(dual, d)) == F,
              'central LP dual')
        check(all(d[i] < dual[i] < a[i] and max(0, dual[i]-r[i]) < price[i]
                  for i in range(n)), 'private LP dual')
        if len(ends) == 1:
            check(p*C > (1-p)*F, 'unbounded fee interval')
        for fee in ends:
            c = Q(A-fee*F, C)
            s = max(Q(1), Q((1-p)*(c-1), p))
            val = p*(fee+log_near_one(s, 8))+(1-p)*(1+Q(c-1, s))
            check(val > target, 'arbitrary scaled JMS')
        print('JMS tree', k, d0, 'LP', F+C, 'greedy', A)


def main():
    constants()
    identities()
    comparison()
    game()
    augmented_game()
    jms_trees()
    large_gap()
    test_sampler()
    for m, k in ((4, 2), (6, 3), (8, 4), (9, 2)):
        inputs = family(m, k, Q(7, 15))
        if m != 8:
            run_example(inputs)
    run_example(separated_example(), False)
    flat_examples()
    print('All checks passed')


if __name__ == '__main__':
    main()
