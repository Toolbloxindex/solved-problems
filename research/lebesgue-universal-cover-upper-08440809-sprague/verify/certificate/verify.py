"""Directed integer enclosures for the two covers. No solver or data downloads."""
from math import isqrt

SCALE = 10**48


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def ceildiv(x, y):
    return -((-x) // y)


class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        check(lo <= hi, lo, hi)
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, b):
        b = scalar(b)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if isinstance(b, int):
            if b < 0:
                return (-self) * (-b)
            return Box(self.lo * b, self.hi * b)
        if not isinstance(b, Box):
            return NotImplemented
        p = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Box(min(p)//SCALE, ceildiv(max(p), SCALE))

    __rmul__ = __mul__

    def inv(self):
        if self.hi < 0:
            return -(-self).inv()
        check(self.lo > 0, "division by interval meeting zero")
        return Box(SCALE*SCALE//self.hi, ceildiv(SCALE*SCALE, self.lo))

    def __truediv__(self, b):
        return self * scalar(b).inv()

    def __rtruediv__(self, b):
        return scalar(b) * self.inv()

    def sqrt(self):
        check(self.lo > 0, "radicand", self.lo)
        return Box(isqrt(self.lo*SCALE), isqrt(self.hi*SCALE)+1)


def scalar(n):
    if isinstance(n, Box):
        return n
    check(isinstance(n, int))
    return Box(n*SCALE, n*SCALE)


def rat(n, d):
    check(d > 0)
    return Box(n*SCALE//d, ceildiv(n*SCALE, d))


def pos(*values):
    for x in values:
        check(x.lo > 0, "positive lower bound needed", x.lo, x.hi)


def sq(x):
    return x*x


class Vec:
    __slots__ = ("x", "y")

    def __init__(self, x, y):
        self.x, self.y = scalar(x), scalar(y)

    def __neg__(self):
        return Vec(-self.x, -self.y)

    def __add__(self, b):
        return Vec(self.x+b.x, self.y+b.y)

    def __sub__(self, b):
        return Vec(self.x-b.x, self.y-b.y)

    def __mul__(self, t):
        return Vec(self.x*t, self.y*t)

    __rmul__ = __mul__

    def __matmul__(self, b):
        return self.x*b.x + self.y*b.y


def J(x):
    return Vec(-x.y, x.x)


def det(x, y):
    return x.x*y.y - x.y*y.x


def unit(t):
    return Vec((1-sq(t))/(1+sq(t)), 2*t/(1+sq(t)))


def rot(x, z):
    return x*z.x + J(x)*z.y


half = rat(1, 2)
r = scalar(3).sqrt()*half
u, v, w = Vec(1, 0), Vec(half, r), Vec(-half, r)
j, k = J(v), -J(w)
f, e = j, -k


def mirror(x):
    return v*(2*(x@v)) - x


def N(b):
    return -v*half + j*b


def L(c):
    return -w*half + k*c


def M(d):
    return Vec(-half, d)


def D(c):
    return (c-r)*half + (1-sq(rat(3, 4)+r*c)).sqrt()


def meet(x, y):
    h = y-x
    return (x+y)*half + J(h)*(1/(h@h)-rat(1, 4)).sqrt()


def X(b, c):
    return meet(N(b), L(c))


def beta(z):
    return j@z - (1-sq(v@z+half)).sqrt()


def chi(z):
    return k@z - (1-sq(w@z+half)).sqrt()


# Certificate parameters in units of 10^(-14).
a, b0, c0, t = (rat(n, 10**14) for n in
                (12531087500000, 3683788487597, 12569183636957, 4944443244921))
d0 = D(c0)
turn = unit(t)
t_lower = rat(21122, 10**5)
turn_lower = unit(t_lower)
p = unit(-2*a)
q = rot(p, v)
cs, sn = f@(-p), det(f, -p)
F, B, bottom = M(r/3), M(r/3)+u, (u-2*v)*rat(1, 3)
Z = -M(a)
H = Z-u
Zb = N(-a)+v
O = f*(half/cs)
s = (1-sq(half-O.x)).sqrt()-O.y
Zs = -M(s)
E2 = meet(Zs, Zb)
Zcut = -M(rat(12243874754569, 10**14))
m = half-e@Zcut
E0 = Zcut + e*m - J(e)*(1-sq(m)).sqrt()
ray = E0-E2
base = E2-Z
proj = base@ray
extension = (-proj + (sq(proj)-(base@base-1)*(ray@ray)).sqrt())/(ray@ray)
E1 = E2 + ray*extension
E3 = Zb-q
C1 = L(D(a))
C2 = M(a)+p
P = N(a)+v
W = C1+w
I = X(a, a)
Q = L(a)
R = X(b0, c0)
U = X(-b0, d0)
h = R-Q
T = Q + (h - J(h)*(h@h-1).sqrt())*(1/(h@h))
V = X(-beta(T), D(a))


# Each row holds two point indices, a direction and a weight.
UPPER = (
    (0, 1, 7794637544602163, 6264473285782157, 2726492331779884),
    (0, 2, 9975612103359400, 697970746743339, 14844903995528508),
    (3, 2, 8588523233443645, -5122232781570818, 2022810982814174),
)
LOWER = (
    (0, 1, -8654717310168957, -5009577655058567, 424988659395498),
    (0, 2, -9998975766986278, -143120970584196, 4631687772170996),
    (1, 3, 5070517531934815, 8619156104824983, 4615491573567939),
    (1, 5, 8654717310168959, 5009577655058564, 63402523446772),
    (2, 5, 9998975766986282, 143120970584192, 17528666594620),
    (2, 4, 9118442871145254, -4105362299073674, 162080791096624),
)


def reflect_w(x):
    return w*(2*(x@w))-x


def combined(args, upper):
    if upper:
        ty, b, d, ax, ay = args
        pts = (mirror(U+(R-U)*ty), N(b), M(d), Vec(ax, ay))
        n0, n1, n2 = (rot(x, turn) for x in (u, v, w))
        slack = half - n0@pts[0] + n1@pts[1] - n2@pts[3]
        total = 10**16*slack + 8185260593159090*(half+w@pts[3])
        rows = UPPER
    else:
        tx, ty, d, b, fx, ax, ay = args
        pts = (E0+(E2-E0)*tx, reflect_w(E0+(E2-E0)*ty),
               M(d)+u, N(b), -p*half+J(p)*fx, Vec(ax, ay))
        n0, n1, n2 = (rot(x, turn_lower) for x in (u, v, w))
        slack = half - n0@pts[5] + n1@pts[3] - n2@pts[4]
        total = 79161718930646*slack + 5658294796905*(b+a)
        rows = LOWER
    for i, j0, x, y, weight in rows:
        check(weight > 0)
        vec = Vec(x, y)
        normal = vec*(1/(vec@vec).sqrt())
        total += weight*(1-normal@(pts[i]-pts[j0]))
    return total*rat(1, 10**16)


def signed_tests():
    pos(t, sn, cs, 1-4*t, t_lower-t, 1-4*t_lower)
    for upper in (True, False):
        zero = [0]*(5 if upper else 7)
        offset = combined(zero, upper)
        bound = offset.hi
        for i in range(len(zero)):
            arg = zero.copy()
            arg[i] = 1
            coef = combined(arg, upper)-offset
            if upper and i == 0:
                check(coef.hi < -(SCALE//50000))
            else:
                bound += max(-coef.lo, coef.hi)
        check(bound < -(SCALE//(10**13 if upper else 10**12)), "dual", bound)
        print("Upper" if upper else "Lower", "dual at most", bound, "over", SCALE)


TRIPLES = (
    ((-3, 1), (1, -1), (2, 1)),
    ((-1, -2), (0, 1), (3, 1)),
    ((-1, 0), (-1, 2), (4, -3)),
    ((-3, -4), (-1, 3), (3, 1)),
    ((-2, 1), (1, 0), (2, -3)),
    ((-1, -3), (-1, 4), (4, 1)),
    ((-1, 0), (0, 1), (3, -2)),
    ((-2, 1), (-1, -2), (3, 2)),
    ((-4, -3), (-1, 2), (3, -4)),
    ((-4, -1), (0, 1), (1, -2)),
    ((-3, -4), (-2, 3), (3, -2)),
)


def mixed_test():
    top = ((R, U), (mirror(R), mirror(U)),
           (N(b0), N(-b0)), (N(b0)+v, N(-b0)+v),
           (L(c0), L(d0)), (L(c0)+w, L(d0)+w),
           (M(c0), M(d0)), (M(c0)+u, M(d0)+u))
    flex = (-p*half-J(p)*a, -p*half+J(p))
    low = ((E1, E2), (reflect_w(E1), reflect_w(E2)),
           (N(-a), N(-s)), (N(-a)+v, N(-s)+v),
           (M(-a), M(-s)), (M(-a)+u, M(-s)+u),
           flex, tuple(reflect_w(x) for x in flex))
    check_cell = projector(top, low, TRIPLES)
    div = 128
    least = None
    for i in range(div):
        left, right = unit(rat(i, div)), unit(rat(i+1, div))
        for quadrant in range(4):
            score = check_cell(left, right)
            least = score if least is None else min(least, score)
            left, right = J(left), J(right)
    print(4*div, "relative rotation cells, least excess", least, "over", SCALE)


def projector(top, low, directions):
    triples = []
    fixed = {}
    for triple in directions:
        (x, y), (a1, b1), (a2, b2) = triple
        weights = (a1*b2-a2*b1, a2*y-x*b2, x*b1-a1*y)
        if max(weights) < 0:
            weights = tuple(-m for m in weights)
        check(min(weights) > 0)
        for i in range(2):
            check(sum(m*n[i] for m, n in zip(weights, triple)) == 0)
        triples.append(tuple(zip(weights, triple)))
        for key in triple:
            n = Vec(*key)
            fixed[key] = max(min((n@x).lo for x in pair) for pair in top)-(n@n).sqrt().hi

    # A positive lower bound at both ends persists along a short rotation.
    def check_cell(left, right):
        cache = {}
        for triple in triples:
            score = 0
            for weight, key in triple:
                if key not in cache:
                    n = -Vec(*key)
                    dirs = (rot(n, Vec(left.x, -left.y)), rot(n, Vec(right.x, -right.y)))
                    val = max(min((z@x).lo for z in dirs for x in pair) for pair in low)
                    cache[key] = val
                if cache[key] <= 0:
                    break
                score += weight*(fixed[key]+cache[key])
            else:
                if score > SCALE//10000:
                    return score
        raise ArithmeticError("unresolved rotation")

    return check_cell


# Extra cuts for the proper-motion problem.
HEIGHT = rat(126, 10**9)
RUN = rat(875, 10**10)
AST = 1-r
PROPER = (
    ((-4, -1), (1, 1), (3, -1)),
    ((-1, 1), (2, -5), (3, 5)),
    ((-5, 3), (-1, -3), (3, 4)),
    ((-3, 5), (0, -1), (3, 5)),
    ((-5, -3), (-5, 6), (1, 0)),
    ((-5, -3), (-3, 5), (5, -3)),
    ((-5, -3), (0, 1), (1, -3)),
)


def proper_segments(right):
    near = (-AST, -rat(115, 1000))
    far = (-AST, -rat(9, 1000))
    level = (-AST, -AST+rat(44, 100000))
    close = (rat(13360, 100000), AST)
    wide = (rat(112, 1000), AST)
    if right:
        bs, cs, ts, fs = far, near, wide, close
        apex = (rat(14, 1000), AST)
    else:
        bs, cs, ts, fs = near, far, close, wide
        apex = (-AST, -rat(14, 1000))
    return (tuple(N(b) for b in bs), tuple(N(b)+v for b in bs),
            tuple(L(c) for c in cs), tuple(L(c)+w for c in cs),
            tuple(M(d) for d in level), tuple(M(d)+u for d in level),
            tuple(k*half+J(k)*t0 for t0 in ts),
            tuple(f*half-J(f)*t0 for t0 in fs),
            tuple(Vec(x, half) for x in apex))


def proper_tests():
    pos(AST, r/3-AST, AST-HEIGHT, half+N(AST).x-RUN)
    div = 1024
    for i in range(div):
        x = RUN*rat(i+1, div)
        y = HEIGHT*rat(div-i, div)
        gap = y+(2*x).sqrt()
        near = y.sqrt()+2*x
        far = gap.sqrt()-r*gap
        bs = -AST+near.sqrt()-r*near
        cs = -AST+far.sqrt()-r*far
        pos(rat(44, 100000)-gap, AST-near-rat(13360, 100000),
            AST-far-rat(112, 1000), rat(1, 4)-near, rat(1, 4)-far,
            -rat(115, 1000)-bs, -rat(9, 1000)-cs, -AST-bs-cs)
        base = N(bs)
        limit = base.x+(1-sq(half-base.y)).sqrt()
        proj = Vec(limit, half)-base
        pos(proj.x, proj@j, -rat(14, 1000)-limit)
        sign = -limit-r*HEIGHT
        turn_s = unit(sign/3)
        pos(sign, 1-4*(sign/3),
            (3*half-gap*half-HEIGHT*half)*turn_s.x+sign*turn_s.y-3*half)
    print(div, "closed cut parameter cells verified for both sides")
    bound = rat(18, 100)
    end = unit(bound)
    pos(half-rot(rot(end, end), end).x, end.x-half, end.y)
    least = None
    div = 64
    for first in (False, True):
        for second in (False, True):
            certify = projector(proper_segments(first), proper_segments(second), PROPER)
            for start in (v, -u, -w):
                for sense in (1, -1):
                    left = start
                    for i in range(1, div+1):
                        right = rot(start, unit(bound*rat(sense*i, div)))
                        score = certify(left, right)
                        least = score if least is None else min(least, score)
                        left = right
    print(24*div, "proper rotation cells, least excess", least, "over", SCALE)


def symmetries():
    # Direction angles in degrees, with the sign of the slant as second entry.
    c, a0, e0 = 330, 90, 210
    order = ((c, 1), (e0, 1), (c, -1), (a0, -1))
    # Preimage of theta is base + sense * theta, modulo 360.
    for base, sense, expected in (
        (300, -1, ((330, -1), (90, -1), (330, 1), (210, 1))),
        (-120, 1, ((210, 1), (90, 1), (210, -1), (330, -1))),
        (240, -1, ((270, -1), (30, -1), (270, 1), (150, 1))),
        (120, -1, ((150, -1), (270, -1), (150, 1), (30, 1))),
    ):
        actual = tuple(((base+sense*x) % 360, sense*y) for x, y in order)
        check(actual == expected, "pose preimages", base)
    for base in (120, 240):
        check({(base-x) % 360 for x in (0, 120, 240)} == {0, 120, 240})
    print("Pose preimages OK")


def sector(first, *normals):
    seq = (first,)+normals
    for x in seq[1:-1]:
        pos(det(first, x), det(x, seq[-1]))
    for x, y in zip(seq, seq[1:]):
        pos(det(x, y))


def geometry(first_tangent):
    pos(a, c0-a, d0-c0, D(a)-d0, r/3-D(a), b0, beta(T)-b0, a-beta(T))
    pos(-p.y, (-q)@j, p.x, s, a-s, e@E2-half, half-e@E1)
    sector(-u, E1-Z, -J(E2-E1), E2-Zb, -q, -v)
    sector(-w, C1-M(a), p, u)
    sector(v, I-N(a), I-Q, T-Q, -J(U-R), -J(first_tangent), V-C1, w)
    pos(C1.x-V.x, V.y-C1.y)
    # End tests for the automatic arc bounds.
    pos(-(E1-Z).y, v@J(q), (E2-Zb)@J(q), u@J(p),
        -(C1-M(a))@J(p), (C1-M(a))@k, (I-N(a))@j, (V-C1)@k)
    # Lower chord.
    emin = 2*e*(e@(-q))-(-q)
    ell = O-Zs
    pos(extension-1, 2-extension, emin@E1-half, emin@E2-half, -s-E1.y, -s-E2.y,
        (E2-Zs)@(E1-E2), ell.y, ell@f, (ell@J(f))*cs-(ell@f)*sn)
    # Top order and circle branches.
    for z in (I, T, R, U):
        pos(half-v@z, half-w@z, v@z, w@z)
    pos((I-N(a))@j, (I-Q)@k, (R-N(b0))@j, (R-L(c0))@k, (T-Q)@k,
        (R-N(b0))@(T-R), (U-N(-b0))@(R-U), (R-L(c0))@(U-R),
        -T.x, I.y-T.y, T.x-R.x, T.y-R.y, R.x-U.x, R.y-U.y,
        V.y, v@V+half-r, k@V, mirror(q).x, mirror(q).y, mirror(q)@V-half)
    print("Cyclic order, arc supports and exit inequalities OK")


def solve(x, y, a1, a2):
    return J(x*a2-y*a1)*(1/det(x, y))


def gamma(slab, full):
    # Differentiate the three distance constraints, then the two for Y.
    dz = T-R
    z = R+dz*slab
    b, c = beta(z), chi(z)
    d = D(c)
    Y = X(-b, d)
    pb, pc, pd = z-N(b), z-L(c), L(c)-M(d)
    m1, m2 = Y-N(-b), Y-L(d)
    pos(pb@j, pc@k, -pd.y, m1@j, m2@k)
    db, dc = (pb@dz)/(pb@j), (pc@dz)/(pc@k)
    dd = (pd@k)*dc/pd.y
    dy = solve(m1, m2, -(m1@j)*db, (m2@k)*dd)
    pos(-dy.x, -dy.y)
    if full:
        mb, mc, md = dz-j*db, dz-k*dc, k*dc-Vec(0, dd)
        ddb, ddc = (mb@mb)/(pb@j), (mc@mc)/(pc@k)
        ddd = ((pd@k)*ddc + md@md)/pd.y
        v1, v2 = dy+j*db, dy-k*dd
        ddy = solve(m1, m2, -(m1@j)*ddb-v1@v1, (m2@k)*ddd-v2@v2)
        pos(det(dy, ddy))
    return Y, dy


def arc_extra(x, y, center):
    # Twice the circular segment area. Coefficients include the integration factor.
    d1, d2 = x-center, y-center
    z = det(d1, d2)
    pos(d1@d2, z, 1-z)
    power, total, central = z, scalar(0), 1
    for i in range(1, 21):
        central = central*(4*i-2)//i
        power = power*sq(z)
        total += power*rat(central, (2*i+1)*4**i)
    tail = power*sq(z)/(1-sq(z))
    return Box(total.lo, total.hi+tail.hi)


def fixed_twice_area():
    pts = (F, H, E1, E2, E3, N(a), bottom, C1, C2, Z, B, P, I, T, R, U, V, W, F)
    centers = {1: Z, 3: Zb, 7: M(a), 11: N(a), 12: Q, 16: C1}
    total = scalar(0)
    for i, (x, y) in enumerate(zip(pts, pts[1:])):
        pos(det(x, y))
        total += det(x, y)
        if i in centers:
            total += arc_extra(x, y, centers[i])
    return total


def sprague():
    # The unslanted rotation-only cover.
    b = AST
    x, y, z = N(b)+v, X(b, b), L(b)+w
    sector(v, y-N(b), y-L(b), w)
    pos((y-N(b))@j, (y-L(b))@k, y.y)
    saved = det(-bottom-x, z-x)-det(y-x, z-x)
    saved -= arc_extra(x, y, N(b))+arc_extra(y, z, L(b))
    area = 2-1/r-saved*half
    pos(rat(844137708435198, 10**15)-area, area-rat(844137708435197, 10**15))
    print("Sprague endpoints over", SCALE)
    print(area.lo, area.hi)
    reduced = area-HEIGHT*RUN
    print("Proper cover endpoints over", SCALE)
    print(reduced.lo, reduced.hi)
    pos(rat(84413770843518655, 10**17)-reduced,
        reduced-rat(84413770843518654, 10**17), area-reduced)


CELLS = 4096
BLOCK = 128


def curve_blocks():
    point, velocity = gamma(scalar(0), False)
    geometry(velocity)
    for start in range(0, CELLS, BLOCK):
        chords, triangles = scalar(0), scalar(0)
        for i in range(start, start+BLOCK):
            left, right = rat(i, CELLS), rat(i+1, CELLS)
            gamma(Box(left.lo, right.hi), True)
            end, tangent = gamma(right, False)
            diff = end-point
            # Intersection point is point + lambda * velocity.
            cross = det(velocity, tangent)
            lnum, rnum = det(diff, tangent), det(velocity, diff)
            pos(cross, lnum, rnum)
            chords += det(point-U, end-U)
            triangles += lnum*rnum/cross
            point, velocity = end, tangent
        yield Box(chords.lo, chords.hi+triangles.hi)


def main():
    symmetries()
    signed_tests()
    mixed_test()
    proper_tests()
    sprague()
    total = fixed_twice_area()
    check(CELLS % BLOCK == 0)
    for block in curve_blocks():
        total += block
    print(CELLS, "closed curve cells verified")
    area = total*half
    print("Area endpoints over", SCALE)
    print(area.lo, area.hi)
    pos(rat(8440809854371, 10**13)-area, area-rat(8440809854370, 10**13))
    print("CERTIFIED a_E < 8440809854371/10000000000000 = 0.8440809854371")
    print("CERTIFIED a_S < 84413770843518655/100000000000000000 = 0.84413770843518655")


if __name__ == "__main__":
    main()
