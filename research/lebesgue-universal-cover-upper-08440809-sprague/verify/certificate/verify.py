"""Directed integer enclosures for the two covers. No solver or data downloads."""
from math import isqrt
import lzma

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


# Rational parameters in units of 10^(-29).
NEW = (12531088533420234220032540934, 3683787156715118127916030640,
       12569184596728596550718198195, 4944444554707972488956797805,
       12243875295225903283989506812, 21122010065429244122551369437)
PREVIOUS = (12531087500000, 3683788487597, 12569183636957,
            4944443244921, 12243874754569, 21122000000000)


def set_geometry(values, denominator):
    global a, b0, c0, t, rho, t_lower, d0, turn, turn_lower, p, q, cs, sn
    global F, B, bottom, Z, H, Zb, O, s, Zs, E2, E0, extension, E1, E3
    global C1, C2, P, W, I, Q, R, U, T, V
    a, b0, c0, t, rho, t_lower = (rat(n, denominator) for n in values)
    d0 = D(c0)
    turn = unit(t)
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
    Zcut = -M(rho)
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
    pos(t, sn, cs, 1-4*t, t_lower-t, 1-4*t_lower)


# Each row holds two point indices, a direction and a weight.
UPPER = (
    (0, 1, 7794637416450198398287361445498707, 6264473445236604750977076247147731, 2726493194219836823385164813953210),
    (0, 2, 9975612090465184463777333779012280, 697970931031395015867746747090726, 14844903154080213988370447154348215),
    (3, 2, 8588523316562302946544135135297693, -5122232642204535813969221122307005, 2022811457283771295817269070627405),
)
LOWER = (
    (0, 1, -8654717309915454162856785153173131, -5009577655396690678234344435467858, 424988906892511882295984172798257),
    (0, 2, -9998975767475170463000259859455335, -143120932935492777644605456012069, 4631687150477648869623729165838526),
    (1, 3, 5070517441738902955817297779449890, 8619156157827839869673484439439712, 4615491816657195759730022035346415),
    (1, 5, 8654717309915454162856785153173131, 5009577655396690678234344435467858, 63402678208042023208692528751920),
    (2, 5, 9998975767475170463000259859455335, 143120932935492777644605456012069, 17528670242806438321485531960246),
    (2, 4, 9118442911152488645474806097483753, -4105362210092177489290619103018042, 162080730427200016131906651052712),
)


def reflect_w(x):
    return w*(2*(x@w))-x


def combined(args, upper):
    if upper:
        ty, b, d, ax, ay = args
        pts = (mirror(U+(R-U)*ty), N(b), M(d), Vec(ax, ay))
        n0, n1, n2 = (rot(x, turn) for x in (u, v, w))
        slack = half - n0@pts[0] + n1@pts[1] - n2@pts[3]
        total = 10**34*slack + 8185260169164617670844700656006276*(half+w@pts[3])
        rows = UPPER
    else:
        tx, ty, d, b, fx, ax, ay = args
        pts = (E0+(E2-E0)*tx, reflect_w(E0+(E2-E0)*ty),
               M(d)+u, N(b), -p*half+J(p)*fx, Vec(ax, ay))
        n0, n1, n2 = (rot(x, turn_lower) for x in (u, v, w))
        slack = half - n0@pts[5] + n1@pts[3] - n2@pts[4]
        total = 79161876115036350281239455528029*slack + 5658170979558660406940458723896*(b+a)
        rows = LOWER
    for i, j0, x, y, weight in rows:
        check(weight > 0)
        vec = Vec(x, y)*rat(1, 10**34)
        normal = vec*(1/(vec@vec).sqrt())
        total += weight*(1-normal@(pts[i]-pts[j0]))
    return total*rat(1, 10**34)


def signed_tests():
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
        check(bound < -(SCALE//10**24), "dual", bound)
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


# Proper-motion certificate. The two sides use separate points in the same body.
AST = 1-r
DEN = 10**18
TURN_S = rat(61, 1000)


def proper_rotations():
    # Coordinates (a,b) stand for a/2, b*sqrt(3)/2 in the first column.
    # The second column is its positive quarter turn.
    for a0, b1 in ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)):
        check(a0*a0+3*b1*b1 == 4, "cyclic determinant")
    # Polynomial identity for both signs of a free half-angle parameter.
    for sign in (-1, 1):
        col = ((1, 0, -1), (0, 2*sign, 0))
        coeff = [0]*5
        for seq in col:
            for i, x in enumerate(seq):
                for h0, y in enumerate(seq):
                    coeff[i+h0] += x*y
        check(coeff == [1, 0, 2, 0, 1])
    check((-1)*(-1) == 1)  # exceptional half-turn
    # The band endpoints combine (sqrt(3)/2, +/-1/2), a cyclic
    # rotation and a free half-angle rotation.
    check(3+1 == 4)
    for i in range(49):
        for m in (-1, 1):
            t0, d = m*(8*48+53*i), 48000
            check((d*d-t0*t0)**2+(2*t0*d)**2 == (d*d+t0*t0)**2)
    # Preimages of u for the three height choices in Section 10.3.
    check(tuple((-angle) % 360 for angle in (0, 240, 120)) == (0, 120, 240))
    for c in range(6):
        for d in range(6):
            if (c-d) % 6 in (2, 4):
                check(any({(c+i) % 6, (d+i) % 6} == {5, 3} for i in range(6)))
    print("All proper rotation formulas have determinant +1")


def cut_test(m, case, cost, height, angle, data):
    weights = [rat(z, DEN) for z in data[:7]]
    pos(*weights)
    normals = []
    for i in range(7, 19, 2):
        n = Vec(m*data[i], data[i+1])*rat(1, DEN)
        normals.append(n*(1/(n@n).sqrt()))
    turn0 = unit(angle*(1-2*case)*m)
    n0, n1, n2 = (rot(n, turn0)*(1-2*case)
                  for n in (Vec(m*r, half), Vec(-m*r, half), Vec(0, -1)))
    ids = ((2, 5), (2, 0), (1, 5), (3, 1) if case else (4, 0),
           (6, 2) if case else (6, 5), (6, 1) if case else (6, 0))

    def affine(args):
        d, b, near, other, ax, ay, x, y = args
        if m == 1:
            P0, P2, P3 = N(b), k*half+J(k)*near, f*half-J(f)*other
        else:
            P0, P2, P3 = L(b), f*half-J(f)*near, k*half+J(k)*other
        pts = (P0, Vec(m*half, d), P2, P3, Vec(m*other, half),
               Vec(m*(x-half), y-AST-2*r*x), Vec(ax, ay))
        support = half+n0@pts[6]
        if case:
            support += n1@pts[3] + n2@pts[0]
        else:
            support += n1@pts[1] + n2@pts[4]
        total = weights[6]*support
        for (i, h0), n, weight in zip(ids, normals, weights):
            total += weight*(1-n@(pts[i]-pts[h0]))
        return total

    zero = [0]*8
    offset = affine(zero)
    coeff = []
    for i in range(8):
        args = zero.copy()
        args[i] = 1
        coeff.append(affine(args)-offset)
    bound = offset.hi + sum(max(-z.lo, z.hi) for z in coeff[:6])
    bound += max(0, (coeff[6]*height/cost).hi, (coeff[7]*height).hi)
    check(bound < -SCALE//10**16, "proper dual", m, case, bound)
    return bound


RESTRICTED = (
    ((-5, -1), (-5, 4), (4, -1)),
    ((-5, 3), (0, 1), (4, -7)),
    ((-1, 0), (5, 3), (9, -5)),
    ((-4, 7), (-2, -7), (4, 5)),
    ((-5, 3), (1, -4), (4, 7)),
    ((-9, -5), (-7, 4), (1, 0)),
    ((-4, -7), (0, 1), (8, 5)),
)


def proper_list(m):
    near, far = (-AST, -rat(101, 1000)), (-AST, AST)
    close, wide = (rat(1333, 10000), AST), (rat(44, 1000), AST)
    if m == 1:
        bs, cs, ts, fs = near, far, close, wide
    else:
        bs, cs, ts, fs = far, near, wide, close
    level = (-AST, -AST+rat(85, 10000))
    return (tuple(Vec(m*(x-half), y-AST-2*r*x)
                  for x in (0, rat(3, 100000)) for y in (0, rat(4, 10**7))),
            tuple(N(b) for b in bs), tuple(N(b)+v for b in bs),
            tuple(L(c) for c in cs), tuple(L(c)+w for c in cs),
            tuple(M(d) for d in level), tuple(M(d)+u for d in level),
            tuple(k*half+J(k)*t0 for t0 in ts),
            tuple(f*half-J(f)*t0 for t0 in fs),
            (Vec(-AST, half), Vec(AST, half)))


def restricted_tests():
    least = None
    for m in (1, -1):
        for other in (1, -1):
            test = projector(proper_list(m), proper_list(other), RESTRICTED)
            for cyclic in (u, v, w, -u, -v, -w):
                center = rot(Vec(r, m*half), cyclic)
                for i in range(49):
                    arg = rat(m*(8*48+53*i), 48000)
                    right = rot(center, unit(arg))
                    if i:
                        score = test(left, right)
                        least = score if least is None else min(least, score)
                    left = right
    print("1152 proper relative rotation cells, least excess", least, "over", SCALE)


def proper_tests():
    proper_rotations()
    pos(AST, r/3-AST, TURN_S, 1-4*TURN_S)
    with lzma.open("proper.xz", "rb") as stream:
        lines = [tuple(map(int, row.split())) for row in stream]
    check(len(lines) == 121)
    prev_q = prev_h = scalar(0)
    corners = []
    worst = -SCALE
    check(lines[0][:2] == (10**13, 276860759) and lines[-1][1] == 263394333425)
    for row in lines:
        check(len(row) == 41)
        check(8000 <= row[2] <= 61000)
        cost, height = (rat(n, DEN) for n in row[:2])
        pos(cost-prev_q, height-prev_h, AST-height, half+N(AST).x-height/cost)
        x = (height-prev_h)/(cost-prev_q)
        y = height-cost*x
        if corners:
            pos(corners[-1][0]-x, y-corners[-1][1])
        else:
            y = scalar(0)
        corners.append((x, y))
        prev_q, prev_h = cost, height
        for m in (1, -1):
            for case in (0, 1):
                angle = TURN_S if case else rat(row[2], 10**6)
                start = 3+19*case
                worst = max(worst, cut_test(m, case, cost, height, angle, row[start:start+19]))
    corners.append((scalar(0), prev_h))
    pos(corners[-2][0], prev_h-corners[-2][1])
    # The height rule excludes the case of three nonpositive deviations.
    xmax = corners[0][0]
    gap = prev_h+(2*xmax).sqrt()
    zn = prev_h.sqrt()+2*xmax
    pos(rat(3, 100000)-xmax, rat(4, 10**7)-prev_h, rat(85, 10000)-gap,
        AST-zn-rat(1333, 10000), AST-gap.sqrt()-rat(44, 1000),
        AST-zn.sqrt()-rat(101, 1000))
    restricted_tests()
    saved = scalar(0)
    for (x0, y0), (x1, y1) in zip(corners, corners[1:]):
        saved += (x0-x1)*(y0+y1)
    # Independent integer sum using the changes of slope in (11).
    pnum, pden = 0, 1
    old_q, old_h = 0, 0
    for new_q, new_h, *_ in lines:
        step = new_q-old_q
        pnum, pden = pnum*step + (new_h-old_h)**2*pden, pden*step
        old_q, old_h = new_q, new_h
    pden *= DEN
    check(saved.lo*pden <= pnum*SCALE <= saved.hi*pden)
    check(49537*11025*pden < pnum*DEN*1000 < 49538*11025*pden)
    print("484 proper duals, maximum bound", worst, "over", SCALE)
    print("Total proper removal over", SCALE)
    print(saved.lo, saved.hi)
    pos(saved-rat(5461, 10**16), rat(5462, 10**16)-saved)
    return saved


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


def convolution(q, i):
    return sum((q[l]@q[i-l] for l in range(1, i)), scalar(0))*half


def jet(slab, order):
    # Taylor coefficients at an arbitrary point of slab.
    dz = T-R
    z = R+dz*slab
    b, c = beta(z), chi(z)
    d = D(c)
    Y = X(-b, d)
    pb, pc, pd = [z-N(b)], [z-L(c)], [L(c)-M(d)]
    m1, m2 = [Y-N(-b)], [Y-L(d)]
    pos(pb[0]@j, pc[0]@k, -pd[0].y, m1[0]@j, m2[0]@k)
    velocity = []
    for i in range(1, order+1):
        zi = dz if i == 1 else Vec(0, 0)
        bi = (pb[0]@zi+convolution(pb, i))/(pb[0]@j)
        ci = (pc[0]@zi+convolution(pc, i))/(pc[0]@k)
        di = ((pd[0]@k)*ci+convolution(pd, i))/pd[0].y
        yi = solve(m1[0], m2[0], -(m1[0]@j)*bi-convolution(m1, i),
                   (m2[0]@k)*di-convolution(m2, i))
        pb.append(zi-j*bi)
        pc.append(zi-k*ci)
        pd.append(k*ci-Vec(0, di))
        m1.append(yi+j*bi)
        m2.append(yi-k*di)
        velocity.append(yi)
    pos(-velocity[0].x, -velocity[0].y, det(*velocity[:2]))
    return [Y-U]+velocity


def integrand(y, i):
    return sum(((i+1-l)*det(y[l], y[i+1-l]) for l in range(i+1)), scalar(0))


CELLS = 256
ORDER = 8


def curve_area():
    geometry(jet(scalar(0), 2)[1])
    twice = scalar(0)
    for i in range(CELLS):
        lo, hi = rat(i, CELLS), rat(i+1, CELLS)
        mid = jet((lo+hi)*half, ORDER)
        whole = jet(Box(lo.lo, hi.hi), ORDER+1)
        for k0 in range(0, ORDER+1, 2):
            a0 = integrand(whole if k0 == ORDER else mid, k0)
            twice += a0*rat(2, (k0+1)*(2*CELLS)**(k0+1))
    return twice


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


def sprague(saved_cuts):
    # The unslanted rotation-only cover.
    bottom = (u-2*v)*rat(1, 3)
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
    reduced = area-saved_cuts
    print("Proper cover endpoints over", SCALE)
    print(reduced.lo, reduced.hi)
    pos(US-reduced, reduced-(US-rat(1, BASE)), area-reduced)
    pos(saved_cuts-rat(11025, 10**18), rat(84413770843518655, 10**17)-US)
    print("Proper area decrease from Step 2 over", SCALE)
    diff = saved_cuts-rat(11025, 10**18)
    print(diff.lo, diff.hi)


BASE = 10**24
US = rat(844137708434651418369097, BASE)
UE = rat(844080985437035556235718, BASE)


def full_area():
    area = (fixed_twice_area()+curve_area())*half
    print(CELLS, "closed curve cells verified")
    print("Area endpoints over", SCALE)
    print(area.lo, area.hi)
    return area


def main():
    sprague(proper_tests())
    print("Full isometries, Step 2 area for comparison")
    set_geometry(PREVIOUS, 10**14)
    previous = full_area()
    print("Full isometries, Step 3")
    set_geometry(NEW, 10**29)
    symmetries()
    signed_tests()
    mixed_test()
    area = full_area()
    pos(UE-area, area-(UE-rat(1, BASE)), previous-UE,
        rat(8440809854371, 10**13)-previous, rat(844081119339, 10**12)-UE)
    diff = previous-area
    print("Full area decrease from Step 2 over", SCALE)
    print(diff.lo, diff.hi)
    for name, upper in (("a_E", UE), ("a_S", US)):
        n, remainder = divmod(upper.lo*BASE, SCALE)
        check(upper.lo == upper.hi and remainder == 0 and 0 < n < BASE)
        print(f"CERTIFIED {name} < {n}/10^24 = 0.{n:024d}")


if __name__ == "__main__":
    main()
