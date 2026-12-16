"""Exact support function certificates for chromatic and real AF Potts zeros."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from functools import lru_cache
from math import factorial

CHECKS = 0


def require(ok, label):
    global CHECKS
    if not ok:
        raise ArithmeticError(label)
    CHECKS += 1


S = 10**10
P = 240000  # half a turn
PI = F(314159265358979323846, 10**20)


def up(n, d):
    return -((-n) // d)


def hi(x):
    return up(x.numerator*S, x.denominator)


def lo(x):
    return x.numerator*S // x.denominator


def mul(a, b):
    return up(a*b, S)


def check_constants():
    def atan(d):
        return sum(F((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(18))
    mach = 16*atan(5) - 4*atan(239)
    require(PI < mach - F(4, 37*239**37) and
            mach + F(16, 37*5**37) < PI+F(1, 10**20), 'pi')
    require(F(4**34, factorial(34)) + F(1, 10**20) < F(1, S), 'cosine error')


@lru_cache(maxsize=16384)
def cos_up(j):
    j = abs((j+P) % (2*P)-P)
    x = (PI*j/P)**2
    v = F(1)
    for k in range(32, 0, -2):
        v = 1 - v*x/(k*(k-1))
    return hi(v)+1


def cos_max(l, r):
    if up(l, 2*P)*(2*P) <= r:
        return S
    return max(cos_up(l), cos_up(r))


def exp_up(x):
    require(0 <= x <= 2, 'exponential range')
    s = t = F(1)
    for j in range(1, 25):
        t = t*x/j
        s += t
    return hi(s+t*x/(25-x))


def weights(angle, h):
    # Upper and lower coefficients for an intermediate support.
    i, j = divmod(angle, h)

    def term(z):
        return (up(S*cos_up(P//2-z), -cos_up(P//2+h)),
                (-S*cos_up(P//2+z))//cos_up(P//2-h))
    return i, term(h-j), term(j)


def single(row, w, k=0):
    i, (a, al), (b, bl) = w
    x = row[(i+k) % len(row)]
    y = row[(i+k+1) % len(row)]
    return up((a if x >= 0 else al)*x+(b if y >= 0 else bl)*y, S)


class Arc:
    def __init__(self, m, l, r):
        h = 2*P//m
        require(2*P % m == 0 and h % 2 == 0 and l <= r, 'arc')
        self.scale = up(S*S, -cos_up(P-h//2))
        self.w0, self.w1 = weights(l, h), weights(r, h)
        self.inside = range(up(l, h), r//h+1)
        self.wide = l < r

    def bound(self, row, k=0):
        v = single(row, self.w0, k)
        if not self.wide:
            return v
        v = max(v, single(row, self.w1, k))
        for i in self.inside:
            v = max(v, row[(k+i) % len(row)])
        return mul(v, self.scale) if v > 0 else v

    def sweep(self, row):
        """Vectorized arc bound for all grid directions using integers."""
        m = len(row)
        i, (a, al), (b, bl) = self.w0
        j, (c, cl), (d, dl) = self.w1
        u = row[i % m:]+row[:i % m]
        v = row[j % m:]+row[:j % m]
        u.append(u[0])
        v.append(v[0])
        w = [max(u[k]*(a if u[k] >= 0 else al)+u[k+1]*(b if u[k+1] >= 0 else bl),
                 v[k]*(c if v[k] >= 0 else cl)+v[k+1]*(d if v[k+1] >= 0 else dl)) for k in range(m)]
        for idx in self.inside:
            sh = row[idx % m:]+row[:idx % m]
            w = [max(s, t*S) for s, t in zip(w, sh)]
        den = S*S
        return [up(t*self.scale, den) if t > 0 else up(t,S) for t in w]


def project(row, angle):
    return single(row, weights(angle, 2*P//len(row)))


class Certificate:
    def __init__(self, degree, radius, left, right, a, angle, lower, upper,
                 limit, n, end, size):
        self.d = d = degree
        self.n = n
        self.m = m = size
        self.end = end
        self.limit = limit
        self.a = a
        self.x = x = F(d or 1, 1)/radius
        self.p = angle
        self.lower, self.upper = lower, upper
        require(0 <= left < right <= P and -P//2 < lower <= 0 <= upper < P//2,
                'phase ranges')
        require(0 < a < S and x > 0 and (not d or d == n >= 2)
                and end >= 3*n and limit >= S, 'parameters')
        require(m >= 16 and m % 4 == 0 and n >= 2 and
                -P//2 < angle <= 0, 'direction grid')
        h = 2*P//m
        require(-cos_up(P-h//2)>0 and -cos_up(P//2+h)>0,
                'angular denominators')
        self.co = [cos_up(k*h) for k in range(m)]
        self.lin = [hi(x*cos_max(left-k*h+P, right-k*h+P)/S) for k in range(m)]
        self.c2 = hi((x*S/a)**2)
        self.arc2 = Arc(m, 2*(lower-right), 2*(upper-left))
        self.garc = Arc(m, angle+P+2*(lower-right), angle+P+2*(upper-left))
        self.slope = mul(hi(x), max(0, cos_max(left-angle, right-angle)))
        self.secant = up(S*S, -cos_up(P-h//2))
        if d:
            B = F(1, d-1)
            self.tail = [up(limit*(1+B).numerator**i, (1+B).denominator**i)
                         for i in range(2*n+1)]
            # A previous neighbor either overlaps the new neighborhood or
            # can be averaged as an independent binary field coordinate.
            target = x/(d*B)*(1+B)**d
            delta = min(B/(1+B), 1-target*S/(a*(1+B)))
            require(0 < delta < 1, 'discrete overlap saving')
            self.need0 = hi(target-delta*x/d*sum((1+B)**j for j in range(1, d)))
            self.need1 = hi(target)
        else:
            self.tail = [mul(limit, exp_up(F(i, n))) for i in range(2*n+1)]
            self.need0 = hi(x*2)
            self.need1 = mul(hi(x), exp_up(F(1)))

    def step(self, old):
        """One implication from the smaller graphs to the current graph."""
        n, m, end = self.n, self.m, self.end
        umax = mul(max(S, max(old[n])), self.secant)
        small = lo((self.x*S/umax)**2)

        def curvature(j, right=False):
            # Input field mass is at most j/n + 2. At the cutoff use
            # the polygon on the left and the radial bound on the right.
            k = j + 2*n
            if k > end or (k == end and right):
                return [mul(self.c2, self.tail[k-end])]*m
            row = list(map(max, self.co, old[k]))
            return [mul(self.c2 if v >= 0 else small, v)
                    for v in self.arc2.sweep(row)]

        out = [self.co]
        deriv = [0]*m
        acc = [0]*m
        prev = None
        lin = [up(f, n) for f in self.lin]
        for j in range(end):
            left = curvature(j, not self.d)
            if prev is not None:
                left = list(map(max, left, prev))
            if self.d:
                prev = left
                acc = [a+up(b, n) for a, b in zip(acc, deriv)]
                deriv = [b+up(v, n) for b, v in zip(deriv, left)]
            else:
                prev = list(map(max, left, curvature(j+1)))
                nxt = [b+up(v+w, 2*n) for b, v, w in zip(deriv, left, prev)]
                # Integrate the chord of the convex first primitive.
                acc = [a+up(b+c, 2*n) for a, b, c in zip(acc, deriv, nxt)]
                deriv = nxt
            vals = [u+(j+1)*f+max(0, w)
                    for u, f, w in zip(self.co, lin, acc)]
            if j:
                vals = [max(2*v-u, w) for u, v, w in zip(out[-2], out[-1], vals)]
            out.append(vals)
        require(all(2*v <= u+w for a, b, c in zip(out, out[1:], out[2:])
                    for u, v, w in zip(a, b, c)), 'convex supports')
        return out

    def evaluate(self, y, triangle=False):
        """Check the radial cutoff, root, sector, modulus and both tail endpoints."""
        n = self.n
        limit = self.limit
        ma = mul(max(y[-1]), self.secant)
        root = -y[n+1 if self.d else 2*n][self.m//2]
        low = -project(y[n], self.lower-P//2)
        high = -project(y[n], self.upper+P//2)
        pos = -y[n][self.m//2]
        base = -cos_up(P+self.p) - self.slope
        # Interpolate the modulus of R between degrees zero and one.
        u1 = max(y[n])
        require(u1 > 0, "upper radius")
        maxr = [mul(self.secant, up((2*n-i)*S+i*u1, 2*n)) for i in range(2*n+1)]
        supports = [max(self.garc.bound(y[0]), self.garc.bound(row)) for row in y]

        def gain(j):
            vals = []
            for i, u in enumerate(maxr):
                w = supports[j+i]
                vals.append(hi(self.x**2*w*S/(self.a if w >= 0 else u)**2))
            return -max(vals)

        g = [gain(j) for j in range(n+1)]
        if self.d:
            gam = sum((n-j-1)*g[j] for j in range(n-1))//(n*n)
        else:
            gam = sum((3*(n-j)-1)*g[j]+(3*(n-j)-2)*g[j+1]
                      for j in range(n))//(6*n*n)
        bonus = min(0, gam)
        if triangle and gam > 0 and self.slope >= 2*gam:
            require(not self.d, 'light triangle-free fields')
            bonus = 5*gam//6
        return (limit-ma, root, low, high, pos, base+bonus-self.a,
                base-self.need0, base+gam-self.need1)

# d = 0 denotes the continuous version. For finite degrees d = Delta - 1.
CASES = (
    (2, '5.94', 8, 80),
    (3, '9.63', 12, 50),
    (4, '13.32', 16, 42),
    (5, '16.99', 20, 38),
    (0, '3.67', 45, 46),
    (0, '3.65', 45, 46),
)


def make_cert(case, left, right):
    """Rational parameter choices only. Acceptance uses the eight final slacks."""
    d, C, end, cap = case
    radius = F(C)
    x = F(d or 1, 1)/radius
    triangle = C == '3.65'
    n, m = d or 10, 48
    if left == P//2:
        return Certificate(d, radius, left, right, S*(86 if d else 83)//100,
                           0, -58000, 58000, S*(19 if d else 20), n,
                           4*n if d else 45, 32)
    l = left//76
    mid = (left+right)//2
    p = int(x*cos_up(P//2+mid)/(S-x*cos_up(mid))*P/PI)
    margin = 1+l*l//9000 if l < 850 else 82
    if l < 300:
        margin = 1+l*l//25000
    ph = 48 if l < 400 else (80 if l < 900 else 170)
    if l < 240:
        if d in (0, 3, 5):
            m = 64
            ph = 43
        if triangle:
            n, end, cap, ph = 12, 72, 152, 36
            margin = -14+l//30
    elif triangle and l < 400:
        n, end, cap, ph = 10, 52, 73, 42
        margin = -4+(l-240)//22
    elif triangle and l == 400:
        ph, margin = 54, 15
    a = -cos_up(P+p)-mul(hi(x), max(0, cos_max(left-p, right-p)))-margin*S//1000
    return Certificate(d, radius, left, right, a, p, p-76*ph,
                       max(0, p+76*(ph+35)), cap*S//10, n, end, m)


def bins(case):
    d, C, _, _ = case
    width = 12 if C == '3.65' else (16 if d in (0, 3, 5) else 24)
    pts = list(range(0, 240, width))
    if C == '3.65':
        pts += list(range(240, 400, 20))
        pts += list(range(400, 850, 30))
    else:
        pts += [240, 280, 320, 360, 400, 455, 510, 565, 620, 675, 730, 785]
    pts += [850, 920, 1000, 1100, 1200, 1350, 1500]
    return [t*76 for t in pts]+[P//2, P]


def main():
    require(resource.getrlimit(resource.RLIMIT_AS) == (235_000_000,)*2, 'memory')
    check_constants()
    names = ('tail', 'root', 'lower ray', 'upper ray', 'right half-plane',
             'ratio modulus', 'tail at zero', 'tail at one')
    for case in CASES:
        d, C, _, _ = case
        pts = bins(case)
        require(pts[0] == 0 and pts[-1] == P, 'phase coverage')
        if d:
            require(F(C) < F('3.65')*d, 'small-degree triangle-free corollary')
        least = S
        longest = 0
        for left, right in zip(pts, pts[1:]):
            cert = make_cert(case, left, right)
            y = [[cert.limit]*cert.m]*(cert.end+1)
            for i in range(1, 33):
                y = cert.step(y)
                if i in (9, 14, 19, 24, 28, 32):
                    v = cert.evaluate(y, C == '3.65')
                    if min(v) > 0:
                        break
            require(len(v) == len(names), 'all inequalities present')
            for name, slack in zip(names, v):
                require(slack > 0, (name, C, left, right, slack))
            least = min(least, min(v))
            longest = max(longest, i)
        label = f'Delta <= {d+1}' if d else ('triangle-free' if C == '3.65' else 'general')
        print(f'PASS {label}  {C}  {len(pts)-1} bins  max depth {longest}'
              f'  minimum slack {least}/{S}', flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(CHECKS, "exact checks, 0 failures, peak RSS", rss, "KiB")


if __name__ == '__main__':
    main()
