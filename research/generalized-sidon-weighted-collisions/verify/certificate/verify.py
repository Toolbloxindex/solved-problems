"""Integer verification for interval kernels, branch covers and finite bounds."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


def check(ok, label):
    if not ok:
        raise ValueError(label)


def toeplitz(t):
    """Rounded leading elimination rows with rigorous residual bounds."""
    scale = 1 << 132
    n = len(t)
    a = [scale]
    err = 0
    size = max(map(abs, t))
    least = None
    largest = 0
    norm = 0
    for k in range(n):
        diag = sum(x*y for x, y in zip(a, t))
        check(diag > 0, ("diagonal", k))
        least = diag if least is None else min(least, diag)
        largest = max(largest, err)
        norm = max(norm, sum(map(abs, a)))
        if k+1 == n:
            break
        cross = sum(x*y for x, y in zip(a, t[k+1:0:-1]))
        r = (cross*scale+diag//2)//diag
        # The last new inner product has its own residual.
        err = max((err*(scale+abs(r))+scale-1)//scale,
                  (abs(cross*scale-r*diag)+scale-1)//scale)
        err += (k+1)*size
        a.append(0)
        a = [x-((r*y) >> 132) for x, y in zip(a, reversed(a))]
    check(least*scale > n*largest*norm, "leading determinants")


def rectangle(h, v, ell):
    check(min(h) >= 0 and min(v) >= 0 and ell >= 0, "collision signs")
    n = len(h)-1

    def refine(a):
        res = []
        for x, y in zip(a, a[1:]):
            res.extend((x+x, x+y))
        return res+[2*a[-1]]

    H, V = refine(h), refine(v)
    for r in range(n+1):
        check(H[r] <= v[r]+ell, "double")
        x = H[r]
        for s in range(r, 2*n-r+1):
            if 2*(x+H[s]) > V[s-r]+V[s+r]:
                raise ValueError(("two lengths", r, s))


def cost(w, h, v, g):
    linear = w+h+(g-1)*v
    if not h:
        check(linear <= 0, "unbounded cost")
        return 0
    j = max(0, linear//(2*h))
    return max(a*(linear-a*h) for a in (j, j+1))


def trapezoid(x):
    return 2*sum(x)-x[0]-x[-1]


def subdivide(w, u, h, v, ell, p):
    # Recompute the integer envelope after subdividing each cell.
    r = 16

    def refine(a):
        return [(r-j)*x+j*y for x, y in zip(a, a[1:])
                for j in range(r)]+[r*a[-1]]

    return refine(w), refine(u), refine(h), refine(v), r*ell, r*p


def finite(w, c, u, ell, g, p, bound, offset):
    n = len(w)-1
    mass = trapezoid(c)+g*trapezoid(u)
    q = F(mass, n*p)
    check(0 < q < bound**2, ("leading", q))
    a = w[0]+2*(g-1)*ell
    check(0 < a <= 2*p*offset, ("offset", a, p))
    y = [x+g*(v+t) for x, v, t in zip(c, u[n:], reversed(u[:n+1]))]
    jump = n*sum(max(0, x+z-2*v) for x, v, z in zip(y, y[1:], y[2:]))
    delta = 2*p*offset-a
    cushion = delta**2+4*p*delta*isqrt(500*q.numerator//q.denominator)
    base = 4*p*(c[0]+y[-1])+cushion-a*a
    check(base > 0, "tail margin")
    # A hinge at i/n has error proportional to {Ni/n}(1-{Ni/n}).
    for N in range(500, (p*jump+base-1)//base):
        rem = [(N*i) % n for i in range(1, n)]
        err = sum(t*(n-t)*(x+z-2*v)
                  for t, x, v, z in zip(rem, y, y[1:], y[2:]))
        check(4*p*err <= base*n*N, ("tail", N))
    for N in range(1, 500):
        total = g*u[n]*N
        for r in range(1, N):
            i, rem = divmod(n*r, N)
            total += (N-rem)*y[i]+rem*y[i+1]
        rhs = 2*total//N
        cap = g*(2*N-1)-(g-1)
        count = (isqrt(1+8*cap)-1)//2
        k = min(N, count, (a+isqrt(a*a+4*p*rhs))//(2*p))
        if g == 2 and offset >= F(399, 100):
            # The companion row independently holds for every N.
            k = min(k, (357+isqrt(22055425**2*N)//100000)//100)
        check(max(0, k-offset)**2 <= q*N, ("small", N, k, q))
    return q


def mixed(w, u, d, p, g):
    n = len(w)-1
    l = [x+(2*g-1)*d for x in w]
    v = F(sum(x*x+x*y+y*y for x, y in zip(l, l[1:])), 3*n)
    b = F(trapezoid(u), 4*n)
    check(v > 0 and d > 0 and p > 0, "mixed signs")
    gap = p+(2*g-1)*d-b*F(1502665, 1000000)
    return 4*g*p/(v/(2*d)+4*g*b), max(0, gap)**2/v


def fine(arg):
    name, g, target, offset = arg
    data = Path(name+".txt").read_text(encoding="ascii").splitlines()
    n, d, p, z, *rest = map(int, data[0].split())
    check(n == 3072 and len(data) == n+2 and min(d, p) > 0, "dimensions")
    rows = [list(map(int, row.split())) for row in data[1:]]
    check(all(len(x) == (4 if offset else 2) for x in rows), "columns")
    w, u, *hv = zip(*rows)
    check(min(u) >= 0, "sum sign")
    full = u[:0:-1]+u
    toeplitz([x+y-p for x, y in zip(w, u)])
    toeplitz([x-y-z for x, y in zip(w, u)])
    if offset:
        ell, = rest
        h, v = hv
        rectangle(h, v, ell)
        w, full, h, v, ell, p = subdivide(w, full, h, v, ell, p)
        c = [cost(x, y, a, g) for x, y, a in zip(w, h, v)]
        q = finite(w, c, full, ell, g, p, F(target, 10**7), F(offset, 100))
        if name == "g2":
            check(q == F(99898103427537138487, 20539073158288900096), "intermediate")
        if name == "g2short":
            check(q == F(598681991545483835179, 123063404447529172992), "short")
        if name == "g2tight":
            check(q == EXACT[2], "fine square")
        if name == "g2cap":
            check(q == F(598831711572835785217, 123104506090965565440), "companion")
        result = (name, q, F(offset, 100))
    else:
        lower, energy = mixed(w, full, d, p, g)
        check(lower > F(target, 10**7), "mixed target")
        if g == 3:
            check(energy > F(1233176, 10**6), "peak energy")
        result = (name, lower, energy)
    print(*result, flush=True)


FINE = [
    ("g2tight", 2, 22053961, 415), ("g2short", 2, 22056350, 345),
    ("g2", 2, 22054043, 399), ("g2cap", 2, 22055425, 357),
    ("g3", 3, 28374148, 331), ("g3cap", 3, 28375762, 300),
    ("mix2", 2, 16123017, 0), ("mix3", 3, 14853713, 0)
]


def ldl(a):
    """Integer lower enclosures for dense Schur complements."""
    n = len(a)
    for k in range(n):
        d = a[k][k]
        check(d > 0, ("LDL", k, d))
        col = [row[k] for row in a[k+1:]]
        for i in range(k+1, n):
            x = a[i]
            b = x[k]
            for j in range(k+1, i+1):
                x[j] -= (b*col[j-k-1])//d
            x[i] -= n-k-1


def slopes(f):
    d = [0]+[y-x for x, y in zip(f, f[1:])]+[0]
    return ([max(0, x, y) for x, y in zip(d, d[1:])],
            [max(0, -x, -y) for x, y in zip(d, d[1:])])


def dense(w, u, p, box, nt, lam, z, scale, sins, coses):
    n = len(w)-1
    check(len(lam) == 3*len(box)+2*nt and min(lam) >= 0, "multipliers")
    check(len(z) == n+1 and min(z) >= 0, "vector")
    check(len(u) == 2*n+1 and min(u) >= 0 and p > 0, "kernel")
    check(0 <= nt <= min(len(sins), len(coses)), "counts")
    unit = 16*scale**2
    lin = [-x*(unit//2) for x in z]
    alpha = -p*unit
    left, right = [], []
    for r, (k, lo, hi) in enumerate(box):
        f = sins[k-1]
        a, b = lo*scale//1000, hi*scale//1000
        x, y, t = lam[3*r:3*r+3]
        alpha += 16*(x*a*b+(t*a-y*b)*scale)
        c = 8*((y-t)*scale-x*(a+b))
        lin = [v+c*s for v, s in zip(lin, f)]
        left.append((16*x, f))
        left.append((-x, list(map(max, *slopes(f)))))
    for c, f in zip(lam[3*len(box):], coses[:nt]+sins[:nt]):
        right.append((16*c, f))
        for d in slopes(f):
            left.append((-4*c, d))
    A, B = [], []
    for i in range(n+1):
        a = [(w[i-j]+u[i+j])*unit+alpha+lin[i]+lin[j] for j in range(i+1)]
        b = [(w[i-j]-u[i+j])*unit for j in range(i+1)]
        for row, terms in ((a, left), (b, right)):
            for c, f in terms:
                x = c*f[i]
                if x:
                    for j in range(i+1):
                        row[j] += x*f[j]
        A.append(a)
        B.append(b)
    ldl(A)
    v = B[-1]
    ldl([[x-v[i]-v[j]+v[n] for j, x in enumerate(row)]
         for i, row in enumerate(B[:-1])])


def cover(boxes, region):
    if any(all(lo <= region[k][0] and hi >= region[k][1]
               for k, (lo, hi) in box.items()) for box in boxes):
        return
    for k, (lo, hi) in region.items():
        edges = sorted({t for box in boxes for t in box.get(k, ()) if lo < t < hi})
        for t in edges:
            l = [b for b in boxes if b.get(k, (-1000, 1000))[1] <= t]
            r = [b for b in boxes if b.get(k, (-1000, 1000))[0] >= t]
            if l and r and len(l)+len(r) == len(boxes):
                cover(l, region | {k: (lo, t)})
                cover(r, region | {k: (t, hi)})
                return
    raise ValueError(("uncovered", region))


def energy_bound(w, u, p, peak):
    n = len(w)-1
    mu = F(trapezoid(w), 2*n)
    var = F(sum(x*x+x*y+y*y for x, y in zip(w, w[1:])), 3*n)-mu**2
    gap = p-mu-peak*F(trapezoid(u), 4*n)
    check(var > 0, "variance")
    return 1+max(0, gap)**2/var


def load_tree(name):
    import json
    raw = Path(name+".json").read_text(encoding="ascii")
    check(all(ch in "0123456789[], -\r\n" for ch in raw), "integer arrays")
    scale, sins, coses, data = json.loads(raw)
    check(scale > 0 and scale % 1000 == 0, "table scale")
    n = len(sins[1])-1
    check(n > 0 and sins[1] == [-x for x in reversed(sins[1])], "reflection")
    for f in sins+coses:
        check(len(f) == n+1 and max(map(abs, f)) <= scale, "coordinate")
    boxes = []
    for row in data:
        box = {}
        for k, lo, hi in row[0]:
            check(1 <= k <= len(sins) and -1000 <= lo < hi <= 1000 and k not in box,
                  "box")
            box[k] = (lo, hi)
        boxes.append(box)
        check(len(row[4]) == n+1, "grid")
    region = {k: (-1000, 1000) for k in range(1, len(sins)+1)}
    region[2] = (0, 1000)
    cover(boxes, region)
    return [(row, scale, sins, coses) for row in data]


def leaf(job):
    row, scale, sins, coses = job
    box, nt, lam, z, w, u, h, v, ell, p = row
    dense(w, u, p, box, nt, lam, z, scale, sins, coses)
    if h:
        check(len(w) == len(h) == len(v), "lengths")
        rectangle(h, v, ell)


def discrete(arg):
    job, g, bound, offset = arg
    leaf(job)
    row = job[0]
    w, u, h, v, ell, p = row[4:]
    check(len(h) == len(w), "missing collision array")
    w, u, h, v, ell, p = subdivide(w, u, h, v, ell, p)
    c = [cost(x, y, a, g) for x, y, a in zip(w, h, v)]
    return finite(w, c, u, ell, g, p, bound, offset)


def continuous(arg):
    job, targets = arg
    leaf(job)
    w, u, h, v, ell, p = job[0][4:]
    for g, goal in targets:
        target = F(goal, 10**7)
        if g:
            lower = energy_bound(w, u, p, target)
            check(lower > target*F(2*g-1, 2*g), ("mixed", g, target))
        else:
            lower = energy_bound(w, u, p, F(1502665, 10**6))
            check(lower > target, ("trade", target))


DISCRETE = [
    (3, 28328121, 265), (4, 33303266, 182),
    (5, 37372533, 242), (6, 41236398, 182),
    (7, 44733099, 158), (8, 47945358, 171)
]

CONTINUOUS = [
    ("m3", [(3, 14891176)]),
    ("m4", [(4, 14411575)]),
    ("m5", [(5, 14251068), (6, 14086874)]),
    ("m7", [(7, 13990768), (8, 13910037)]),
    ("trade", [(0, 12350203)])
]


EXACT = {
    2: F(74950364858806345615, 15409926444181929984),
    3: F(656008832439637069, 81747438899503104),
    4: F(1362594063026311561, 122855001346117632),
    5: F(863383759050922213, 61815704523343872),
    6: F(86858034257427739, 5107972666728960),
    7: F(3049863462322268423, 152413151178694656),
    8: F(130016169325559933, 5655932854464512)
}


def comparisons():
    quoted = [2284872698028, 2949751129241, 3490186621641, 3920145408142, 4289880000000]
    for g, q in EXACT.items():
        costa = F(quoted[g-2], 10**12)**2 if g <= 6 else F(1920000*g, 624193)
        check(q < costa, "Costa comparison")
        check((q < F(25*g, 9)) == (g <= 4), "peak comparison")
        check((q < F(400*g, 143)) == (g <= 5), "second peak comparison")


def main():
    from multiprocessing import get_context
    with get_context("fork").Pool(4) as pool:
        pool.map(fine, FINE, 1)
        for g, target, b in DISCRETE:
            jobs = load_tree("d"+str(g))
            bound, offset = F(target, 10**7), F(b, 100)
            args = [(job, g, bound, offset) for job in jobs]
            q = max(pool.map(discrete, args, 1))
            check(q == EXACT[g], "branch maximum")
            print("g", g, "leaves", len(jobs), "q", q, "offset", offset, flush=True)
        for name, targets in CONTINUOUS:
            jobs = load_tree(name)
            pool.map(continuous, [(job, targets) for job in jobs], 1)
            print(name, "leaves", len(jobs), "strict bounds",
                  [(g, F(v, 10**7)) for g, v in targets], flush=True)
    comparisons()
    print("PASS")


if __name__ == "__main__":
    main()
