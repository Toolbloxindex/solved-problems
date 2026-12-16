"""Exact certificates for single-choice prophet inequalities. Python 3.10+ on Linux."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, lcm, prod

checks = 0


def require(condition, reason):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(reason)


GAMMA = F(177, 250)
C = 1/GAMMA - 1
S = 10**12
Q = 10000


def ceildiv(a, b):
    return -(-a // b)


def envelopes(box, n):
    # All knots lie on the grid. Upper extrapolations use the lower
    # constraint at the other end of the chord.
    points = [(0, F(0), F(0)), *box, (n, F(1), F(1))]
    cuts = []
    for (i, l, u), (j, v, w) in combinations(points, 2):
        require(i < j and 0 <= l <= u <= 1 and 0 <= v <= w <= 1, "box shape")
        cuts.append((i, j, l, (v-l)/(j-i), False))
        if i:
            cuts.append((0, i, u, max(F(0), (v-u)/(j-i)), True))
        if j < n:
            cuts.append((j, n, w, max(F(0), (w-l)/(j-i)), True))
    # Integer scale divisible by every denominator of every line.
    m = lcm(C.denominator, *(z.denominator for _, _, a, b, _ in cuts for z in (a, b)))
    upper = [m]*(n+1)
    lower = [0]*(n+1)
    for i, j, a, slope, top in cuts:
        start = i
        if top and i == 0:
            start = j
        v, step = int(a*m), int(slope*m)
        v += (i-start)*step
        if top:
            for k in range(i, j+1):
                if v < upper[k]:
                    upper[k] = v
                v += step
        else:
            for k in range(i, j+1):
                if v > lower[k]:
                    lower[k] = v
                v += step
    if any(a > b for a, b in zip(lower, upper)):
        return None
    # The upper lines pair up at each knot. Their minimum is continuous.
    require(all(a <= b for a, b in zip(upper, upper[1:])), "upper shape")
    require(all(a <= b for a, b in zip(lower, lower[1:])), "lower shape")
    c = int(m*C)
    return ([m*S//(c+a) for a in upper],
            [ceildiv(m*S, c+b) for b in lower])


def horner(coeffs, a):
    value = 0
    for z in reversed(coeffs):
        value = z + value*a//Q
    return value


def bound_time(L, U, degree=8):
    n = len(L)-1
    # w in [L[i+1]/S, U[i]/S]. Use the exact product as chord weight.
    weights = [a*b for a, b in zip(L[1:], U)]
    constant = F(sum(L[1:])+sum(U[:-1]), S*n) - (1+C)*F(sum(weights), S*S*n)
    # A and derivative corrections in units 1/S.
    data = []
    m = [0]*(degree+1)
    f = [0]*(degree+1)
    area = y = y1 = 0
    for i, w in enumerate(weights):
        area += w
        a = ceildiv(area, n*S)
        data.append((a, L[i+1], y//(n*(i+1)), y1//(n*(i+1)), tuple(m), tuple(f)))
        # y and y1 are lower bounds on Y_0 and Y_1 in units 1/(n^2*S).
        y1 += y*L[i+1]//(n*S)
        y += i*i*max(0, L[i]-L[i+1]-1)
        for k in range(degree, 0, -1):
            m[k] += k*L[i+1]*m[k-1]//(n*S)
            f[k] += k*L[i+1]*f[k-1]//(n*S)
        m[0] = (i+1)*S//n
        f[0] += i*w//(S*n*n)
    # p grid concentrated at the two ends.
    ps = [0, 10]
    while ps[-1] < Q//2:
        ps.append(min(Q//2, (ps[-1]*5+3)//4))
    ps += [Q-a for a in reversed(ps[:-1])]
    require(ps[0] == 0 and ps[-1] == Q and
            all(a < b for a, b in zip(ps, ps[1:])), "probability partition")
    rows = []
    for p in ps[:-1]:
        row = [0]*(n+1)
        # Bucket by lower bound on s. All smaller p are safe to use
        # for the same transition if its actual probability is larger.
        for a, ell, y0, y1, m, f in data:
            j = n*horner(m, p)//S
            if j > n:
                break
            z = p*(y0+p*y1//Q)//Q
            require(z < S, "response denominator")
            b = a - p*ell*horner(f, p)//(Q*(S-z))
            if b > row[j]:
                row[j] = b
        for j in range(1, n+1):
            if row[j-1] > row[j]:
                row[j] = row[j-1]
        rows.append(row)
    # H(j/n) = h[j]/(n*S). Each edge certifies an average derivative.
    h = [0]
    cost = 0
    for j in range(1, n+1):
        best = 0
        start = 1
        for p, row in zip(ps[1:], rows):
            # Endpoint rounding can add at most two mesh steps.
            end = min(j, 2+(j+1)*p//Q)
            rate = row[j]
            for d in range(start, end+1):
                val = h[j-d]+d*rate
                if val > best:
                    best = val
            start = end+1
            if end == j:
                break
        require(start == j+1, "edge cover")
        h.append(best)
        if j == 1:
            cost += best
        else:
            cost += max(ceildiv(h[j-1]+best, 2*j-1),
                        ceildiv(j*h[j-1]+(j-1)*best, 2*j*(j-1)))
    return constant + F(cost, n*S)


def lower_certificate():
    # Coordinates are G(i/10). Intervals are always closed.
    stats = [0]*4
    worst = F(0)

    def visit(box, level):
        nonlocal worst
        n = (1100, 1300, 2000, 3600)[level]
        require(n % 10 == 0, "knot alignment")
        knots = [(n*i//10, lo, hi) for i, lo, hi in box]
        limits = envelopes(knots, n)
        if limits is None:
            stats[0] += 1
            return
        if sum(limits[1][:-1]) < n*S:
            stats[1] += 1
            return
        t = bound_time(*limits)
        if t <= 1:
            worst = max(worst, t)
            stats[2] += 1
            return
        stats[3] += 1
        require(level < 3, ("uncovered", box, t))
        if level == 0:
            halves = []
            for i, lo, hi in box:
                mid = (lo+hi)/2
                halves.append(((i, lo, mid), (i, mid, hi)))
            for part in product(*halves):
                visit(part, 1)
        elif level == 1:
            for j in range(4, 20):
                visit((box[0], (2, F(j,20), F(j+1,20)), *box[1:]), 2)
        else:
            visit(box, 3)

    for i, j, k in product(range(1,10), range(3,10), range(6,10)):
        visit(tuple((a, F(b,10), F(b+1,10)) for a,b in zip((1,3,6),(i,j,k))), 0)
    require(stats == [312, 76, 71, 19], "cover regression")
    print("Cover counts (empty, direct, potential, refined)", stats)
    print("Maximum potential bound on clock length", worst)
    require(0 < worst <= 1, "uniform clock")
    print("Prophet Secretary lower bound", GAMMA)


# The rates and payoffs in Table 3 of the December 14 candidate,
# DOI 10.5281/zenodo.25213527. Units are 1/100000.
TABLE = (
    (123086,1412), (123729,1408), (124372,1404), (125016,1388),
    (125660,1372), (126329,1375), (127002,1382), (127657,1331),
    (128309,1266), (128968,1306), (129630,1385), (130315,1389),
    (131012,1356), (131711,1356), (132411,1378), (133114,1368),
    (133820,1328), (134512,1299), (135189,1281), (135866,1273),
    (136546,1282), (137227,1272), (137911,1224), (138583,1180),
    (139221,1148), (139852,1120), (140450,1109), (141050,1095),
    (141664,1066), (142276,1039), (142865,1046), (143454,1052),
)
UNIT = 10**5
SAFE = 82221
PREC = 10**36


def instance(n):
    den = UNIT*n**3
    pairs = [(x, r*n*n) for x, r in TABLE] + [(n*n*UNIT, UNIT)]
    require(len(TABLE) == 32 and sum(r for _, r in TABLE) == 40690, "rates")
    require(all(x > SAFE and p > 0 for x, p in pairs), "positive data")
    require(all(a[0] < b[0] for a, b in zip(pairs, pairs[1:])), "levels")
    require(sum(p for _, p in pairs) < den, "zero mass")
    return pairs, den


def rounded_instance(n, upward):
    pairs, den = instance(n)
    div = ceildiv if upward else int.__floordiv__
    values = [x*PREC for x, _ in pairs]
    safe = SAFE*PREC
    weights = [0]*(len(values)+1)
    totals = weights.copy()
    for i in reversed(range(len(values))):
        weights[i] = weights[i+1]+pairs[i][1]
        totals[i] = totals[i+1]+pairs[i][1]*values[i]

    def transform(y):
        i = bisect_right(values, y)
        return y + div(totals[i]-weights[i]*y, den)

    a, w = 0, safe
    for k in range(1, n+1):
        a = transform(a)
        w = div(k*transform(w)+max(a, safe), k+1)

    # For an upper online value compute a lower prophet, and vice versa.
    d = safe
    previous = SAFE
    for i, (x, _) in enumerate(pairs):
        base = div((den-weights[i])*PREC, den)
        res, power = PREC, n
        while power:
            if power & 1:
                res = div(res*base, PREC)
            base = div(base*base, PREC)
            power //= 2
        require(0 <= res <= PREC, "power interval")
        d += (x-previous)*(PREC-res)
        previous = x
    return F(w, PREC*UNIT), F(d, PREC*UNIT)


def exact_dp(types, initial):
    for law in types:
        require(all(p >= 0 and x >= 0 for x, p in law) and
                sum(p for _, p in law) == 1, "probability law")

    def trans(i, y):
        return sum(p*max(x, y) for x, p in types[i])

    @lru_cache(None)
    def solve(state):
        if not any(state):
            return F(0), F(0)
        random = free = F(0)
        for i, count in enumerate(state):
            if count:
                rest = list(state)
                rest[i] -= 1
                r, v = solve(tuple(rest))
                random += count*trans(i, r)
                free = max(free, trans(i, v))
        return random/sum(state), free

    levels = sorted({F(0)} | {x for law in types for x, _ in law})
    d = F(0)
    for u, v in zip(levels, levels[1:]):
        d += (v-u)*(1-prod(sum(p for x, p in law if x < v)**k
                          for k, law in zip(initial, types)))
    r, v = solve(initial)
    require(GAMMA*d <= r <= v <= d, "exact DP bounds")
    return r, v, d


def cross_checks():
    # A two-type table against independent exact count DPs.
    for n in (2, 5, 11, 23):
        pairs, den = instance(n)
        rare = [(F(x, UNIT), F(p, den)) for x, p in pairs]
        rare.append((F(0), 1-sum(p for _, p in rare)))
        r, _, d = exact_dp([[(F(SAFE, UNIT), F(1))], rare], (1, n))
        lo, high_d = rounded_instance(n, False)
        hi, low_d = rounded_instance(n, True)
        require(lo <= r <= hi and low_d <= d <= high_d, "rounded DP")
    # Independent labeled permutations and outcome enumeration.
    a = [(F(1), F(1))]
    b = [(F(0), F(1,2)), (F(2), F(1,2))]
    c = [(F(0), F(2,3)), (F(1), F(1,4)), (F(11), F(1,12))]
    d = [(F(1,3), F(4,5)), (F(7), F(1,5))]
    for laws, counts in [([a,b], (1,1)), ([a,b,c,d], (1,2,2,1)),
                         ([c], (5,)), ([a,b,c], (2,1,1))]:
        r, v, m = exact_dp(laws, counts)
        labels = [law for law, k in zip(laws, counts) for _ in range(k)]
        prophet = sum(max(x for x, _ in outcome)*prod(p for _, p in outcome)
                      for outcome in product(*labels))
        require(m == prophet, "outcome enumeration")
        best = F(0)
        for order in permutations(labels):
            y = F(0)
            for law in reversed(order):
                y += sum(p*max(0, x-y) for x, p in law)
            best = max(best, y)
        require(v == best, "permutation enumeration")
        if len(laws) == 1:
            require(v == r, "iid order")
        if len(laws) == 2:
            require((r,v,m) == (F(5,4), F(3,2), F(3,2)), "two labels")
    print("Exact finite DP cross-checks passed")


def upper_certificate():
    a, high = rounded_instance(250000, False)
    b, low = rounded_instance(250000, True)
    require(0 < a <= b <= low <= high, "hard instance")
    require(F(7226367132, 10**10) < a/high <= b/low < F(7226367133, 10**10),
            "finite upper certificate")
    print("Hard instance ratio in", a/high, "to", b/low)
    print("Prophet Secretary strict upper bound", F(722637, 10**6))


def log_bounds(b):
    # -log b = 2 atanh((1-b)/(1+b)).
    x = (1-b)/(1+b)
    require(0 <= x < 1, "log argument")
    lower = sum(2*x**k/k for k in range(1, 26, 2))
    return lower, lower + 2*x**27/(27*(1-x*x))


def integral(c, b, moment=False):
    """Enclose the integral of y^moment/(c + y*(1-log y)) from 0 to b."""
    n = 512
    h = F(1, 2*n)
    scale = 10**32
    poly = sum(h**j/factorial(j) for j in range(10))
    upper = poly + 2*h**10/factorial(10)
    r = int(poly*scale)
    t = ceildiv(upper.numerator*scale, upper.denominator)
    u = v = scale
    lower_sum = upper_sum = 0
    stop = 24*2*n
    l, w = log_bounds(b)
    l0 = int((1+l)*scale)
    l1 = ceildiv((1+w).numerator*scale, (1+w).denominator)
    ratio = c/b
    require(ratio > 0 and scale % (2*n) == 0, "quadrature")
    for j in range(stop+1):
        factor = 1 if j in (0, stop) else (4 if j % 2 else 2)
        low_d = l0 + j*(scale//(2*n)) + ratio.numerator*u//ratio.denominator
        high_d = l1 + j*(scale//(2*n)) + ceildiv(ratio.numerator*v, ratio.denominator)
        numerator = scale**2
        if moment:
            numerator *= b.numerator*scale
            low_d *= b.denominator*u
            high_d *= b.denominator*v
        lower_sum += factor*(numerator//high_d)
        upper_sum += factor*ceildiv(numerator, low_d)
        if j != stop:
            u, v = u*r//scale, ceildiv(v*t, scale)
    err = F(24*150, 384*n**4)
    return (F(lower_sum, 6*n*scale)-err,
            F(upper_sum, 6*n*scale)+err+F(scale, u)/ratio)


def benchmark_checks():
    a, b = F(74544033, 10**8), F(74544034, 10**8)
    require(integral(1/a-1, F(1))[1] < 1 < integral(1/b-1, F(1))[0], "iid root")
    print("Classical iid constant strictly between", a, "and", b)
    b = F(82067101, 10**8)
    c0, c1 = F(23293539, 10**8), F(23293540, 10**8)
    require(integral(c1, b)[1] < 1 < integral(c0, b)[0], "blind root")
    l, w = log_bounds(b)
    ends = [1-integral(c0, b, True)[1], 1-integral(c1, b, True)[0],
            b/(c1+b*(1+w)), b/(c0+b*(1+l))]
    lo, hi = F(675006, 10**6), F(675007, 10**6)
    require(lo < min(ends) <= max(ends) < hi, "two-test objective")
    print("Blind two-test optimum strictly between", lo, "and", hi)
    print("Blind strict upper bound", hi)


if __name__ == "__main__":
    cross_checks()
    upper_certificate()
    benchmark_checks()
    lower_certificate()
    print("Checks", checks, "failures", 0)
    print("Peak RSS (KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
