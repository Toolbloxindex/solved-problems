"""Exact finite certificates for POSITIVE_P_ENERGY_RESULTS.md, Python 3."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt


def check(ok, *info):
    if not ok:
        raise ValueError(info)


def div(x, y):
    q = F(y)
    return F(x) * F(q.denominator, q.numerator)


def ceil(x, y):
    return -((-x) // y)


S = 1 << 84


def fixed(x, up=False):
    a = F(x) * S
    return ceil(a.numerator, a.denominator) if up else a.numerator // a.denominator


def mul(x, y, up):
    return ceil(x*y, S) if up else x*y // S


def square_root(x, up):
    a = isqrt(x*S)
    return a + int(up and a*a < x*S)


def root(x, n, up):
    if n == 1 or x == 0:
        return x
    if n % 2 == 0:
        return root(square_root(x, up), n//2, up)
    v = x * S**(n-1)
    a = 1 << ceil(v.bit_length(), n)
    while True:
        b = ((n-1)*a + v//a**(n-1))//n
        if b >= a:
            return a + int(up and a**n < v)
        a = b


def power(x, a, b=1, up=False):
    check(x >= 0 and a >= 0 and b > 0)
    if a == 0:
        return S
    g = gcd(a, b)
    a, b = a//g, b//g
    y = root(x, b, up)
    z = S
    while a:
        if a % 2:
            z = mul(z, y, up)
        a //= 2
        y = mul(y, y, up)
    return z


def pw(x, a, b=1, up=False):
    return F(power(fixed(x, up), a, b, up), S)


def logarithm(x):
    # Return rigorous scaled bounds using the atanh series.
    check(x > 0)
    k = x.bit_length() - S.bit_length()
    if k < 0:
        a, b = x << (-k), S
    else:
        a, b = x, S << k

    def series(v, w):
        t = (v-w)*S//(v+w)
        z = t*t//S
        h = 0
        for j in range(32):
            h += t//(2*j+1)
            t = t*z//S
        return 2*h
    h = series(a, b)
    l = series(2, 1)
    error = (1+abs(k))*4096
    return h+k*l-error, h+k*l+error


# First degree, last degree, support endpoint and multipliers in millionths.
DUAL = (
    (2, 2, 2, 0, 523255, 246680),
    (3, 3, 8, 341656, 598588, 180142),
    (4, 4, 8, 456415, 670662, 173634),
    (5, 5, 8, 556213, 727580, 168466),
    (6, 6, 8, 644408, 774504, 164180),
    (7, 7, 8, 722563, 814373, 160545),
    (8, 8, 8, 792932, 849068, 157366),
    (9, 9, 9, 990020, 871636, 146569),
    (10, 10, 10, 1185576, 890904, 137379),
    (11, 12, 12, 1482799, 898612, 124017),
    (13, 15, 15, 1935544, 916682, 108175),
    (16, 16, 16, 2304243, 965262, 101817),
    (17, 18, 18, 2561650, 964649, 94893),
    (19, 22, 22, 3037322, 962676, 83806),
    (23, 29, 29, 3830092, 963485, 69950),
    (30, 40, 40, 5012979, 967568, 56042),
    (41, 60, 60, 6706482, 953425, 42084),
    (61, 90, 90, 9236434, 951877, 31099),
    (91, 135, 135, 12471281, 940662, 22815),
    (136, 200, 200, 16498117, 923520, 16781),
    (201, 270, 270, 21444178, 930189, 13159),
    (271, 319, 320, 26257005, 957112, 11398),
)


def certificate(R, a, b, c):
    # Integrate the negative parts by chords with a one-sided error.
    # The ordinate unit is one over (million times S squared).
    N = 2048
    U = 10**6
    step = (R*S)//N
    check(step*N == R*S and c >= 0)
    total = 0
    for i in range(N+1):
        t = i*step
        log_t = logarithm(t)[0] if i else 0
        plus = t*(2*U*log_t+(1400000-2*b)*S)-a*S*S-3*c*t*t
        minus = a*S*S-2*b*S*t+3*c*t*t
        total += (1 if i in (0, N) else 2)*(min(plus, 0)+min(minus, 0))
    h = F(R, N)
    # First cell for 2t log t, then harmonic sum <= 1 + log(N) < 10.
    check(N == 2**11 and 11*logarithm(2*S)[1] < 9*S)
    return F(total*R, 2*N*U*S*S)-h*h*(F(1, 2)+F(10, 6)+F(c*R, 2*U))


def log_jumps():
    start = 2
    for d, e, R, a, b, c in DUAL:
        check(d == start and d <= e and R >= (2 if e == 2 else max(8, e)))
        v = certificate(R, a, b, c)
        for k in range(d, e+1):
            q = k-int(k <= 8)
            goal = 1 if q == 1 else F(52+32*(q-2), 25)
            if k >= 16:
                goal += F(32, 25)
            earned = v+F(2*k*b, 10**6)
            check(earned > goal+F(1, 100), 'dual', k, v)
            if k == 4:
                check(earned > F(342, 100) and goal == F(336, 100))
        start = e+1
    check(start == 320)
    # Large degrees and the retained components of degree at most 15.
    check((2*320-64)**2 > 2*320*512 and 512**2 == 64**3)
    check(64*(F(logarithm(64*S)[0], 2*S)+F(1, 5)) > 110*F(32, 25))
    R, r = F(39, 20), F(577, 1000)
    check(110*(R*R-1)**2 > (15*R)**2 and (F(3, 2)*R*r)**2 < (2-r)**3)
    check(r*(F(logarithm(fixed(110*r))[0], 2*S)+F(1, 5)) > F(32, 25)*F(111, 110))
    print('PASS logarithmic jump,', len(DUAL), 'dual rows and all large degrees')


def path_cost():
    # Coefficientwise comparison of exponential series on the unit interval.
    # Work in powers of h, with the n-th coefficient scaled by n factorial.
    log2, log3 = (F(logarithm(j*S)[1], 2*S) for j in (2, 3))
    phi = (S+square_root(5*S, True)+1)//2
    logphi = F(logarithm(phi)[1], S)
    s5 = F(square_root(5*S, True), S)
    u = F(3, 10)
    for q, goal, B, k in ((1, F(1), log2, 2), (2, F(52, 25), log3, 3),
                           (1, F(32, 25), logphi, 0)):
        check(0 < B < F(3, 5))
        v = goal-q
        check(v >= 0)
        # Truncate the lower bound. After division by h, all prefixes
        # of the unscaled ordinary coefficients dominate the entire tail.
        fac, prefix = 1, F(0)
        for j in range(1, 15):
            fac *= j
            right = q*u**j + (F(q, 2)+v)*j*u**(j-1)
            if j >= 2:
                right += F(1, 2)*v*j*(j-1)*u**(j-2)
            left = (k if k else (3 if j % 2 == 0 else s5))*B**j
            prefix += div(right-left, fac)
            check(prefix > div(6*F(3, 5)**15, 1307674368000))
        check(fac*15 == 1307674368000)
    print('PASS normalized path costs on the full interval from 2 to 3')


def arc(x, n):
    return sum((-1)**i * div(x**(2*i+1), 2*i+1) for i in range(n))


def cosine(x, n):
    a = s = F(1)
    for i in range(1, n):
        a *= div(-x*x, (2*i-1)*2*i)
        s += a
    return s


def lead_constants():
    # Machin and alternating series
    pi = F(314159, 100000)
    pi_hi = pi+F(1, 100000)
    check(pi < 16*arc(F(1, 5), 10)-4*arc(F(1, 239), 5))
    check(pi_hi > 16*arc(F(1, 5), 11)-4*arc(F(1, 239), 4))
    check(F(4, 1)-pw(2, 1, 2, True) > F(646, 250))
    check(8**9 < 2**32 and 5**6 < 2**32)
    check((1-cosine(4*pi_hi*F(1, 7), 10))*F(1, 2) < F(614, 1000))
    check(3*cosine(pi_hi*F(1, 10), 8)*cosine(2*pi_hi*F(1, 15), 8) >
          F(2074, 1000)*2*pi_hi*F(1, 5))
    check(F(5, 4)*F(81, 100) == F(81, 80))
    for n in range(5, 9):
        def sin2(j, k, upper):
            arg = (pi_hi if upper else pi)*F(2*j, k)
            return (1-cosine(arg, 12 if upper else 13))*F(1, 2)
        check(sin2(1, n+1, False)+sin2(2, n+1, False) > sin2(2, n, True))
    check(6*pi_hi**2 < 14**2)
    check(F(36, 100)**4 == F(1679616, 10**8) < F(168, 10000))
    check(F(729, 131072)*pi > F(1747, 100000))
    check(sum(F(1, j**3) for j in range(1, 201))+F(1, 80000) < F(12021, 10000))
    check(sum(F(1, j**3) for j in range(1, 6))+F(1, 50) < F(121, 100))
    check((4**4) > 3*3**4)
    for m, r, s, h, k, disc in (
            (5, F(8, 5), F(32, 25), 95, F(3, 4), F(-29964, 100)),
            (6, F(7, 4), F(153, 100), 100, F(4, 5), F(-2667175, 10000))):
        check(logarithm(m*S)[0] > S*r and 2*s <= r*r)
        check((h-13*r)**2 - 52*(h+13*s) == disc < 0)
        limit = F(1987 if m == 5 else 1958, 10000)
        check(F(4, 3)*k*F(m+1, m)*F(121, 100)*F(13, h) < limit < F(1, 5))
    check(F(729, 131072)*pi > F(9, 25)**4 and 16 > 5*pi_hi and 8 < 3*pi)
    # Polynomial identities via interpolation at more points than the degree.
    for j in range(6):
        check(j**3*(2*j+5)-(j+1)**3*(2*j-3) == 2*j**3+3*j*j+7*j+3)
        check(6*j*j-8*j-j**3 == -j*(j-2)*(j-4))
    check(sum(F(a*2**(i+1), 2*(i+1)) for i, a in enumerate((0, -8, 6, -1))) == -2)
    check(12 + F(9+6, 4)-4 == F(47, 4))
    # Root and weight bounds for the two infinite trees
    l, c = F(2058171, 10**6), F(223606, 10**6)
    L, C = F(20935, 10000), F(2594, 10000)
    check(2 < l and (l*l-2)**2 < 5 and 20*c*c < 1)
    f = lambda x: (x*x-4)*(x*x-1)**2-x*x
    check(2 < L and f(L) < 0 < f(L+F(1, 10000)))
    check(C*(div(L, pw(L*L-4, 1, 2))+div(L*L+1, (L*L-1)**2)) < 1)
    g = F(2867, 100000)
    check(logarithm(fixed(l*F(1, 2)))[0] > g*S)
    check(49*(div(2, l))**12 < 24*pi*F(6788, 10000)**2)
    check(F(49, 144) < 4*pi*F(27182, 10000)*g*F(5895, 10000)**2)
    e = term = F(1)
    for j in range(1, 11):
        term *= F(1, j)
        e += term
    check(e > F(27182, 10000))
    # Endpoints for the convex ratios and their degree derivatives
    check(pw(2, 9, 4, True)+F(2, 5) < pw(3, 3, 2))
    for j in (12, 17, 20):
        u = pw(2, j-4, 4, True)
        if j <= 17:
            check(u+F(3, 5) < pw(3, j, 8))
            check(F(41, 25)*u+F(4, 5) < pw(4, j, 8))
            check(F(16, 25)*u+F(1, 5) < F(j, 8)*pw(4, j-8, 8))
        if j >= 17:
            check(3*u+F(6, 5) < pw(5, j, 8))
            check(F(2, 3)*u+F(1, 5) < F(j, 8)*pw(5, j-8, 8))
            check(4*u*pw(div(2, 17*pi), 1, 2, True)+F(2, 5) < pw(3, j, 8))
            check(u+F(3, 5) < pw(F(47, 8), j, 12))
    # Check the intermediate decimals used in the audit as rationals.
    u = pw(2, 13, 4, True)
    check(pw(2, 9, 4, True)+F(2, 5) < F(516, 100) < pw(3, 3, 2))
    check(u+F(3, 5) < F(1012, 100) < F(1032, 100) < pw(3, 17, 8))
    check(F(41, 25)*u+F(4, 5) < F(1641, 100) < F(1902, 100) < pw(4, 17, 8))
    check(F(16, 25)*u+F(1, 5) < F(629, 100) < F(1010, 100) < F(17, 8)*pw(4, 9, 8))
    check(F(2, 3)*u+F(1, 5) < F(655, 100) < F(1299, 100) < F(17, 8)*pw(5, 9, 8))
    check(F(32, 3)+F(1, 5) < F(1087, 100) < F(2795, 100) < F(5, 2)*pw(5, 3, 2))
    check(pw(2, 13, 4) > 3*F(317, 100))
    for j, a, b in ((17, 778, 1228), (20, 1279, 1912)):
        u = pw(2, j-4, 4, True)
        check(4*u*pw(div(2, 17*pi), 1, 2, True)+F(2, 5) < F(a, 100) < pw(3, j, 8))
        check(u+F(3, 5) < F(b, 100) < pw(F(47, 8), j, 12))
    check(F(3057, 100) < pw(5, 17, 8) and pw(5, 17, 8, True) < F(3058, 100))
    check(3*pw(2, 13, 4, True)+F(6, 5) < F(2975, 100))
    check(F(100527, 100000)**64 < c*(l*F(1, 2))**64)
    check(F(3, 5*2**33) < F(1, 2) and F(1006, 1000)**65 < 2)
    check(49**2 < 5**5 and 8 > 3*F(4, 5))
    check(3*pw(div(1, 10*pi), 1, 2, True)+F(2, 160) < F(548, 1000))
    check(F(1, 2)+pw(div(1, 10*pi), 1, 2, True)+F(3, 160) < F(698, 1000))
    for t, j, lo, hi in ((C, 16, 9620, 9621), (C, 32, 10035, 10036),
                          (c, 16, 9371, 9372), (c, 32, 9820, 9821), (c, 64, 10052, 10060)):
        w = (L if t == C else l)*F(1, 2)
        check(F(lo, 10000)**j < t*w**j < F(hi, 10000)**j)
    for full, rows in (
        (True, ((5, 7, 2, 734, 519), (9, 15, 2, 612, 502), (17, 31, 4, 618, 501))),
        (False, ((5, 7, 2, 521, 370), (9, 15, 2, 309, 267), (17, 23, 4, 256, 194),
                 (25, 31, 4, 172, 160), (33, 63, 5, 173, 139), (65, 65, 6, 696, 99)))):
        for a, b, m, lower, upper in rows:
            check(2**m <= a)
            theta = (pw(F(12 if full else 11, 16), 1, 4) if m == 2
                     else pw(C if full else c, 1, 2**m)*(L if full else l)*F(1, 2))
            base = 1 if full else pw(F(11, 12), b, 2) if a < 65 else 0
            x = (base + theta**b)*F(1, 2)
            y = (F(1, 2)+F(3, 5*2**a) if full else
                 2*pw(div(1, 2*a*pi), 1, 2, True)+F(2, 5*2**a))
            check(0 < x < 1 and x**(a+2) > F(lower, 1000)**a and
                  F(lower, 1000) > F(upper, 1000) > y)
    print('PASS shift, bathtub, Fourier, cycle, tree weights and all four regimes')


def adjacency(n, edges):
    a = [set() for i in range(n)]
    for i, j in edges:
        check(i != j and j not in a[i])
        a[i].add(j)
        a[j].add(i)
    return tuple(tuple(sorted(row)) for row in a)


def erase(a, v):
    return tuple(tuple(j-int(j > v) for j in row if j != v)
                 for i, row in enumerate(a) if i != v)


def characteristic(a):
    # Newton traces, leading coefficient first
    n = len(a)
    M = [[int(i == j) for j in range(n)] for i in range(n)]
    p, traces = [1], []
    for k in range(1, n+1):
        M = [[sum(col[j] for j in row) for row in a] for col in M]
        traces.append(sum(M[i][i] for i in range(n)))
        t = -sum(c*w for c, w in zip(p, reversed(traces)))
        check(t % k == 0)
        p.append(t//k)
    return tuple(p)


def primitive(p):
    while p and not p[0]:
        p.pop(0)
    if not p:
        return ()
    g = gcd(*p)
    return tuple(t//g for t in p)


def remainder(p, q):
    b = abs(q[0])
    while len(p) >= len(q):
        c = p[0] if q[0] > 0 else -p[0]
        p = primitive([b*t-(c*q[i] if i < len(q) else 0) for i, t in enumerate(p)])
    return tuple(-t for t in p)


def nonroot(p, x):
    v = p[0]
    for j in range(1, len(p)):
        v = v*x + (p[j] << (84*j))
    return v != 0


def signs(chain, x):
    s, count = 0, 0
    for p in chain:
        v = p[0]
        for j in range(1, len(p)):
            v = v*x + (p[j] << (84*j))
        if v:
            h = 1 if v > 0 else -1
            count += int(s*h < 0)
            s = h
    return count


@lru_cache(maxsize=1024)
def roots(p):
    while p[-1] == 0:
        p = p[:-1]
    if len(p) == 1:
        return ()
    if p[0] < 0:
        p = tuple(-x for x in p)
    if len(p) == 2:
        if p[1]*p[0] >= 0:
            return ()
        return ((-p[1]*S//p[0], ceil(-p[1]*S, p[0])),)
    chain = [p, primitive([x*(len(p)-1-j) for j, x in enumerate(p[:-1])])]
    while True:
        t = remainder(chain[-2], chain[-1])
        if not t:
            break
        chain.append(t)
    rr = list(roots(chain[-1]))
    end = S*(1+max(abs(x) for x in p))
    stack = [(0, end, signs(chain, 0), signs(chain, end))]
    while stack:
        l, h, a, b = stack.pop()
        if a == b:
            continue
        check(a > b)
        if h-l <= 16:
            check(a == b+1 and l > 0)
            rr.append((l, h))
        else:
            m = (l+h)//2
            c = signs(chain, m)
            if len(chain[-1]) > 1 and not nonroot(chain[-1], m):
                m += 1
                check(nonroot(chain[-1], m))
                c = signs(chain, m)
            stack.extend(((l, m, a, c), (m, h, c, b)))
    return tuple(sorted(rr, reverse=True))


def reflect(p):
    return tuple((-x if i % 2 else x) for i, x in enumerate(p))


def spectrum(a):
    p = characteristic(a)
    r, t = roots(p), roots(reflect(p))
    check(len(r)+len(t) == max(j for j, x in enumerate(p) if x))
    return r, t


def energy(r, j, den=1, hi=False):
    return sum(power(pair[hi], j, den, hi) for pair in r)


def path(n):
    return adjacency(n, [(j, j+1) for j in range(n-1)])


def cycle(n, branches=()):
    edges = [(i, (i+1) % n) for i in range(n)]
    size = n
    for i, length in branches:
        for j in range(length):
            edges.append((i, size))
            i = size
            size += 1
    return adjacency(size, edges)


def rooted(a):
    # A branch is an unordered tuple of its child branches
    edges = [(i, (i+1) % len(a)) for i in range(len(a))]
    def attach(i, branches):
        for w in branches:
            j = len(edges)
            edges.append((i, j))
            attach(j, w)
    for i, t in enumerate(a):
        attach(i, t)
    return adjacency(len(edges), edges)


def all_odd(n):
    def tuples(k, rest):
        if k == 1:
            for t in trees[rest]:
                yield (t,)
        else:
            for m in range(1, rest-k+2):
                for tail in tuples(k-1, rest-m):
                    for t in trees[m]:
                        yield (t,)+tail
    trees = {1: [()]}
    for j in range(2, n-1):
        trees[j] = sorted({tuple(sorted(x)) for k in range(1, j) for x in tuples(k, j-1)})
    for k in range(3, n+1, 2):
        for a in tuples(k, n):
            if a == min(t[i:]+t[:i] for t in (a, a[::-1]) for i in range(k)):
                yield rooted(a)


def walk(a, v, k):
    r = [int(i == v) for i in range(len(a))]
    for j in range(k):
        r = [sum(r[i] for i in row) for row in a]
    return r[v]


def trace(a, k):
    return sum(walk(a, v, k) for v in range(len(a)))


def telescope():
    a = cycle(3, [(i, 5) for i in range(3)])
    b = erase(a, 0)
    d, c = len(a[0]), walk(a, 0, 4)-len(a[0])**2
    r, t = spectrum(a), spectrum(b)
    for m, k in ((2, 5), (2, 7), (3, 9), (3, 15), (4, 17), (4, 31)):
        left = F(sum(energy(x, k)-energy(y, k, 1, True) for x, y in zip(r, t)), S)
        right = (pw(d+F(c, d), k, 2, True)-pw(F(c, d), k, 2)+pw(c, k, 4, True)
                 +pw(walk(a, 0, 2**m), k, 2**m, True))
        check(left > right)
    for arms, w, L in ((1, F(223606, 10**6), F(2058171, 10**6)),
                       (2, F(2594, 10000), F(20935, 10000))):
        edges = [(i, i+1) for i in range(64)]+[(32, 65)]
        if arms == 2:
            edges.append((65, 66))
        a = adjacency(65+arms, edges)
        for k in (2, 4, 8, 16, 32, 64):
            check(walk(a, 32, k) > w*L**k)
    for n in range(3, 18):
        a = path(n)
        M = [[int(i == j) for j in range(n)] for i in range(n)]
        for k in range(1, 18):
            M = [[sum(col[j] for j in row) for row in a] for col in M]
            for i in range(1, n):
                for j in range(1, n-i):
                    check(M[i][j] >= M[i-1][j-1])
            if not k % 2:
                check(min(M[i][i] for i in range(1, n-1)) > M[0][0])
    print('PASS telescoping, finite tree walks through 64 and path recurrence')


def adversarial():
    cases = [adjacency(4, combinations(range(4), 2)),
             adjacency(5, [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]),
             cycle(3, [(i, 5) for i in range(3)]), cycle(11, [(0, 4)])]
    cases += [a for n in range(3, 10) for a in all_odd(n)]
    count = 0
    for a in cases:
        r = spectrum(a)
        walks = {k: trace(a, k) for k in (3, 5)}
        for v, row in enumerate(a):
            b = spectrum(erase(a, v))
            d = len(row)
            c = sum(len(set(row).intersection(t))**2 for i, t in enumerate(a) if i != v)
            for x, y in zip(r, b):
                check(len(y) <= len(x) <= len(y)+1)
                for i, t in enumerate(y):
                    check(x[i][1] >= t[0])
                    if i+1 < len(x):
                        check(t[1] >= x[i+1][0])
            def jump(k, den=1, sign=0, hi=False):
                return energy(r[sign], k, den, hi)-energy(b[sign], k, den, not hi)
            for k, expected in ((2, 2*d), (4, 2*d*d+4*c)):
                lo = jump(k)+jump(k, sign=1)
                hi = jump(k, hi=True)+jump(k, sign=1, hi=True)
                check(lo <= expected*S <= hi and hi-lo < 1 << 28)
            for k in (1, 3, 5):
                difference = 0 if k == 1 else walks[k]-trace(erase(a, v), k)
                lo = jump(k)-jump(k, sign=1, hi=True)
                hi = jump(k, hi=True)-jump(k, sign=1)
                check(lo <= difference*S <= hi and difference >= 0)
                if k > 1:
                    check(jump(k) > power(d*S, k, 2, True))
                    check(jump(2*k+1, 2) > power(jump(k, hi=True), 2*k+1, 2*k, True))
            if max(map(len, a)) <= 4:
                check(4*(jump(3)+jump(3, sign=1)) > S*(16*d+d*d+2*c-16))
            count += 1
    # The downward version of the lift fails at C5.
    r = roots(characteristic(cycle(5)))
    t = roots(characteristic(path(4)))
    check((energy(r, 2, 1, True)-energy(t, 2))**3 <
          S*(energy(r, 3)-energy(t, 3, 1, True))**2)
    print('PASS', count, 'vertex deletions, both signs and downward lift counterexample')


def jump_table():
    paw = cycle(3, [(0, 1)])
    bow = adjacency(5, [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)])
    for a, v, floor, d3, d5 in (
        (cycle(3), 0, None, 6, 30), (cycle(5), 0, 1763, 0, 10),
        (paw, 0, 3806, 6, 40), (paw, 3, 806, 0, 10),
        (bow, 0, 5561, 12, 100), (adjacency(4, combinations(range(4), 2)), 0, None, 18, 210),
        (cycle(5, [(0, 4)]), 0, 2806, 0, 10), (cycle(11, [(0, 4)]), 0, 3034, 0, 0)):
        b = erase(a, v)
        check(trace(a, 3)-trace(b, 3) == d3 and trace(a, 5)-trace(b, 5) == d5)
        r, t = spectrum(a)[0], spectrum(b)[0]
        if floor is not None:
            check(1000*(energy(r, 2)-energy(t, 2, 1, True)) > S*floor)
            check(1000*(energy(r, 2, 1, True)-energy(t, 2)) < S*(floor+1))
        else:
            check(all(len(x) == 1 for x in (r, t)) and len(a) in (3, 4))
            check(len(a[0])**2-len(b[0])**2 == 2*len(a)-3)


def labeled():
    exponents = (60, 65, 70, 80, 90, 98, 120, 150, 160, 200, 240)
    total = 0
    for n, expected in enumerate((1, 1, 4, 38, 728, 26704), 1):
        possible = list(combinations(range(n), 2))
        ref = characteristic(path(n))
        upper = [energy(roots(ref), j, 20, True) for j in exponents]
        checked = set()
        count = 0
        for mask in range(1 << len(possible)):
            if mask.bit_count() < n-1:
                continue
            rows = [[] for _ in range(n)]
            for k, (i, j) in enumerate(possible):
                if mask & (1 << k):
                    rows[i].append(j)
                    rows[j].append(i)
            component = {0}
            stack = [0]
            while stack:
                for v in rows[stack.pop()]:
                    if v not in component:
                        component.add(v)
                        stack.append(v)
            if len(component) != n:
                continue
            count += 1
            if mask.bit_count() == n-1 and max(map(len, rows)) <= 2:
                continue
            # Packed Newton traces with at most six lanes of four bytes each.
            shifts = range(0, 32*n, 32)
            A = [1 << x for x in shifts]
            pol, traces = [1], []
            for k in range(1, n+1):
                A = [sum(A[i] for i in row) for row in rows]
                traces.append(sum((v >> j) & ((1 << 32)-1) for v, j in zip(A, shifts)))
                num = -sum(c*w for c, w in zip(pol, reversed(traces)))
                check(num % k == 0)
                pol.append(num//k)
            key = tuple(pol)
            if key not in checked:
                check(all(energy(roots(key), j, 20) > y for j, y in zip(exponents, upper)))
                checked.add(key)
        check(count == expected)
        total += count
    print('PASS', total, 'connected labeled graphs through order 6 at 11 exponents')


@lru_cache(maxsize=256)
def two_cosine(t):
    # t is a rational multiple of pi in the first quadrant.
    check(0 < 2*t < 1)
    lo = F(3141592653589793, 10**15)
    hi = lo + F(1, 10**15)
    return fixed(2*cosine(t*hi, 14)), fixed(2*cosine(t*lo, 15), True)


def families():
    low = F(3141592653589793, 10**15)
    check(low < 16*arc(F(1, 5), 14)-4*arc(F(1, 239), 5))
    check(low+F(1, 10**15) > 16*arc(F(1, 5), 15)-4*arc(F(1, 239), 4))
    data = []
    for n in (3, 5, 7, 9, 15, 31, 61, 101):
        r = [(2*S, 2*S)]+2*[two_cosine(F(2*j, n)) for j in range(1, (n-1)//4+1)]
        data.append((n, r))
    graphs = [cycle(k, [(0, j)]) for k in (3, 5, 7, 9, 15) for j in (1, 3, 10, 20)]
    graphs.extend(cycle(3, [(i, j) for i in range(3)]) for j in (1, 2, 5, 10))
    for k in (2, 3):
        subsets = list(map(set, combinations(range(2*k+1), k)))
        graphs.append(adjacency(len(subsets), [(i, j) for i, j in combinations(range(len(subsets)), 2)
                                               if subsets[i].isdisjoint(subsets[j])]))
    data.extend((len(a), roots(characteristic(a))) for a in graphs)
    check(len(data) == 34)
    for n, r in data:
        ref = [two_cosine(F(j, n+1)) for j in range(1, n//2+1)]
        for p in (31, 35, 45, 49, 60, 80, 100, 160, 320):
            check(energy(r, p, 10) > energy(ref, p, 10, True))
    print('PASS 34 further examples through order 101 at 9 exponents')


def fork(leaves):
    return rooted(((((),)*leaves,), (), (), (), ()))


def candidates(n):
    return {3: [cycle(3)], 4: [cycle(3, [(0, 1)])], 5: [cycle(5)],
            6: [cycle(5, [(0, 1)])], 7: [cycle(5, [(0, 2)]), cycle(7)],
            8: [fork(2), cycle(5, [(0, 3)])],
            9: [fork(3), rooted(((((), ((),)),), (), (), (), ())), cycle(5, [(0, 4)]), cycle(9)]}[n]


@lru_cache(maxsize=16384)
def jet(r, j, den):
    lo = hi = dl = dh = 0
    for v, w in r:
        a, b = power(v, j, den), power(w, j, den, True)
        c, d = logarithm(v)[0], logarithm(w)[1]
        lo += a
        hi += b
        dl += min(a*c, b*c)//S
        dh += ceil(max(a*d, b*d), S)
    return lo, hi, dl, dh


def wins(x, y, a, b, m):
    # Convexity, upper secant for x and lower midpoint tangent for y.
    v, w = jet(x, a, m), jet(x, b, m)
    u = jet(y, a+b, 2*m)
    return ((u[0]-v[1])*2*m > (b-a)*u[3] and
            (u[0]-w[1])*2*m > (a-b)*u[2])


def compare(x, y, crossings=False):
    found = []
    m = 1 << 14
    stack = [(2*m, 3*m)]
    while stack:
        a, b = stack.pop()
        if wins(x, y, a, b, m):
            continue
        if crossings and wins(y, x, a, b, m):
            continue
        if b-a > 1:
            j = (a+b)//2
            stack.extend(((a, j), (j, b)))
            continue
        check(crossings and jet(x, a, m)[1] < jet(y, a, m)[0] and
              jet(x, b, m)[0] > jet(y, b, m)[1] and
              jet(x, a, m)[2] > jet(y, b, m)[3], 'unresolved', a, b, x, y)
        found.append(a)
    if crossings:
        check(len(found) == 1)
        return found[0]


def beat_others(rows, other):
    stack = [(0, 1, 1)]
    while stack:
        a, b, m = stack.pop()
        if any(wins(x, other, 2*m+a, 2*m+b, m) for x in rows):
            continue
        check(m < 4096, 'unresolved rival', other)
        stack.extend(((2*a, a+b, 2*m), (a+b, 2*b, 2*m)))


def polynomial_error():
    # Bound x|x| by a cubic plus a uniform error on the unit interval.
    # Check Bernstein coefficients of both signs after subdivision.
    for j in range(128):
        v = j
        f = lambda i: 10000*i*i*128-3094*i*128**2-7182*i**3
        df = lambda i: 20000*i*128-3094*128**2-21546*i*i
        check(max(abs(x) for x in (3*f(v), 3*f(v)+df(v),
                  3*f(v+1)-df(v+1), 3*f(v+1))) < 840*128**3, 'cubic')


def dense(n, reference):
    if n == 3:
        return
    for m in (n+1, n+2):
        rank = n-ceil(n*n, 2*m+n)-1 if m == n+1 else n-2
        start = F(4*n+10, n)
        k = 1+F(14*n, 1000)
        end = max(start, div(m, k))
        # Bound the two summands on each rectangle separately.
        # The second term is bounded at the right x endpoint.
        stack = [(0, 1, 1, start, end)]
        while stack:
            a, b, g, x, y = stack.pop()
            p, q = 2*g+a, 2*g+b
            t = max(F(0), div(m-k*y, rank))
            low = power(fixed(x), p, 2*g)+rank*power(fixed(t), (p if t >= 1 else q), 2*g)
            if low > min(max(jet(r, p, g)[1], jet(r, q, g)[1]) for r in reference):
                continue
            check(g <= 4096, 'dense', n, a, b, g, x, y)
            if (y-x)*g > 6:
                z = (x+y)*F(1, 2)
                stack.extend(((a, b, g, x, z), (a, b, g, z, y)))
            else:
                stack.extend(((a*2, a+b, 2*g, x, y), (a+b, b*2, 2*g, x, y)))


def census():
    polynomial_error()
    for n in range(3, 10):
        polynomials = [characteristic(a) for a in candidates(n)]
        rows = [roots(p) for p in polynomials]
        count, hit = 0, []
        for graph in all_odd(n):
            count += 1
            p = characteristic(graph)
            if p in polynomials:
                hit.append(p)
            else:
                beat_others(rows, roots(p))
        check(sorted(hit) == sorted(polynomials), 'missing candidate', n)
        dense(n, rows)
        changes = [compare(x, y, True) for x, y in zip(rows, rows[1:])]
        check(all(y > x+1 for x, y in zip(changes, changes[1:])))
        path_roots = roots(characteristic(path(n)))
        for row in rows:
            compare(path_roots, row)
        minima = []
        for p in (4, 5, 6):
            l = min(energy(row, p, 2) for row in rows)-energy(path_roots, p, 2, True)
            h = min(energy(row, p, 2, True) for row in rows)-energy(path_roots, p, 2)
            check(10**6*l//S == 10**6*h//S or (n == 3 and p == 4))
            if n == 3 and p == 4:
                check(l <= 2*S <= h and polynomials == [(1, 0, -3, -2)])
            minima.append(10**6*l//S if n != 3 or p != 4 else 2000000)
        print('PASS n', n, 'odd unicyclic', count, 'switch cells', changes, 'gap floors', minima)


if __name__ == '__main__':
    log_jumps()
    path_cost()
    lead_constants()
    telescope()
    adversarial()
    jump_table()
    labeled()
    families()
    census()
