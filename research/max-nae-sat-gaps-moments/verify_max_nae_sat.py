"""Exact certificates accompanying PROOF.md. Python standard library only."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, isqrt


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def reciprocal(x):
    return Q(1, x)


def pi_bounds():
    def atan(n, m):
        return sum(Q((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(m))

    lo = 16 * atan(5, 16) - 4 * atan(239, 15)
    hi = 16 * atan(5, 15) - 4 * atan(239, 16)
    check(
        Q(3141592653589793, 10**15) < lo < hi < Q(3141592653589794, 10**15),
        "Machin bounds",
    )
    return lo, hi


PI_LO, PI_HI = pi_bounds()


def root_lo(x):
    s = 10**13
    n = isqrt(x.numerator * s * s // x.denominator)
    check(n * n <= x * s * s < (n + 1) ** 2, "root")
    return Q(n, s)


def root_hi(x):
    return root_lo(x) + Q(1, 10**13)


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def ev(p, x):
    v = 0
    for a in reversed(p):
        v = x * v + a
    return v


def add(p, q, scale=1):
    out = list(p) + [0] * max(0, len(q) - len(p))
    for j, b in enumerate(q):
        out[j] += scale * b
    return out


def exponential(h, n, integrated=False):
    return [
        (-h) ** i * Q(1, factorial(i) * (2 * i + 1 if integrated else 1))
        for i in range(n + 1)
    ]


def gap(k, a, end, bound, label):
    r = 1 - Q(4, k)
    c = Q(3, 4) if k == 6 else Q(1, 2)
    b = 1 if k == 6 else (1 + r) * Q(1, 2)
    check(r == Q(k - 4, k) and (k != 6 or r == Q(1, 3)), "correlations")
    poly = [Q(comb(k, 2 * j), 2 ** (k - 1)) for j in range(k // 2 + 1)]
    check(all(t > 0 for t in poly), "convex failure")
    deriv = [i * poly[i] for i in range(1, len(poly))]
    D = ev(deriv, a * a)
    w = c * reciprocal(c + D)
    check(0 < w < 1 and c * (1 - w) == D * w, "dual weights")
    m = ev(poly, a * a) - D * a * a
    h = Q(k - 4, 8)
    upper = [v * root_hi(4 * h * reciprocal(PI_LO)) for v in exponential(h, 10, True)]
    check(
        0 < end and 0 < h * end**2 <= 2 and end * ev(upper, end**2) < a < 1,
        "integration interval",
    )
    square = [0] + mul(upper, upper)
    power = [1]
    correction = [poly[0] - m]
    for j, coeff in enumerate(poly[1:], 1):
        power = mul(power, square)
        correction = add(correction, power, coeff - (D if j == 1 else 0))
    dens = exponential(Q(1, 2), 9)
    check(end**2 < 2, "density positivity")
    integrand = mul(dens, correction)
    area = sum(
        v * end ** (2 * i + 1) * Q(1, 2 * i + 1) for i, v in enumerate(integrand)
    )
    check(area > 0, "positive correction")
    low = m + root_lo(2 * reciprocal(PI_HI)) * area
    comp = b * (1 - w) + w
    sound = c * (1 - w) + w * (1 - low)
    check(0 < sound < bound * comp and 0 < comp <= 1, label)
    check((4 + bound * Q(2, 3)) ** 2 < 21, "comparison with BHPZ")
    print(label, "strict upper bound", bound)


def gaps():
    gap(6, Q(58, 100), Q(114, 100), Q(87177, 100000), "NAE 3,6")
    gap(14, Q(849, 1000), Q(908, 1000), Q(83929, 100000), "NAE 2,14")


def moments():
    # Coefficients in t=p-4, twice differentiating the heat functional.
    p, pm2, pm3 = [4, 1], [2, 1], [1, 1]
    core = add(mul(pm3, pm3), mul(pm2, pm3), Q(-3, 2))
    check(core == [-x * Q(1, 2) for x in mul(p, pm3)], "nine times core")
    a = Q(3, 4)
    eps = Q(1, 2**256)
    margin = (
        128 * Q(1, 9)
        - Q(4, 3) * reciprocal(a)
        - 1
        - ((1 + a * Q(1, 2)) * reciprocal(a)) ** 2
    )
    check(margin > 8, "endpoint curvature")
    check(2 * Q(1, 3) * 8 * (a * Q(1, 2)) ** 4 > Q(1, 10), "normalized margin")
    check(PI_HI < Q(9, 2) and PI_LO > 2, "density bounds")
    check(0 < 1 - eps**32 < 1 and 6 * 4 * 12 * eps**8 < Q(1, 10), "interior transfer")
    print("odd nondecreasing witness at 1 - 2^(-8192) certified")


S = 8192


def table():
    # Build upper endpoints of normalized arcsine by inverting sine.
    p = PI_LO * Q(1, 2 * S)
    a = [0]
    check(5215 * PI_HI < 2 * S, "arcsine slope")
    for j in range(1, S + 1):
        x = j * p
        y = x * ev([Q((-1) ** i, factorial(2 * i + 1)) for i in range(8)], x * x)
        t = (j - 1) * PI_HI * Q(1, 2 * S)
        upper = t * ev([Q((-1) ** i, factorial(2 * i + 1)) for i in range(9)], t * t)
        check(upper * S < len(a), "arcsine lower endpoint")
        while len(a) * y.denominator <= y.numerator * S:
            a.append(j)
    check(len(a) == S, "arcsine table")
    a.append(S)
    return a + [1 - j for j in reversed(a[1:])]


A = table()


def alo(x):
    return -A[-x]


def ahi(x):
    return A[x]


def prodlo(a, b, c, d):
    return min(a * c, a * d, b * c, b * d) // S


def prodhi(a, b, c, d):
    return -prodlo(-b, -a, c, d)


def normhi(x, d):
    if d <= 0:
        return S
    return min(S, -((-x * S) // d))


def condition(v, i, j, k):
    # Partial jk given i
    a, b = v[i, j]
    c, d = v[i, k]
    e, f = v[j, k]
    numlo = e - prodhi(a, b, c, d)
    numhi = f - prodlo(a, b, c, d)
    mn = isqrt((S * S - max(a * a, b * b)) * (S * S - max(c * c, d * d))) // S
    mx = isqrt((S * S - max(0, a, -b) ** 2) * (S * S - max(0, c, -d) ** 2)) // S + 1
    lo = -normhi(-numlo, mn) if numlo < 0 else numlo * S // mx
    hi = normhi(numhi, mn) if numhi > 0 else -((-numhi * S) // mx)
    return lo, hi


# Interpolate correlations incident to each pivot, keeping the best bound.
def quad(v, idx, part):
    best = S
    i, j, k, l = idx
    for a, b, c, d in ((i, j, k, l), (j, i, k, l), (k, i, j, l), (l, i, j, k)):
        best = min(
            best,
            S + ahi(v[a, b][1]) - alo(v[c, d][0]),
            S + ahi(v[c, d][1]) - alo(v[a, b][0]),
        )
        total = 0
        for u, x, y in ((b, c, d), (c, b, d), (d, b, c)):
            if (u, a, x) not in part or (u, a, y) not in part or (u, x, y) not in part:
                for m, n in combinations((a, x, y), 2):
                    part[u, m, n] = part[u, n, m] = condition(v, u, m, n)
            L, H = part[u, x, y]
            e, f = part[u, a, x]
            g, h = part[u, a, y]
            lo = L - max(0, prodhi(e, f, g, h))
            hi = H - min(0, prodlo(e, f, g, h))
            mn = isqrt((S * S - max(e * e, f * f)) * (S * S - max(g * g, h * h))) // S
            lo = -normhi(-lo, mn) if lo < 0 else lo
            hi = normhi(hi, mn) if hi > 0 else hi
            s, t = v[a, u]
            total += prodhi(alo(s), ahi(t), alo(lo), ahi(hi))
        best = min(best, total)
    return best


def five():
    n = 5
    stack = [([0] * 7, [S] * 7)]
    count = 0
    limit = 13695 * 16 * S // 100000
    pair = list(combinations(range(n), 2))
    quads = list(combinations(range(n), 4))
    cuts = [{i} for i in range(n)] + [{0, 1}, {2, 3}][: n - 3]
    E = [tuple(m for m, X in enumerate(cuts) if (i in X) != (j in X)) for i, j in pair]
    order = [(0, 1), (2, 3), (0, 2)]
    contrasts = [
        [
            (
                tuple(i for i, e in enumerate(E) if a in e and b not in e),
                tuple(i for i, e in enumerate(E) if b in e and a not in e),
            )
            for b in range(5)
            if b != a
        ]
        for a in range(7)
    ]
    while stack:
        l, h = stack.pop()
        count += 1
        target = S
        for _ in range(2):
            for i, j in order:
                l[j] = max(l[i], l[j])
            for i, j in reversed(order):
                h[i] = min(h[i], h[j])
            sl, sh = sum(l), sum(h)
            if sl > target or sh < target:
                break
            for i in range(len(h)):
                l[i], h[i] = (
                    max(l[i], target - sh + h[i]),
                    min(h[i], target - sl + l[i]),
                )
        if sl > target or sh < target or any(x > y for x, y in zip(l, h)):
            continue
        sl, sh = sum(l), sum(h)
        v = {}
        L = 0
        loss = []
        for (i, j), e in zip(pair, E):
            x = sum(l[m] for m in e)
            y = sum(h[m] for m in e)
            a = S - 2 * min(y, x + target - sl)
            b = S - 2 * max(x, y + target - sh)
            a, b = a * 704 // 1000, -((-b * 704) // 1000)
            v[i, j] = v[j, i] = (a, b)
            L += ahi(b)
            loss.append((i, j, a, b))

        # Subtract a common linear term before bounding the arcsines.
        z = 5215
        L = min(
            L,
            sum(max(0, ahi(b) - (z * b) // S) + 1 for i, j, a, b in loss)
            + (704 * z * (2 * S - 4 * sum(l[5:]))) // (S * 1000),
        )
        need = limit - S - L
        if need >= S * len(quads):
            continue
        part = {}
        F = 0
        for q in quads:
            F += quad(v, q, part)
        if F <= need:
            continue
        # Derivative tests only remove boxes or faces without a global maximum.
        LL = []
        HH = []
        for i, j in pair:
            rem = [a for a in range(5) if a != i and a != j]
            a, b = v[i, j]
            minw = S
            maxw = S
            cond = {(u, v1): part[i, u, v1] for u, v1 in combinations([j] + rem, 2)}
            for x, y in combinations(rem, 2):
                c, d1 = condition(cond, j, x, y)
                minw += alo(c)
                maxw += ahi(d1)
            LL.append(max(0, minw) * S // (isqrt(S * S - max(0, a, -b) ** 2) + 1))
            HH.append(maxw * S // isqrt(S * S - max(a * a, b * b)) + 1)
        done = False
        for a in (5, 6, 0, 1, 2, 3, 4):
            if h[a] and any(
                sum(LL[i] for i in I) > sum(HH[i] for i in J) for I, J in contrasts[a]
            ):
                if l[a]:
                    done = True
                    break
                h[a] = 0
        if done:
            continue
        if sum(h) < S:
            continue
        m = max(range(len(h)), key=lambda i: h[i] - l[i])
        check(h[m] - l[m] > 1, "unresolved box")
        mid = (h[m] + l[m]) // 2
        g = h.copy()
        g[m] = mid
        u = l.copy()
        u[m] = mid
        stack.extend([(l, g), (u, h)])
    print("NAE 5 certified at 86305/100000, boxes", count)


def three():
    r = Q(704, 3000)
    low = r + r**3 * Q(1, 6) + r**5 * Q(3, 40)
    check(Q(3, 4) * (1 + 2 * low * reciprocal(PI_HI)) > Q(86305, 100000), "triple")
    check(2 * 704**2 < 1000**2, "Lipschitz")
    print("NAE 3 certified at 86305/100000")


# Deletion bound for unrestricted instances
GRID = 4096
UNIT = 10**10
RATIO = 7741


def gauss():
    # Bound H(j over GRID) at all grid points. Use Taylor through degree 96
    # for the exponential, with terms kept between scaled integers.
    W = 10**36
    a = root_lo(2 * reciprocal(PI_HI))
    b = root_hi(2 * reciprocal(PI_LO))
    L = [0]
    U = [0]
    for j in range(1, 6 * GRID + 1):
        x = j * j
        lo = hi = sl = sh = W
        for i in range(1, 97):
            den = 2 * GRID * GRID * i
            lo, hi = lo * x // den, -((-hi * x) // den)
            d = 2 * i + 1
            if i % 2:
                sl += (-hi) // d
                sh -= lo // d
            else:
                sh -= (-hi) // d
                if i < 96:
                    sl += lo // d
        L.append(sl * j * a.numerator * UNIT // (GRID * W * a.denominator))
        U.append(
            min(UNIT, -((-sh * j * b.numerator * UNIT) // (GRID * W * b.denominator)))
        )
    check(0 <= L[-1] <= UNIT and all(x <= y <= UNIT for x, y in zip(L, U)), "CDF range")
    return L, U


def general():
    # Pair ratio
    for i in range(-S, S):
        check(S * 10000 + 6724 * alo(i) >= (S + i + 1) * RATIO, "pair")
    L, U = gauss()
    # Assign bin masses by a lower CDF. This moves absolute normals to the right.
    step = 4
    mass = [L[i] - L[i - step] for i in range(step, 6 * GRID + 1, step)]
    check(min(mass) >= 0, "half normal masses")
    saved = {}

    def eq(k, p):
        if (k, p) in saved:
            return saved[k, p]
        # p in units GRID
        den = (100 * UNIT) ** k
        ans = (UNIT - L[-1]) * ((91 * UNIT) ** k + (9 * UNIT) ** k)
        if p:
            b = GRID - 4 * p
            for j, m in enumerate(mass, 1):
                y = isqrt((j * step) ** 2 * b // (4 * p)) + 1
                u = U[y] if y < len(U) else UNIT
                ans += m * ((50 * UNIT + 41 * u) ** k + (50 * UNIT - 41 * u) ** k)
        else:
            ans = UNIT * ((91 * UNIT) ** k + (9 * UNIT) ** k)
        saved[k, p] = -((-ans) // den)
        return saved[k, p]

    def upper(k, fail):
        if eq(k, 0) <= fail:
            return -1
        a, b = 0, GRID // 4
        check(eq(k, b) <= fail, "threshold")
        while b - a > 1:
            m = (a + b) // 2
            if eq(k, m) <= fail:
                b = m
            else:
                a = m
        return b

    def triple(r, t):
        # t upper bound on sum, r upper bound on each, both in units S
        if t < -3 * S:
            return -4 * S
        t = min(t, 3 * r)
        return max(
            i * ahi(r) + (3 - i) * ahi(-((i * r - t) // (3 - i)))
            for i in range(3)
            if t - i * r >= -(3 - i) * S
        )

    def cover(k, a, b):
        # SDP value in [a,b] in units S
        fail = UNIT * (10000 * S - RATIO * b) // (10000 * S)
        caps = []
        for i in reversed(range(4, k + 1)):
            p = upper(i, fail)
            if p < 0:
                return True
            caps.append(p)
            fail = fail * 100 // 91
        tmax = caps[-1] if caps else 0
        for t in range(tmax + 1):
            # t is a lower endpoint on the least remaining singleton mass
            value = a - 2 * sum(min(x, t + 1) for x in caps)
            T = triple(S - 8 * t, 3 * S - 4 * value)
            if UNIT * (10000 * S + 6724 * T) > 40000 * S * fail:
                return False
        return True

    check(GRID * 2 == S, "grid conversion")
    for k in range(3, 16):
        stack = [(0, S)]
        count = 0
        while stack:
            a, b = stack.pop()
            count += 1
            if cover(k, a, b):
                continue
            check(b - a > 1, "unresolved SDP interval")
            m = (a + b) // 2
            stack.extend([(a, m), (m, b)])
        print("arity", k, "boxes", count, flush=True)
    check(Q(91, 100) ** 16 + Q(9, 100) ** 16 < 1 - Q(RATIO, 10000), "cap")
    print("general ideal bound", Q(RATIO, 10000), "equicorrelation checks", len(saved))


def precision():
    delta = Q(1, 10**9)
    check(
        Q(86305, 100000) - 10 * (Q(1, 10**6) + delta) - delta > Q(86303, 100000),
        "near satisfiability allowance",
    )
    check(Q(7741, 10000) - 4 * delta > Q(774, 1000), "rounding allowance")


if __name__ == "__main__":
    gaps()
    moments()
    three()
    precision()
    general()
    five()
