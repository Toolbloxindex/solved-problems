"""Reproduce the rational Max-Bisection certificate. See MAX_BISECTION_RESULTS.md."""

import resource

resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, factorial

checks = 0


def require(test, detail):
    global checks
    checks += 1
    if not test:
        raise ArithmeticError(detail)


def up(n, d):
    return -(-n // d)


def root_up(n):
    return isqrt(n - 1) + 1 if n else 0


def atan_bounds(d):
    t = sum((Q((-1) ** k, (2 * k + 1) * d ** (2 * k + 1)) for k in range(40)), Q(0))
    return t, t + Q(1, 81 * d**81)


a5, b5 = atan_bounds(5)
a239, b239 = atan_bounds(239)
PI0, PI1 = 16 * a5 - 4 * b239, 16 * b5 - 4 * a239
J = 10**44
K = isqrt(int(2 * J * J / PI1))
require(K * K * PI1 <= 2 * J * J <= (K + 1) ** 2 * PI0, "normalization")

# Fixed point scales for domain coordinates and for rounded Hermite coefficients.
S = 10**6 * 2**30
Z = 10**12
C = S * 798 // 1000
A = S * 8781005 // 10**7
TARGET = Q(8781, 10000)
CAP = 94 * S // 100
N = 340
require(CAP**N * 10**9 < S**N, "series length")
require(Q(A, S) == Q(8781005, 10**7) and Q(C, S) == Q(399, 500), "parameters")
require(Q(2, 1) / PI0 < Q(637, 1000) and Q(C, S) ** 2 * PI0 >= 2, "density factors")
require(2**65 * J < factorial(65), "normal remainder")
require(Q(1, 2) + Q(1, 6) + 2 + Q(1, 24) > Q(100, 37), "exponential bound")
X = tuple(k * S // 1000 for k in (-1000, 316, 550, 600, 650, 750, 1000))
B = tuple(k * S // 100000 for k in (0, 0, 1940, 3300, 4731, 7640, 15160))
for i in range(len(X) - 1):
    require(0 <= B[i] <= B[i + 1], "boost")
    require((B[i + 1] - B[i]) * X[i] >= (X[i + 1] - X[i]) * B[i], "relative boost")
    require(B[i + 1] * S <= (S - C) * X[i + 1], "bias range")


def bias(x):
    # Floor of S F(x/S), including negative x.
    for i in range(1, len(X)):
        if x <= X[i]:
            w = X[i] - X[i - 1]
            return B[i - 1] + (C * x * w + S * (x - X[i - 1]) * (B[i] - B[i - 1])) // (w * S)
    raise ArithmeticError("bias domain")


# Return approximations to 2 Phi(z)-1 and exp(-z^2/2), in units 1/J.
# These integer series have error below 10000 units on [0,2].
def normal(z):
    v = z * z
    p, e, f = J, J, J
    for i in range(1, 65):
        p = -(p * v // (2 * i * J * J))
        if p == 0:
            break
        e += p
        f += p // (2 * i + 1)
    return K * z * f // (J * J), e


@lru_cache(maxsize=16384)
def quantile(r):
    # Enclose the quantile of the *rounded* mean r/S. Only the
    # last two endpoint tests certify the result. Newton is a hint.
    require(0 <= r <= 95 * S // 100, "quantile range")
    if not r:
        return 0, J
    z = r * J // S
    for _ in range(14):
        f, e = normal(z)
        correction = (r * J // S - f) * J * J // (K * e)
        z = min(2 * J, max(0, z + correction))
        if abs(correction) < 10**6:
            break
    lo, hi = z - 10**7, z + 10**7
    require(
        0 <= lo < hi <= 2 * J
        and (normal(lo)[0] + 10000) * S <= r * J <= (normal(hi)[0] - 10000) * S,
        ("quantile", r),
    )
    return z, normal(z)[1]


def density_up(r):
    return up((quantile(r)[1] + 3 * 10**7) * S, J)


def positive():
    # Opposite signs x >= y >= 0 in magnitude. Test a quadratic on
    # [0,1] by its three Bernstein coefficients.
    stack = [(0, S, 0, S)]
    leaves = skipped = count = 0
    while stack:
        l, h, b, d = stack.pop()
        count += 1
        if h < b or h * d * 25 <= 3 * S * S:
            skipped += 1
            continue
        # The lower left corner may be below the diagonal.
        l = max(l, b)
        d = min(d, h)
        if l * b * 10 >= S * S:
            t = root_up(up((S - l) * (S - b) * S * S, (S + l) * (S + b)))
            # The true box may extend beyond T=1/2. Only xy >= 3/25
            # needs this test. Clamp the upper bound using this fact.
            t = min(t, S // 2)
            e = density_up(C * l // S) * density_up(min(C * l // S, bias(b)))
            lin = up(637 * e * (4 * S * S * t + t**3), 4000 * S**4)
            end = up(
                637 * e * (20 * S**4 * t + 5 * S * S * t**3 - 8 * l * b * t * t * S), 20000 * S**6
            )
            # If [b,d] crosses a kink, include it.
            ys = [b, d] + [k for k in X if b < k < d]
            good = True
            for y in ys:
                f = bias(y)
                for x in (l, h):
                    base = S + C * x * f // (S * S)
                    v = base - up(A * (S * S + x * y), S * S)
                    w = base - up(A * (x + y), S)
                    if min(v, v + w - lin, w - end) < 0:
                        good = False
                        break
                if not good:
                    break
            if good:
                check_positive(l, h, b, d, t)
                leaves += 1
                continue
        require(max(h - l, d - b) > 1, ("positive", l, h, b, d))
        if h - l >= d - b:
            m = (l + h) // 2
            stack.extend(((l, m, b, d), (m, h, b, d)))
        else:
            m = (b + d) // 2
            stack.extend(((l, h, b, m), (l, h, m, d)))
    require(leaves > 0 and count == 2 * (leaves + skipped) - 1, "positive cover")
    print("Positive correlation boxes:", leaves, "excluded or analytic:", skipped)


# For k>=2 the scaled exact coefficient obeys a two-term recurrence
# with factors z/sqrt(k+1) and (k-1)/sqrt(k(k+1)).
roots = [isqrt(k * J * J) for k in range(N + 2)]
ratios = [0] + [isqrt((k - 1) ** 2 * J * J // (k * (k + 1))) for k in range(1, N + 1)]


@lru_cache(maxsize=2048)
def hermite(r):
    z, e = quantile(abs(r))
    if r < 0:
        z = -z
    prev, cur = 0, e * K // J
    radius0, radius = 0, 4 * 10**7
    out = []
    for k in range(1, N + 1):
        out.append(cur * Z // J)
        prev, cur = cur, z * cur // roots[k + 1] - ratios[k] * prev // J
        radius0, radius = radius, (radius0 + up(2 * J * radius, roots[k + 1]) + 3 * 10**7)
    require(max(map(abs, out)) <= Z and max(radius0, radius) * Z < J, "Hermite error")
    return out


@lru_cache(maxsize=2048)
def order(q):
    p, n = S, 0
    while p * 10**9 > S:
        p = up(p * q, S)
        n += 1
        require(n <= N, "tail length")
    return n


@lru_cache(maxsize=110000)
def twice_cut(x, y, q):
    # Lower bound for twice the separation probability at residual -q/S.
    return point(bias(x), bias(y), q)


def point(r, s, q):
    # The returned rational is within 2/10^8 of the exact value.
    if q == 0:
        return S - up(r * s, S) - 2
    ar, bs = hermite(r), hermite(s)
    val = 0
    for i in range(order(q) - 1, -1, -1):
        val = ((ar[i] * bs[i] - val) * q) // S
    return S - up(r * s, S) + val * S // (Z * Z) - up(S, 10**8)


@lru_cache(maxsize=8192)
def side(x):
    return root_up(S * S - x * x)


@lru_cache(maxsize=8192)
def chord(l, h):
    # Upper bound on maximum error of a chord of sqrt(1-x^2).
    a, b = side(l), side(h)
    w = h - l
    return max(0, up(root_up(S * S * (w * w + (a - b) ** 2)) - h * a + l * b, w))


@lru_cache(maxsize=8192)
def curve(q, h):
    # Maximum interpolation error along the residual correlation axis.
    v = S * S - h * h
    return up(637 * (h - q) ** 2 * (h * S + v * 37 // 100 + 1), 8000 * isqrt(v) * v)


def negative():
    leaves, skipped, count = 0, 0, 0
    for ix, (l, h) in enumerate(zip(X, X[1:])):
        for j in range(ix, len(X) - 1):
            b, d = X[j : j + 2]
            stack = [(l, h, b, d, 0, CAP), (l, h, b, d, CAP, S)]
            while stack:
                x, u, y, v, q, t = stack.pop()
                count += 1
                if x > y:
                    x, u, y, v = y, v, x, u
                # Residual -q requires q^2 (1+x)(1+y) <= (1-x)(1-y),
                # and the reflected condition. Test at the favorable corner.
                if q * q * (S + x) * (S + y) > S * S * (S - x) * (S - y) or q * q * (S - u) * (
                    S - v
                ) > S * S * (S + u) * (S + v):
                    skipped += 1
                    continue
                tail = q == CAP
                e1 = chord(x, u)
                e2 = chord(y, v)
                cx = up(e1 * side(max(y, min(v, 0))) * t, S * S)
                cy = up(e2 * side(max(x, min(u, 0))) * t, S * S)
                cq = 0 if tail else curve(q, t)
                # Prove a single convex combination of the two SDP upper
                # bounds works everywhere. Compute its feasible interval.
                lo, hi = 0, S
                sign = 1 if x + u + y + v >= 0 else -1
                for a in (x, u):
                    for b0 in (y, v):
                        cap = up(A * (2 * S - sign * (a + b0)), S)
                        first = S - a * b0 // S
                        prod = side(a) * side(b0)
                        for s in ((t,) if tail else (q, t)):
                            val = twice_cut(a, b0, min(s, CAP)) - cq
                            full = up(A * (first + up(s * prod, S * S) + cx + cy), S)
                            if full > cap:
                                hi = min(hi, (val - cap) * S // (full - cap))
                            elif full < cap:
                                lo = max(lo, up((cap - val) * S, cap - full))
                            elif val < cap:
                                hi = -1
                            if lo > hi:
                                break
                        if lo > hi:
                            break
                    if lo > hi:
                        break
                if lo <= hi:
                    check_negative(x, u, y, v, q, t, lo, sign)
                    leaves += 1
                    continue
                require(max(u - x, v - y, 0 if tail else t - q) > 1, ("negative", x, u, y, v, q, t))
                if not tail and cq >= max(cx, cy):
                    mid = (q + t) // 2
                    require(q < mid < t, ("q split", x, u, y, v, q, t, val, full, cap, cx, cy, cq))
                    stack.extend(((x, u, y, v, q, mid), (x, u, y, v, mid, t)))
                elif cx >= cy:
                    mid = (x + u) // 2
                    require(x < mid < u, ("x split", x, u, y, v, q, t))
                    stack.extend(((x, mid, y, v, q, t), (mid, u, y, v, q, t)))
                else:
                    mid = (y + v) // 2
                    require(y < mid < v, "y split")
                    stack.extend(((x, u, y, mid, q, t), (x, u, mid, v, q, t)))
    require(count == 2 * (leaves + skipped) - len(X) * (len(X) - 1), "cover")
    print("Negative correlation boxes:", leaves, "excluded:", skipped, flush=True)


# Recheck each accepted leaf in unscaled rational units. These checks do
# not depend on the scaled products used in the search for a subdivision.
ALPHA = Q(1756201, 2000000)
C0 = Q(399, 500)


@lru_cache(maxsize=16384)
def rational_bias(a):
    for i in range(len(X) - 1):
        if X[i] <= a <= X[i + 1]:
            left, right = X[i], X[i + 1]
            boost = Q((a - left) * B[i + 1] + (right - a) * B[i], S * (right - left))
            value = C0 * Q(a, S) + boost
            require(0 <= value - Q(bias(a), S) < Q(1, S), "bias floor")
            return value
    raise ArithmeticError("rational bias domain")


def check_positive(l, h, b, d, t):
    left, bottom, T = Q(l, S), Q(b, S), Q(t, S)
    require(
        T == Q(1, 2) or T * T * (1 + left) * (1 + bottom) >= (1 - left) * (1 - bottom), "T bound"
    )
    first = C * l // S
    second = min(first, bias(b))
    require(
        Q(first, S) <= C0 * left and Q(second, S) <= min(C0 * left, rational_bias(b)),
        "density arguments",
    )
    factor = Q(637, 1000) * Q(density_up(first), S) * Q(density_up(second), S)
    linear = factor * (T + T**3 / 4)
    end = linear - factor * Q(2, 5) * left * bottom * T * T
    for a0 in (l, h):
        x = Q(a0, S)
        for a1 in (b, d, *(k for k in X if b < k < d)):
            y = Q(a1, S)
            base = 1 + C0 * x * rational_bias(a1)
            v = base - ALPHA * (1 + x * y)
            w = base - ALPHA * (x + y)
            require(v >= 0 and v + w >= linear and w >= end, "positive leaf")


@lru_cache(maxsize=8192)
def side_check(a):
    value = Q(side(a), S)
    require(value >= 0 and value**2 + Q(a, S) ** 2 >= 1, "semicircle")
    return value


@lru_cache(maxsize=8192)
def chord_check(l, h):
    a, b = side_check(l), side_check(h)
    x, u, e = Q(l, S), Q(h, S), Q(chord(l, h), S)
    z = (u - x) * e + u * a - x * b
    require(e >= 0 and z >= 0 and z * z >= (u - x) ** 2 + (a - b) ** 2, "chord")
    return e, side_check(max(l, min(h, 0)))


def check_negative(x, u, y, v, q, t, weight, sign):
    eta = Q(weight, S)
    require(0 <= eta <= 1 and sign in (-1, 1) and 0 <= q < t <= S, "box parameters")
    require((t <= CAP or q == CAP) and not any(x < a < u or y < a < v for a in X), "affine ranges")
    a, b = Q(q, S), Q(t, S)
    ex, mx = chord_check(x, u)
    ey, my = chord_check(y, v)
    error = b * (ex * my + ey * mx)
    tail = q == CAP
    eq = Q(0) if tail else Q(curve(q, t), S)
    if not tail:
        den = 1 - b * b
        rhs = Q(637, 1000) * (b / den + Q(37, 100)) * (b - a) ** 2 / 8
        require(eq >= 0 and eq * eq * den >= rhs * rhs, "correlation curvature")
    for i in (x, u):
        for j in (y, v):
            rational_bias(i)
            rational_bias(j)
            cap = 2 - sign * Q(i + j, S)
            for k in ((t,) if tail else (q, t)):
                full = 1 - Q(i * j, S * S) + Q(k, S) * side_check(i) * side_check(j) + error
                lower = Q(twice_cut(i, j, min(k, CAP)), S) - eq
                require(lower >= ALPHA * ((1 - eta) * cap + eta * full), "negative leaf")


def gw():
    # Bound sin(x)-2*x*cos(x) at the half angle by Taylor polynomials.
    def sign_at(theta):
        x = theta / 2
        si = sum((-1) ** k * x ** (2 * k + 1) / factorial(2 * k + 1) for k in range(18))
        co = sum((-1) ** k * x ** (2 * k) / factorial(2 * k) for k in range(18))
        return (si - theta * (co + x**36 / factorial(36)), si + x**37 / factorial(37) - theta * co)

    l = Q(2331122370414422, 10**15)
    h = l + Q(2, 10**15)
    require(sign_at(l)[1] < 0 < sign_at(h)[0], "GW critical angle")
    alpha_lo = (l + 1 / l) / PI1
    alpha_hi = (h + 1 / h) / PI0
    require(
        Q(878567205784850, 10**15) < alpha_lo < alpha_hi < Q(878567205784853, 10**15), "GW ratio"
    )
    # x=y=0, v=cos(theta). Monotone enclosure of the Hermite test.
    q0 = int(S * (l * l - 1) / (1 + l * l))
    q1 = int(S * (h * h - 1) / (1 + h * h)) + 1
    require(0 < q0 < q1 < CAP, "GW correlation")
    require(
        Q(twice_cut(0, 0, q0), S) <= 2 * l / PI1
        and 2 * h / PI0 <= Q(twice_cut(0, 0, q1), S) + Q(2, 10**8),
        "GW cut",
    )
    require(Q(twice_cut(0, 0, q0), S + q1) > Q(878567, 10**6), "GW edge")
    require(
        (TARGET - Q(8776, 10000)) / (alpha_hi - Q(8776, 10000)) > Q(5169, 10000), "fraction of gap"
    )
    print("GW angle in [2.331122370414422, 2.331122370414424]")


def plackett_check(x, y, q):
    # Independent quadrature cross-check for the rounded means.
    r, s = bias(x), bias(y)

    def z(a):
        return (1 if a >= 0 else -1) * quantile(abs(a))[0]

    def exp_pair(w):
        # Taylor bracket for exp(-w) with 0 <= w <= 3.
        require(0 <= w <= 3, "quadrature exponent")
        v = 1
        for j in range(16, 0, -1):
            v = 1 - v * w / j
        return v - w**17 / factorial(17), v

    # Bound squares of exact sums and differences of quantiles.
    def square(a):
        return (Q(max(0, abs(a) - 2 * 10**7), 2 * J) ** 2, Q(abs(a) + 2 * 10**7, 2 * J) ** 2)

    a, b = square(z(r) + z(s))
    c, d = square(z(r) - z(s))
    lo = hi = 1 - Q(r * s, S * S)
    step = Q(q, 64 * S)
    for k in range(64):
        l, h = k * step, (k + 1) * step
        el = exp_pair(b / (1 - h) + d / (1 + l))[0]
        eh = exp_pair(a / (1 - l) + c / (1 + h))[1]
        dl = isqrt(int((1 - h * h) * 10**24))
        dh = isqrt(int((1 - l * l) * 10**24)) + 1
        # Round increments to bound denominator sizes.
        lo += Q(int(2 * step * el * 10**24 / (PI1 * dh)), 10**12)
        hi += Q(int(2 * step * eh * 10**24 / (PI0 * dl)) + 1, 10**12)
    require(
        lo < Q(twice_cut(x, y, q), S) < hi and hi - lo < Q(1, 100), ("quadrature check", x, y, q)
    )


def sanity():
    gw()
    require(normal(2 * J)[0] - 10000 > 95 * J // 100, "threshold range")
    require(
        Q(twice_cut(0, 0, S // 2), S) <= Q(4, 3) <= Q(twice_cut(0, 0, S // 2), S) + Q(2, 10**8),
        "angle 2 pi / 3",
    )
    for x, y, q in (
        (-3 * S // 5, 3 * S // 5, 3 * S // 5),
        (3 * S // 20, 3 * S // 20, 7 * S // 10),
        (-S // 3, 13 * S // 20, 3 * S // 5),
    ):
        require(
            q * q * (S + x) * (S + y) <= S * S * (S - x) * (S - y)
            and q * q * (S - x) * (S - y) <= S * S * (S + x) * (S + y),
            "feasible triple",
        )
        plackett_check(x, y, q)
        require(
            twice_cut(x, y, q) >= up(A * (S * S * S - x * y * S + q * side(x) * side(y)), S**3),
            "biased example",
        )
    # Independent residuals. The first pair has v=-1, the second has v=1.
    require(twice_cut(-S, S, 0) >= 2 * A and twice_cut(S, S, 0) >= 0, "pinned")
    require(twice_cut(-S, 3 * S // 5, 0) >= up(8 * A, 5), "pinned and fractional")
    require(Q(C, S) * Q(bias(S), S) == Q(798, 1000) * Q(9496, 10000), "endpoint")
    # Tight equal-bias example, and the obstruction for linear means.
    x = 158 * S // 1000
    q = up(S * (S - x), S + x)
    require(
        Q(twice_cut(x, x, q), S) + Q(2, 10**8) < Q(878103, 10**6) * Q(2 * (S - x), S),
        "upper check for this map",
    )
    x = 18 * S // 100
    q = up(41 * S, 59)
    for r, lim in ((0, Q(908, 1000)), (x, Q(86232, 10**5))):
        require(Q(point(r, r, q), S) + Q(2, 10**8) < lim * Q(41, 25), "linear chord")
    a, u, limit = Q(999999, 10**6), Q(74769, 10**5), Q(87385, 10**5)
    require(
        (1 + u * a * a) / (1 + a * a) < limit
        and (1 - u) * Q(908, 1000) + u * Q(86232, 10**5) < limit,
        "linear obstruction",
    )
    delta = Q(1, 10**8)
    require(Q(A, S) - 16 * delta > TARGET, "algorithmic slack")


if __name__ == "__main__":
    sanity()
    positive()
    negative()
    print("Certified Max-Bisection ratio:", TARGET, "(0.8781)")
    print("Pointwise factor:", Q(A, S), "(0.8781005)")
    print("Checks:", checks, "failures: 0")
    print("Peak RSS (KiB):", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
