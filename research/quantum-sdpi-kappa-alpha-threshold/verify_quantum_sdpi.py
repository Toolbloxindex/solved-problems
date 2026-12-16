"""Exact certificates for the accompanying proof. Run with Python 3."""
from fractions import Fraction as Q
from math import isqrt


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


X = Q(3, 65)
T = Q(167, 16)
P = Q(1, 10**8)
A = X * (1 + (T - 1) * P)
B = 1 - (T - 1) * P
H = A * (X * B)**-1
CUTOFF = Q(107667, 10**6)
GAP = Q(1, 10**14)
SCALE = 10**36


def convolution(left, right):
    ans = [Q(0)] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            ans[i + j] += x * y
    return tuple(ans)


def check_matrices():
    # Orthogonal two by two rotations have rows (u,v) and (-v,u).
    # All entries below are their squared moduli.
    q = T * P
    masses = (X, X * T, Q(1), T**-1)
    rows = ((1 - P, P, 0, 0), (0, 0, 1 - q, q),
            (P, 1 - P, 0, 0), (0, 0, q, 1 - q))
    require(min(masses) > 0 and 0 < P < q < 1, "input or mixing")
    require(min(masses) >= Q(1, 32) and max(masses) <= 1, "spectral ratios")
    require(4*Q(16, 2**64) + Q(1, 10**15) < GAP, "primal and flag errors")
    require(all(sum(row) == 1 for row in rows), "rotation rows")
    require(all(sum(col) == 1 for col in zip(*rows)), "rotation columns")
    for i in (0, 1):
        a, b = rows[i], rows[i + 2]
        j = i * 2
        require(a[j] * b[j] == a[j+1] * b[j+1], "rotation cross term")
    require(all(a * b == 0 for a, b in zip(*rows[:2])), "disjoint supports")
    out = [sum(a*b for a, b in zip(row, masses)) for row in rows]
    require(min(out) > 0 and out[:2] == [A, B], "output spectrum")
    require(sum(out) == sum(masses), "trace")
    c = convolution(rows[0][:2], (rows[1][2], rows[1][3] * T**-1))
    require(c == ((1-P)*(1-q), P*(2-(T+1)*P), P*P), "coherences")
    require(sum(c) == B and sum(v*X*T**j for j, v in enumerate(c)) == A,
            "first moments")
    require(q*(1-q)*T**-1 == P*(1-q), "diagonal loss")
    return ((), c, convolution(c, c))


def initial(value):
    floor = value.numerator * SCALE // value.denominator
    return floor, floor + 1


def midpoint(left, right):
    # For every base, the power at the midpoint is the geometric mean.
    return tuple((isqrt(l*r), isqrt(u*v) + 1)
                 for (l, u), (r, v) in zip(left, right))


def span(left, right):
    return tuple((Q(min(l, r), SCALE), Q(max(u, v), SCALE))
                 for (l, u), (r, v) in zip(left, right))


def mean_bounds(value, lower, upper):
    # lower and upper enclose value to the power alpha.
    return (2*value * (upper + value*lower**-1)**-1,
            2*value * (lower + value*upper**-1)**-1)


def quotient_bounds(i, powers, coefficients):
    (xl, xu), (tl, tu), (hl, hu) = powers
    x = X**i
    lo, hi = xl**i, xu**i
    base_lo, base_hi = mean_bounds(x, lo, hi)
    # Separate the j = 0 term to preserve its cancellation to order P.
    wlo = x * (x + hi**2)**-1
    whi = x * (x + lo**2)**-1
    slow_lo, slow_hi = hu**(-i), hl**(-i)
    fast_lo, fast_hi = (hl*H**-1)**i, (hu*H**-1)**i
    require(0 < wlo <= whi < 1, "power weight")
    rlo = fast_lo + wlo * max(0, slow_lo - fast_hi)
    rhi = fast_hi + whi * (slow_hi - fast_lo)
    require(0 < rlo <= rhi, "denominator shift")
    total_lo = total_hi = coefficients[i][0]
    for j, c in enumerate(coefficients[i][1:], start=1):
        mlo, mhi = mean_bounds(x*T**j, lo*tl**j, hi*tu**j)
        total_lo += c*mlo*base_hi**-1
        total_hi += c*mhi*base_lo**-1
    return rlo*total_lo*B**(-i), rhi*total_hi*B**(-i)


def certified(powers, coefficients):
    _, single = quotient_bounds(1, powers, coefficients)
    double, _ = quotient_bounds(2, powers, coefficients)
    _, mt = mean_bounds(T, *powers[1])
    delta = 1 + T - 2*mt
    if delta <= 0:
        return False
    diag = 1 - P*delta*min((1-P)*X*A**-1, (1-T*P)*B**-1)
    return double > max(single, diag) + GAP


def check_interval(coefficients):
    zero = ((SCALE, SCALE),)*3
    one = tuple(initial(v) for v in (X, T, H))
    stack = [(Q(0), Q(1, 2), zero, midpoint(zero, one), 1)]
    count, covered, deepest = 0, Q(0), 0
    while stack:
        l, r, left, right, depth = stack.pop()
        require(l == covered and l < r, "interval coverage")
        if certified(span(left, right), coefficients):
            count += 1
            covered = r
            deepest = max(depth, deepest)
            if covered >= CUTOFF:
                break
        else:
            require(depth < 60, "unresolved interval " + str((l, r)))
            mid = (l + r)*Q(1, 2)
            center = midpoint(left, right)
            stack.append((mid, r, center, right, depth+1))
            stack.append((l, mid, left, center, depth+1))
    require(covered >= CUTOFF, "missing right endpoint")
    require((count, deepest) == (157, 26), "certificate statistics")
    print("Fixed reference: certified through", CUTOFF, "with gap above", GAP)
    print("Dyadic intervals:", count, "maximum depth:", deepest)


def check_other_examples():
    r, p = Q(3, 4), Q(99, 100)
    q = r*p
    require(0 < q < p < 1, "amplitude damping rank")
    require(r*(1-p)*(1-q)**-1 == Q(3, 103), "diagonal WY")
    require(p*(1-p) < Q(1, 100) and q*(1-q) > Q(4, 25), "WY radicals")
    require(r*Q(6, 5)*Q(5, 9) == Q(1, 2) < r*r, "WY comparison")
    print("Prior Wigner-Yanase example: verified")
    # Two independent erasures. Compute the quadratic form on each flag.
    masses = (Q(3, 8), Q(1, 8), Q(1, 8), Q(3, 8))
    direction = (1, 0, 0, -1)
    require(sum(masses) == 1 and min(masses) > 0 and sum(direction) == 0,
            "correlated reference")
    before = sum(h*h*s**-1 for s, h in zip(masses, direction))
    after = Q(0)
    for mask in range(4):
        for result in set(j & mask for j in range(4)):
            group = [j for j in range(4) if j & mask == result]
            prob = sum(masses[j] for j in group)*Q(1, 4)
            tangent = sum(direction[j] for j in group)*Q(1, 4)
            after += tangent*tangent*prob**-1
    require(after*before**-1 == Q(5, 8) > Q(1, 2), "erasure comparison")
    print("Optimized reference: erasure quotient", after*before**-1)


def main():
    coefficients = check_matrices()
    check_interval(coefficients)
    check_other_examples()


if __name__ == "__main__":
    main()
