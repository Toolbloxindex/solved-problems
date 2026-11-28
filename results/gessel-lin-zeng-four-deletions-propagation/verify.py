"""Exact arithmetic for the four-deletion propagation proof."""

from fractions import Fraction as F
from functools import cache
from math import comb


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(k, x):
    return tuple(sorted((k * x[0], k * x[1])))


def sub(x, y):
    return add(x, scale(-1, y))


def mul(x, y):
    endpoints = [a * b for a in x for b in y]
    return min(endpoints), max(endpoints)


def square(x):
    a, b = x
    return (0 if a <= 0 <= b else min(a * a, b * b)), max(a * a, b * b)


def atan(x):
    lo = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(24))
    return lo, lo + x**49 / 49


def unit_log(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = sum(2 * z**(2*j+1) / (2*j+1) for j in range(24))
    return lo, lo + 2*z**49 / (49*(1-z*z))


PI = sub(scale(16, atan(F(1, 5))), scale(4, atan(F(1, 239))))
LOG2 = unit_log(F(2))


def round_out(x, bits=48):
    grid = 1 << bits
    return F((grid * x[0]).__floor__(), grid), F((grid * x[1]).__ceil__(), grid)


@cache
def log(x):
    assert x > 0
    power = 0
    while x > 2:
        power += 1
        x /= 2
    while x < 1:
        power -= 1
        x *= 2
    return round_out(add(unit_log(x), scale(power, LOG2)))


@cache
def boundary(v):
    logit = log((1-v*v)/(v*v))
    real_beta = sub((1, 1), scale(v/2, log((1+v)/(1-v))))
    return logit, real_beta


def cmul(z, w):
    return sub(mul(z[0], w[0]), mul(z[1], w[1])), add(mul(z[0], w[1]), mul(z[1], w[0]))


def density_lower(x, y):
    left_l, left_a = boundary(x)
    right_l, right_a = boundary(y)
    a = right_a[0], left_a[1]
    b = mul(scale(F(1, 2), PI), (x, y))
    z = (right_l[0], left_l[1]), scale(-1, PI)
    beta = a, b
    z2 = cmul(z, z)
    imag = cmul(cmul(z2, z2), cmul(cmul(beta, beta), beta))[1]
    if imag[1] >= 0:
        return F(0)
    return -imag[1] / (27 * PI[1] * add(square(a), square(b))[1]**3)


def certify_density(start, end, threshold, weighted=False):
    accepted = []
    pending = [(start, end, 0)]
    while pending:
        left, right, depth = pending.pop()
        lower = density_lower(left, right)
        if weighted:
            lower *= left**4
        if lower >= threshold:
            accepted.append((left, right, lower))
        else:
            assert depth < 18
            mid = (left + right) / 2
            pending += [(mid, right, depth+1), (left, mid, depth+1)]
    accepted.sort()
    assert accepted[0][0] == start and accepted[-1][1] == end
    assert all(a[1] == b[0] for a, b in zip(accepted, accepted[1:]))
    return len(accepted), min(cell[2] for cell in accepted)


def check_density():
    start, end = F(1, 256), F(31, 32)
    assert 1-end*end <= F(1, 16) and 1-start*start >= 1-F(1, 2**15)
    assert density_lower(F(1, 2), F(1, 2)) > F(1, 4)
    cells, bound = certify_density(start, end, F(1, 4))
    print("density collar", cells, "cells, lower ppm", (10**6*bound).__floor__())
    cells, bound = certify_density(F(11, 512), end, F(11, 10**6), weighted=True)
    print("weighted density collar", cells, "cells, lower ppb", (10**9*bound).__floor__())


def convolution(a, b, order):
    return [sum(a[k] * b[j-k] for k in range(j+1)) for j in range(order+1)]


def quotient(a, b):
    out = []
    for j, coeff in enumerate(a):
        out.append((coeff-sum(b[k] * out[j-k] for k in range(1, j+1))) / b[0])
    return out


def check_near_zero():
    order = 16
    c = [F(1, j+1) for j in range(order+1)]
    y = [F(3, 2*j+3) for j in range(order+1)]
    c2 = convolution(c, c, order)
    y3 = convolution(convolution(y, y, order), y, order)
    value = 64 * quotient(convolution(c2, c2, order), y3)[16]
    assert F(1002, 1000) < value < F(1003, 1000)
    assert 2**19 * (1+2**18)**16 < 2**323
    print("near-zero limiting score", (1000000*value).__floor__(), "ppm")


def insert(length, p):
    if not p:
        return []
    out = [0]*(len(p)+1)
    for j, c in enumerate(p):
        out[j] += (j+1)*c
        out[j+1] += (length-j)*c
    return out


def poly_add(p, q):
    return [(p[j] if j < len(p) else 0) + (q[j] if j < len(q) else 0)
            for j in range(max(len(p), len(q)))]


@cache
def source(n, i):
    if i < 0 or i > n:
        return []
    if n == 1:
        return (1, 1) if i == 0 else (1,)
    length = 3*n-3-i
    retained = insert(length, source(n-1, i))
    return tuple(insert(length+1, poly_add(retained, source(n-1, i-1))))


def reflected(p, power, j):
    return sum(c*comb(power+j-k-1, j-k) for k, c in enumerate(p[::-1]) if k <= j)


def marked_occupied(last, occupied, marks):
    # A label is unused, occupied unmarked (h^2), or occupied marked (h).
    coefficients = [[0]*(marks+1) for _ in range(occupied+1)]
    coefficients[0][0] = 1
    for h in range(1, last+1):
        for k in range(min(occupied, h), 0, -1):
            for i in range(min(k, marks)+1):
                coefficients[k][i] += h*h*coefficients[k-1][i]
                if i:
                    coefficients[k][i] += h*coefficients[k-1][i-1]
    return coefficients[occupied][marks]


def check_source():
    for n in (4, 6, 9, 12, 24):
        q = insert(3*n-3, source(n-1, 0))
        p3 = insert(3*n-3, source(n, 3))
        p4 = insert(3*n-3, insert(3*n-4, source(n, 4)))
        assert len(q) == 2*n-1 and len(p3) == len(p4) == 2*n-2
        for j in range(9):
            assert reflected(q, 3*n-1, j) == (n+j)*marked_occupied(n+j-1, n-1, 0)
            for i, p in ((3, p3), (4, p4)):
                assert reflected(p, 3*n-1, j) == (n+j+1)**(i-2)*marked_occupied(n+j, n, i)
    print("ordinary insertion versus marked occupied coefficients at ranks 4,6,9,12,24, orders 0–8")


def check_bounds():
    assert F(69, 100) < LOG2[0] <= LOG2[1] < F(7, 10)
    assert F(157, 50) < PI[0] <= PI[1] < F(22, 7)
    # Far density estimate after separating the three powers of v.
    beta = F(22, 35)**2
    r = F(1, 10)
    correction = F(7, 40)*F(255, 254)
    assert ((1-beta)*(1-3*r*r)-3*correction/4)*F(99, 100)**3 > F(2, 5)*(1+r*r)**3

    m = 2**19
    c = F(8, 135)*(3*F(2)**-13)**2*F(22, 3)**3
    leakage = F(2, m*m)*(2**16+2**18)
    assert c < F(2)**-18 and F(3, 4)*m*c == F(1331, 1080)
    assert F(1331, 1080)-leakage-F(1, 8) > 1
    assert 53+80*m+3 < 2**26
    assert 4/(12*F(69, 100)) < F(99, 200)
    assert 4/(11*F(69, 100))-F(69, 2048) < F(99, 200)
    assert F(4, 5)*48 > 53*F(7, 10)+F(6, 5)
    assert 19+42*48*2**16+53 < 2**27
    assert 43*F(2)**-53 < F(2)**-32/100
    assert F(157, 50)**2/(4*F(1001, 1000)**2) > F(12, 5)
    assert F(1001, 1000)**2*(F(22, 7)**2*F(1001, 1000)**2/4+F(1, 10**6)) < F(5, 2)
    assert F(12, 5)/F(61, 40)**2 > F(41, 40)
    assert F(5, 2)/F(8, 5)**2 == F(125, 128)
    assert F(7, 11)*(F(3, 2)-F(1, 1000)) > F(19, 20)
    assert F(100, 157)*(F(5, 3)+F(1, 1000)+2*F(5, 3)**2/2**16) < F(107, 100)
    assert F(1, 19)+F(4, 1000) < F(8, 100)
    assert (1-F(1, 103))**4*F(9999, 10000) > F(961, 1000)
    assert (1+F(1, 103))**4*F(1001, 1000)**4+F(1, 10000) < F(261, 250)
    assert F(999, 1000)**4*F(9999, 10000) > F(961, 1000)
    assert F(1001, 1000)**8+F(1, 10000) < F(261, 250)
    assert F(1001, 1000)*F(261, 250)/F(961, 1000)*(1+F(7, 206))**4 < F(5, 4)
    print("original compact leakage, exterior joins and secant margins")

    m = 100000
    c = F(11, 10**6)
    leakage = F(2, m*m)*(2**16+2**18)
    assert F(2)**-11-F(1, 2*m) > F(11, 512)**2
    assert 1-F(1, 8)+F(1, 2*m) < F(31, 32)**2
    assert F(17, 18)*m*c-leakage-F(1, 128) > 1
    assert 13+2*m.bit_length()+2+80*m+7 < 2**23
    assert F(31, 16)*20 > 53*F(7, 10)+F(6, 5)
    assert 19+42*20*2**13+53 < 2**23
    assert 43*F(2)**-53 < F(2)**-26/100
    assert 2**23*F(69, 100) > 5*10**6
    assert F(8, 2**13)+F(1, 50000) < F(1, 1000)
    assert F(9, 2**13)**2 < F(2, 10**6)
    assert F(18, 2**13)+F(1, 10000) < F(3, 1000)
    assert F(157, 50)**2/(4*F(1003, 1000)**2) > F(49, 20)
    assert F(1002, 1000)**2*(F(22, 7)**2*F(1001, 1000)**2/4+F(2, 10**6)) < F(5, 2)
    assert F(49, 20)/F(25, 16)**2 > F(1003, 1000)
    assert F(5, 2)/F(8, 5)**2 == F(125, 128)
    assert F(3*2**21, 1003*80) > 70
    assert F(3*2**21, 128*40) > 100
    assert F(7, 11)*(F(31, 20)-F(1, 1000)) > F(49, 50)
    assert F(100, 157)*(F(13, 8)+F(1, 1000)+2*F(13, 8)**2/2**13) < F(26, 25)
    assert F(1, 25)+F(4, 1000) < F(1, 20)
    assert F(1, 49)+F(4, 1000) < F(1, 20)
    ell = 12*F(69, 100)
    lower, upper = F(9759, 10000), F(10287, 10000)
    assert (1-F(1, 20)/ell)**4*F(9999, 10000) > lower
    assert (1+F(1, 20)/ell)**4*F(1001, 1000)**4+F(1, 10000) < upper
    assert F(999, 1000)**4*F(9999, 10000) > lower
    assert F(1001, 1000)**8+F(1, 10000) < upper
    assert F(1001, 1000)*upper/lower*(1+F(7, 20)/ell)**4 < F(5, 4)
    print("sharper compact leakage, exterior joins and secant margins")


if __name__ == "__main__":
    check_density()
    check_near_zero()
    check_source()
    check_bounds()
    print("PASS")
