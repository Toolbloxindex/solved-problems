#!/usr/bin/env python3
"""Independent finite checks for paper.pdf, using integer arithmetic."""

import resource

# Use decimal bytes, limit virtual address space, and preserve tighter limits.
CAP = 235_000_000
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
CAP = min([CAP] + [v for v in (soft, hard) if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (CAP, CAP))

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, isqrt

CHECKS = Counter()
FAILURES = 0


def check(category, valid, case=None):
    global FAILURES
    CHECKS[category] += 1
    if not valid:
        FAILURES += 1
        if FAILURES <= 10:
            print("FAIL", category, case)


def cut(x, i, d):
    return x[:i] + x[i + d:]


def greedy(x, removed):
    """Test a labeled pattern using the next retained original position."""
    next_letter = None
    for j in reversed(range(len(x))):
        if j in removed:
            if x[j] == next_letter:
                return False
        else:
            next_letter = x[j]
    return True


@lru_cache(maxsize=4096)
def descendants(x, d):
    return frozenset(tuple(v for j, v in enumerate(x) if j not in s)
                     for s in combinations(range(len(x)), d))


def bursts(x, d):
    return {cut(x, i, d) for i in range(len(x) - d + 1)}


def column(q, n, t, burst):
    if burst:
        return q**(t - 1) * ((q - 1) * (n - t + 1) + 1)
    return sum(comb(n, j) * (q - 1)**j for j in range(t + 1))


def checksum(x, q):
    v = tuple((a - b) % q for a, b in zip(x, x[1:] + (0,)))
    return sum((i + 1) * a for i, a in enumerate(v)) % (q * len(x))


def incidence_tests(q, n, max_t):
    words = tuple(product(range(q), repeat=n))
    for t in range(1, min(n, max_t) + 1):
        col = Counter()
        bcol = Counter()
        hist = Counter()
        syndromes = set()
        binary_vt = set()
        patterns = tuple(combinations(range(n), t))
        for x in words:
            ys = descendants(x, t)
            bs = bursts(x, t)
            col.update(ys)
            bcol.update(bs)
            hist[len(bs)] += 1
            g = [tuple(x[j] for j in range(n) if j not in s)
                 for s in patterns if greedy(x, s)]
            check("greedy representatives", len(g) == len(ys) and set(g) == ys, (x, t))
            rightmost = [cut(x, i, t) for i in range(n - t + 1)
                         if i + t == n or x[i] != x[i + t]]
            check("burst representatives",
                  len(bs) == len(rightmost) and bs == set(rightmost), (x, t))
            if t == 1 or (t == 2 and q == 2):
                s = checksum(x, q)
                for y in bs:
                    check("differential checksums", (s, y) not in syndromes, (x, y))
                    syndromes.add((s, y))
                    if t == 1 and q == 2:
                        a = sum(i * v for i, v in enumerate(x, 1)) % (n + 1)
                        check("binary VT", (a, y) not in binary_vt, (x, y))
                        binary_vt.add((a, y))
        for b, counts in ((False, col), (True, bcol)):
            expected = column(q, n, t, b)
            check("column degrees", len(counts) == q**(n - t)
                  and set(counts.values()) == {expected}, (q, n, t, b))
        target = {1 + k: q**t * comb(n - t, k) * (q - 1)**k
                  for k in range(n - t + 1)}
        check("mismatch histogram", hist == target, (q, n, t))


@lru_cache(maxsize=1024)
def labeled_log(x, positions):
    """Linear coefficient in the time-count polynomial, by surjections."""
    d = len(positions)
    total = F(0)
    for k in range(1, d + 1):
        valid = 0
        for times in product(range(k), repeat=d):
            if len(set(times)) != k:
                continue
            time_of = dict(zip(positions, times))
            alive = list(range(len(x)))
            for step in range(k):
                dying = tuple(i for i, j in enumerate(alive) if time_of.get(j) == step)
                current = tuple(x[j] for j in alive)
                if not greedy(current, dying):
                    break
                alive = [j for j in alive if time_of.get(j) != step]
            else:
                valid += 1
        total += F((-1)**(k - 1) * valid, k)
    return total


@lru_cache(maxsize=1024)
def block_log(local, d):
    return labeled_log(local, tuple(range(d)))


@lru_cache(maxsize=4096)
def log_row(x, d):
    """The log series via powers of D(z)-I, independent of labeled patterns."""
    row = Counter()
    # Frontier multiplicities count chains of strict subsequences.
    frontier = Counter({x: 1})
    target = len(x) - d
    for k in range(1, d + 1):
        new = Counter()
        for v, count in frontier.items():
            for j in range(1, len(v) - target + 1):
                for w in descendants(v, j):
                    new[w] += count
        for w, count in new.items():
            if len(w) == target:
                row[w] += F((-1)**(k - 1) * count, k)
        frontier = new
    return {y: c for y, c in row.items() if c}


def log_tests():
    for q, n, limit in ((2, 7, 4), (3, 5, 3)):
        for x in product(range(q), repeat=n):
            for d in range(1, limit + 1):
                local = Counter()
                for i in range(n - d + 1):
                    c = block_log(x[i:i + d + 1], d)
                    check("mask coefficient bounds", abs(c) <= d**d, (x, i, d))
                    local[cut(x, i, d)] += c
                local = {w: v for w, v in local.items() if v}
                check("logarithm row identity", local == log_row(x, d), (x, d))
    # Here we test cancellation before collecting equal descendants.
    for x in product(range(2), repeat=5):
        for d in range(1, 5):
            for s in combinations(range(5), d):
                expected = (block_log(x[s[0]:s[0] + d + 1], d)
                            if s[-1] - s[0] == d - 1 else 0)
                check("labeled cancellation", labeled_log(x, s) == expected, (x, s))


def local_tests():
    # A tuple encodes the entire local window, including the two padded ends.
    # Comparing multisets checks every test function of that window at once.
    def window(x, j, l, r):
        return tuple(x[k] if 0 <= k < len(x) else -1 for k in range(j-l, j+r+1))

    for n in range(1, 7):
        for x in product(range(2), repeat=n):
            for d in range(1, min(n, 3) + 1):
                for i in range(n-d+1):
                    y = cut(x, i, d)
                    for l, r in product(range(3), repeat=2):
                        expected = Counter(window(y, j, l, r) for j in range(len(y)))
                        expected.subtract(window(x, j, l, r) for j in range(n))
                        actual = Counter()
                        for j in range(max(0, i-r), min(n, i+d+l)):
                            actual[window(x, j, l, r)] -= 1
                            if j < i or j >= i+d:
                                actual[window(y, j if j < i else j-d, l, r)] += 1
                        check("local differences", not any(v != actual[key]
                              for key, v in expected.items()) and not any(v != expected[key]
                              for key, v in actual.items()), (x, i, d, l, r))
    for n in range(4, 9):
        for x in product(range(2), repeat=n):
            for t in (1, 2, 3):
                for burst in (False, True):
                    b = t if burst else 1
                    ys = bursts(x, t) if burst else descendants(x, t)
                    row = len(bursts(x, b))
                    for y in ys:
                        diff = abs(row - len(bursts(y, b)))
                        check("output statistic change", diff <= 3*t, (x, y, t, b))


def neumann_tests(q, n, t, burst, k):
    """Exact finite geometric identity and clipped cover using measured bad rows."""
    h = 1 if burst else t
    scale = F(((q - 1) * n)**h, q**h * factorial(h))
    delta = F(1, 4**k)
    rows = bursts if burst else descendants

    @lru_cache(maxsize=4096)
    def residual(x, j):
        if not j:
            return F(1)
        return residual(x, j - 1) - sum(residual(y, j - 1) for y in rows(x, t)) / scale

    def raw(y):
        return sum(residual(y, j) for j in range(k))

    raw_y = {y: raw(y) for y in product(range(q), repeat=n - t)}
    cost = {y: max(F(0), min(w, F(4, 3))) / (scale * (1 - delta))
            for y, w in raw_y.items()}
    demands = Counter()
    mass = F(0)
    for x in product(range(q), repeat=n):
        ys = rows(x, t)
        check("geometric identity", sum(raw_y[y] for y in ys) / scale
              == 1 - residual(x, k), (q, x, t, burst))
        row = sum(cost[y] for y in ys)
        mass += row
        if row < 1:
            demands[min(ys)] += 1
    check("cover cost double count", sum(cost.values()) * column(q, n, t, burst)
          == mass, (q, n, t, burst))
    for y, v in demands.items():
        cost[y] += v
    for x in product(range(q), repeat=n):
        check("repaired cover", sum(cost[y] for y in rows(x, t)) >= 1, (q, x, t))
    residual.cache_clear()


def finite_ratio(q, n, t, burst):
    h = 1 if burst else t
    k = n // (8192 * t**2 * h**2)
    if k < 1:
        raise ValueError("outside Theorem 1 range")
    delta = F(1, 4**k)
    beta = F(2, 2**(n // (8192 * h**2)))
    lam = column(q, n, t, burst)
    return (1 + delta + F(4, 3) * 2**h * beta) / (1 - delta) + F(lam, q**t) * beta


def bound_tests():
    for t in range(1, 13):
        for burst in (False, True):
            h = 1 if burst else t
            n = 8192 * t**2 * h**2
            eta = F(1, 16 * h)
            arg = 4 * t * 2 * t / (n * eta)
            check("width and tail constants",
                  eta + 4 * arg <= F(1, 8*h) and F(6*t, n) <= eta/2
                  and eta**2 / 32 == F(1, 8192*h*h))
            if burst:
                check("burst multiplier", eta + 4 * arg < F(1, 4), t)
                continue
            rest = F(8, 7) * ((1 + F(16*t**3, n))**(t - 1) - 1)
            check("composition multiplier", (1 + F(1, 8*t))**t - 1 + rest < F(1, 4))
    n = 8192 * 128
    for h, n0, tail, power in ((1, 2**20, 127, 106), (2, 2**24, 511, 254)):
        delta, beta = F(1, 4**128), F(1, 2**tail)
        worst = (1 + delta + F(4, 3)*2**h*beta)/(1-delta) + n0**h*beta
        check("uniform finite examples", n0 // (8192*h**4) == 128
              and n0 // (8192*h*h) == tail + 1 and 1 < worst < 1 + F(1, 2**power))
    for q in (2, 3, 4, 5, 8, 31):
        ratio = finite_ratio(q, n, 1, False)
        lam = column(q, n, 1, False)
        report = F(1, lam) + F(q*(4*q + 3), (q - 1)**3 * (n - 2) * (n - 1) * n)
        check("single deletion comparison", 1 < ratio and ratio / lam < report, q)
    n = 8192 * 16 * 128
    check("two deletion comparison", finite_ratio(2, n, 2, False)
          / column(2, n, 2, False) < F(2, n*n + n + 1))
    check("burst comparison", finite_ratio(2, n, 2, True)
          / column(2, n, 2, True) < F(1, 2*(n-1)))


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def deriv(a):
    return [i*x for i, x in enumerate(a) if i]


def evaluate(a, x):
    s = 0
    for v in reversed(a):
        s = s*x + v
    return s


def root_bounds(x, scale=10**30):
    """Outward enclosure by integer square root with a rational denominator."""
    a = isqrt(x.numerator * scale**2 // x.denominator)
    return F(a, scale), F(a+1, scale)


def example_tests():
    numerator = [1, 0, 1]
    denominator = [0, -2, 3, 2, -1]
    p = [1, -3, -4, 2, -1, 1]
    left = mul(deriv(numerator), denominator)
    right = mul(numerator, deriv(denominator))
    check("derivative polynomial", [a-b for a, b in zip(left, right)] == [2*c for c in p])
    shift = [sum(comb(j, k)*p[j] for j in range(k, len(p))) for k in range(len(p))]
    check("one positive root", shift == [-4, -4, 6, 8, 4, 1])
    a, b = F("1.6994537351"), F("1.6994537352")
    check("root isolation", 1 < a < b and b*b < 3 and evaluate(p, a) < 0 < evaluate(p, b))
    dmin = -b**4 + 2*a**3 + 3*a*a - 2*b
    dmax = -a**4 + 2*b**3 + 3*b*b - 2*a
    lower = F("0.5768174")
    upper = F("0.5768175")
    check("optimal uniform threshold", dmin > 0 and
          F(8, 15) < lower < (1+a*a)/dmax < (1+b*b)/dmin < upper and 3*upper**2 < 1)

    m = F(1, 100000)
    u = F("1.69945")
    z = 2/(u*u - 1)
    x = 1 + (z*z - 1)/upper
    y = (1-m*x)/(1-m)
    check("finite witness normalization", 0 < y < 1 < x and m*x + (1-m)*y == 1
          and 1 + upper*(x-1) == z*z)
    # The reverse inequality at (1/2,-1/2) is E sqrt(f) E [1/sqrt(Tf)] <= 1.
    s = m*root_bounds(x)[0] + (1-m)*root_bounds(y)[0]
    v = m/z + (1-m)/root_bounds(1 + upper*(y-1))[1]
    check("finite strict violation", s*v > 1 + F(1, 10**14))
    for law in ((1, 1), (1, 2, 7), (1, 3, 4, 6), (1, 1, 1, 1, 1)):
        weights = [F(v, sum(law)) for v in law]
        for values in product((F(1, 4), F(1), F(3)), repeat=len(law)):
            mean = sum(w*t for w, t in zip(weights, values))
            vals = [t/mean for t in values]
            h = sum(w*root_bounds(t)[1] for w, t in zip(weights, vals))
            j = sum(w/root_bounds(1+lower*(t-1))[0] for w, t in zip(weights, vals))
            if min(vals) != max(vals):
                check("uniform bound samples", h*j < 1, (law, values))
            # The self-dual (1/2,-1) threshold is 1/2.
            k = sum(w*2/(1+t) for w, t in zip(weights, vals))
            if min(vals) != max(vals):
                check("self-dual samples", h*h*k < 1, (law, values))


def reduction_tests():
    for a in range(-10, 10):
        for c in range(-12, a):
            p, r = F(a, 10), F(c, 10)
            g2 = (1-p)/(1-r)
            if (1-p)*(1-r) > 1:
                p, r = r/(r-1), p/(p-1)
            check("orientation and curvature", 0 < p < 1 and r < p and
                  (1-p)*(1-r) <= 1 and g2 == (1-p)/(1-r)
                  and g2 <= ((2-p)/(2-r))**2)
    for weights in ((1, 2, 3, 4), (2, 2, 3), (3, 4, 8), (1, 1, 1, 1)):
        mu = [F(v, sum(weights)) for v in weights]
        m = min(mu)
        for f in product(range(1, 5), repeat=len(weights)):
            if min(f) == max(f):
                continue
            mean = sum(w*v for w, v in zip(mu, f))
            high = [(w/m, m*(v/mean-1)/(1-m)) for w, v in zip(mu, f) if v > mean]
            low = [(w, 1-v/mean) for w, v in zip(mu, f) if v < mean]
            mass = sum(w for w, _ in low)
            shortage = sum(w*z for w, z in low)
            check("high/low balance", (1-m)*sum(a*d for a, d in high) == shortage < mass)
            for k in (2, 3, 5):
                left = sum(w*z**k for w, z in low)
                right = (1-m)*sum(a*d**k for a, d in high)
                check("convex aggregation", left >= mass*(shortage/mass)**k
                      >= (1-m)*(shortage/(1-m))**k >= right)
                if left == right:
                    check("equality constraints", len(high) == 1 and high[0][0] == 1
                          and len(set(z for _, z in low)) == 1 and mass == 1-m)


def main():
    check("address space cap", resource.getrlimit(resource.RLIMIT_AS) == (CAP, CAP)
          and 0 < CAP <= 235_000_000)
    for q, max_n, max_t in ((2, 9, 4), (3, 6, 3), (4, 5, 3)):
        for n in range(1, max_n+1):
            incidence_tests(q, n, max_t)
    log_tests()
    local_tests()
    for args in ((2, 8, 1, False, 4), (2, 8, 2, True, 3),
                 (2, 8, 2, False, 3), (3, 5, 1, False, 3)):
        neumann_tests(*args)
    bound_tests()
    reduction_tests()
    example_tests()
    for label, count in sorted(CHECKS.items()):
        print(f"{count:7d}  {label}")
    print(f"RLIMIT_AS = {CAP} bytes")
    print(f"Peak RSS (Linux KiB) = {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}")
    print(f"{sum(CHECKS.values())} checks, {FAILURES} failures")
    return int(FAILURES != 0)


if __name__ == "__main__":
    raise SystemExit(main())
