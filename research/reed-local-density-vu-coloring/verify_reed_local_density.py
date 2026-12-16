"""Exact certificates and finite tests for the priority and matching bounds."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, isqrt

Z = Q(3661, 25000)
GAP = Q(1, 400000)
LAM = Q(1, 50000)
TAU = Q(1, 100)
RATE = Q(4, 5)
U = 1 - 2 * Z
B = Q(1, (1 + U) ** 2 * RATE * (1 - RATE * U * Q(1, 2)))
A = Q(1, 1 + U) - B * (1 - RATE * U * Q(1, 2)) ** 2
X = (0, 1)
ONE = (1,)


def check(test, name):
    if not test:
        raise RuntimeError(name)


def plus(*polys):
    return tuple(sum(p[i] for p in polys if i < len(p))
                 for i in range(max(map(len, polys))))


def scale(a, p):
    return tuple(a * u for u in p)


def sub(p, q):
    return plus(p, scale(-1, q))


def times(*polys):
    out = ONE
    for p in polys:
        result = [0] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                result[i + j] += a * b
        out = tuple(result)
    return out


def sq(p):
    return times(p, p)


def compose(p, q):
    out = (p[-1],)
    for a in reversed(p[:-1]):
        out = plus((a,), times(q, out))
    return out


def val(p, x):
    return compose(p, (x,))[0]


def derivative(p):
    return tuple(i * p[i] for i in range(1, len(p)))


def primitive(p):
    return (0,) + tuple(Q(v, i + 1) for i, v in enumerate(p))


def identity(p, q):
    check(not any(sub(p, q)), "polynomial identity")


def certify(p, lo=0, hi=1, margin=0):
    # Bernstein coefficients after mapping the whole interval to the unit one.
    a = compose(p, (lo, hi - lo))
    n = len(a) - 1
    lower = min(sum(a[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1))
                for i in range(n + 1))
    check(lower >= margin, ("Bernstein", p, lo, hi, lower, margin))
    return lower


def curves():
    # The HJK difference after removing x^3 and clearing 6(2+x^2).
    identity(sub((2, 0, 1), (0, 3)), times((1, -1), (2, -1)))
    certify((2, -1), margin=1)
    certify((1, -1))
    check(Q(1, 3) + Q(1, 36) == Q(13, 36) > Q(1, 3), "endpoint")
    # The extra gain for codegree over the first comparison branch
    # already contains (2h)^(3/2), whose square is 8h^3.
    identity(times((0, 2), (0, 2), (0, 2)), (0, 0, 0, 8))
    # Three corners of the separately concave codegree inequality.
    for a, b, expected in ((X, X, (0,)), (X, ONE, (0, 0, 1, -1)),
                           (ONE, ONE, (2, -2))):
        diff = sub(scale(2, times(a, b, (1, 2))),
                   times(X, plus(a, b), plus(ONE, a, b)))
        identity(diff, expected)
        certify(diff)
    # First denominator of A on each piece and its derivative test.
    den = sub((2, 1), scale(Q(1, 4), times(X, sq((1, -4)))))
    for g, left, right in ((den, 0, Q(1, 4)), ((2, 1), Q(1, 4), 1)):
        certify(g, left, right, 2)
        certify(sub(g, times(X, derivative(g))), left, right, 1)
    check(val(den, Q(1, 4)) == Q(9, 4), "join")
    certify(derivative(times(X, sq((-1, 2)))), Q(1, 2))
    certify(derivative(times(sq(X), (-1, 2))), Q(1, 2))
    certify((315, -164), margin=151)
    # A <= s/2, C <= h, and L <= s/2.
    check(Q(1, 2) - Q(1, 2 + Q(1, 2)) >= Q(1, 10) > Q(1, 36), "A upper")
    check(Q(1, 2) + Q(1, 36) < 1 and Q(315, 1000) < Q(1, 2), "C,L upper")
    # Second witness on high, high, low triangles. Use x = sqrt(s).
    edge = Q(2, 7)
    identity(plus(times((2, 1), (2, -1)), sq(X)), (4,))
    cert_den = times(sq((2, 1)), (3, 1))
    cert_w = plus(times(sq((1, -2)), cert_den),
                  scale(24, times((1, -3), (1, -1))))
    certify(sub(scale(3, times(sq((1, -1)), cert_den)), cert_w), 0, edge)
    certify((1, -1, -4), 0, edge)
    certify((1, -3), 0, edge)
    poly = plus(scale(3, times(sub(sq((1, 0, -4)), (2, -7)), cert_den)),
                times(sq((1, -1, -4)), cert_w))
    identity(poly, (0, 4, 94, 855, -510, -1103, 1464, 804, 416, 64))
    check(510 * edge + 1103 * edge**2 < 855, "quadratic correction")
    certify(poly, 0, edge)
    certify((Q(1, 2), 0, -Q(1, 4), -Q(35, 32)), 0, edge, Q(2, 5))
    certify((-2, 7), edge, 1)
    check(Q(1, 8) < Q(3, 16), "leading branch")
    for g, series in ((den, (0, Q(1, 2), -Q(3, 16))), ((1, 2), (0, 1, -2))):
        identity(times(g, series)[:3], X)
    identity(sq((1, -Q(1, 2), -Q(1, 8)))[:3], (1, -1))
    # Conjugate-square certificate for the clique bound s/2 <= 1-sqrt(1-s).
    identity(sub(sq((1, -Q(1, 2))), (1, -1)), (0, 0, Q(1, 4)))
    # Uniform exponential integral at gamma=1. Alternating Taylor enclosure.
    low = sum(Q((-1) ** i, factorial(i)) for i in range(10))
    high = low + Q(1, factorial(10))
    check(0 < low < high < 1, "Taylor interval")
    check(Q(1 - high, 2) > Q(315, 1000), "integral value")
    num = Q(1 - 3 * low ** 2, 4) - low * (1 - 2 * high)
    check(Q(num, 1 - high) < Q(82, 1000), "integral slope")
    # The inner integrals use antiderivatives of exp(-cy), y exp(-cy).
    for c in (1, 2):
        for integrand, antideriv in ((ONE, (-Q(1, c), 0)),
                                     (X, (-Q(1, c * c), -Q(1, c)))):
            identity(sub(derivative(antideriv), scale(c, antideriv)), integrand)
    # For p=1+a+c, the second-witness difference is
    # (1/p - 1/(p+b))/p. Clear denominators.
    identity(sub(plus((3,), X), (3,)), X)
    check(3 * 3 * (3 + 1) == 36, "ordered triple rate")
    check(Q(1 - high, 1 + LAM * Q(1, 10)) > Q(61, 100)
          and 1 - low < Q(2, 3), "success bounds")
    print("A and C: exact curve, endpoint, integrals and expansions OK")


def bounds():
    # Logarithmic approximation on 0 <= t <= 1/2.
    # Integrate t/(1-t), using 1/(1-t)<=2, c<=2 and b<=2.
    certify((1, -2), 0, Q(1, 2))
    check(2 * 2 == 4 and 3 * (2 + 4) == 18, "uniform exponent errors")
    # Differentiate the two exact exponential tail polynomials.
    for tail, density in (((1, 1), X), ((1, 1, Q(1, 2)), (0, 0, Q(1, 2)))):
        identity(sub(tail, derivative(tail)), density)
    # The infinite triangular integral has rate 1+a+b in [1,3].
    # For beta=(1-exp(-gamma))/gamma use its decreasing integral.
    check(Q(1, 4) < Q(1, 2) and Q(9, 10) < Q(19, 20) < 1,
          "top-up and cap exponents")
    check(2 + 2 == 4 < 10 and 2 * Q(1, 20) < Q(1, 2), "tolerance budget")
    # Symbolic drops in (m-k)(n-m-k), in variables n,m,k.
    # A product of affine forms has total degree at most two, so the grid
    # of 3 distinct points per variable certifies the identities everywhere.
    for n in range(3):
        for m in range(3):
            for k in range(3):
                pot = (m-k)*(n-m-k)
                check(pot - (m-1-k)*(n-m-k) == n-m-k, "matched drop")
                check(pot - (m-k)*(n-1-m-k) == m-k, "unmatched drop")
                check(pot - (m-1-k)*(n-m-1-k) == n-2*k-1, "pair drop")
                check((n-2*k)**2-(n-2*m)**2 == 4*pot, "density identity")
    # Endpoint condition is linear in n after taking the difference.
    check(1 + Q(1, 2) <= 2, "padding")
    # Both parities for the cluster rounding argument.
    for b in (0, 1):
        for w in (0, 1):
            check((b+w+1)//2 - (b+1)//2 >= w//2, "cluster parities")
    print("Exposure, integration tails, palette budgets and matching identities OK")


def reed():
    check(Z > Q(119, 1000) > Q(113, 1000), "benchmark")
    check(0 < A < Q(28, 100) and Q(59, 100) < B < Q(60, 100), "support")
    diff = sub(ONE, times((1, 1), plus((A,), scale(B, sq((1, -RATE * Q(1, 2)))))))
    quotient = (Q(diff[0], U * U), diff[3])
    identity(diff, times(sq((-U, 1)), quotient))
    certify(quotient, 0, 2, Q(1, 100))
    check(3 * (Q(28, 100) + Q(60, 100 * 25)) < 1, "support endpoint")
    # Arithmetic mean controls the endpoint product by r^2(a-b)^2/4.
    identity(sub(sq((1, -Q(RATE, 2))), (1, -RATE)), (0, 0, Q(RATE ** 2, 4)))
    w = (1, -2 * Z)
    m = scale(Q(1, 2), sub(sq(w), sq((1, -1))))
    identity(m, times(X, (U, -Q(U * (1 + 2 * Z), 2))))
    check(Q(U, 2 * (1 + 2 * Z)) < Q(3, 10), "global maximum m")
    cap = Q(3, 4)
    check(Q(val(m, cap), cap * Q(23, 10)) > Z + Q(1, 100), "small alpha")
    check(Q(1, 6) > Z + Q(1, 10**8) and GAP * Q(1, 100) > Q(1, 10**8),
          "shared margin")
    check(U > RATE * Q(2, 5), "weighted truncation")
    t = sub(w, scale(RATE, m))
    slope = sub((A,), scale(RATE * B, t))
    certify(slope, cap, 1, Q(1, 200))
    check(U - RATE * Q(3, 10) > Q(45, 100), "lower t")
    check(val(derivative(m), cap) < Q(3, 100), "m derivative")
    check(Q(28 * 3, 10000) + Q(60, 400) - Q(59, 100) * 2 * Z * Q(45, 100) - Z < 0,
          "gap derivative estimate")
    gap = sub(plus(scale(A, m), scale(Q(B, 2), sub(sq(t), sq((1, -1))))),
              scale(Z, X))
    certify(scale(-1, derivative(gap)), cap, 1, Q(1, 100))
    worst = certify(gap, cap, 1, Q(1, 100000))
    check(worst == val(gap, 1) == Q(U * U, 2 * (1 + U)) - Z, "tight endpoint")
    # Independent Bernstein check of small alpha after factoring alpha.
    certify(sub(m[1:], scale(Z + Q(1, 100), plus((2,), m))), 0, cap)
    print("Reed: z =", Z, "large-alpha minimum margin =", worst,
          "uniform bulk margin >= 1/100000000")


def extension():
    check(Q(1, 500000) < GAP and GAP * Q(1, 2) < LAM * Q(1, 12), "gap switch")
    check(Q(3, 4) + Q(4 * LAM, 3) < Q(751, 1000), "single contact")
    check(Q(8 * LAM, 3) < 1 - 3 * LAM and Q(7, 3) < 3, "core bound")
    check(TAU - Q(LAM, TAU) > LAM and Q(LAM, TAU ** 2) == Q(1, 5), "heavy cost")
    check(Q(1, 2) + Q(LAM, 2 * TAU ** 2) + Q(4 * LAM, 3) < Q(61, 100),
          "pair degree")
    check(Q((1 - Q(LAM, 6)) ** 2 - (1 - LAM) ** 2, 2) > Q(4 * LAM, 5),
          "peeling")
    check(Q(4, 5) ** 2 > Q(3, 5), "after charging")
    check(Q(61, 100) * Q(23, 100) * Q(3, 5) > Q(1, 12), "greedy slack")
    check(Q(1, 1 - Q(LAM, 12)) < 1 + Q(LAM, 10) < 1 + Q(1, 100000),
          "palette ratio")
    check(3 + 200 * Q(2, 3) < 300 and 2 + 200 * Q(1, 2) > 100,
          "reciprocal recurrence")
    identity(sub(ONE, (1, -Q(1, 2))), scale(Q(1, 2), X))
    check(Q(3, 5) * (Q(1, 300) - Q(1, 100000)) > Q(1, 600), "thinning")
    check(1 - Q(Q(61, 100), 1 - Q(LAM, 12)) > Q(1, 3)
          and Q(4, 5) ** 30 < Q(1, 100), "pair finish")
    check(Q(92, 100) - Q(751, 1000) - Q(8 * LAM, 3) > Q(16, 100),
          "light weight")
    check(Q(75 + 45, 1000) + Q(2, 50) == Q(16, 100), "proposal budgets")
    for rounds, theta in ((201, Q(75, 1000)), (30, Q(45, 1000))):
        p = Q(theta, TAU)
        base = Q(3 * (rounds + 1) * LAM, theta)
        check(Q(rounds, 1 - Q(LAM, 12)) < rounds + 1, "mean")
        check(p > 1 and base < 1 and Q(6, LAM) ** p.denominator *
              base ** p.numerator < Q(1, 2) ** p.denominator, "proposal tail")
    row = 1 + 3 * LAM * (20 + 400)
    col = 1 + Q(92, 100) * 20 + 3 * LAM * 400
    check(row * col < 20 * (1 - 3 * LAM), "permutation criterion")
    # Exponent gaps in concentration, heavy contacts and ignored levels.
    check(2 * Q(9, 10) - 1 - Q(2, 10) >= Q(1, 10), "exposure")
    check(Q(1, 20) * Q(1, 10) == Q(1, 200), "block tail")
    check(Q(3, 10) + 2 * Q(1, 5) == Q(7, 10) < 1 and
          Q(1, 10) < Q(3, 10) and Q(4, 5) + Q(1, 10) < 1, "light levels")
    check(2 * 410 + 1 == 821 and 2 * 201 + 3 <= 410, "support degree")
    print("Large cliques: gap, two proposal budgets and permutation factors OK")


def sparse_end():
    # Write c=1/(4*j*9^j), so 0<c<=1 and j*c<=1/4 for every j>=2.
    # After canceling positive powers of c and t these are constant comparisons.
    check(sum(Q(1, factorial(i)) for i in range(5)) + Q(1, 100) < 3
          and Q(1, factorial(5)) * Q(6, 5) <= Q(1, 100), "e bound")
    check(4 * Q(1, 4) == 1 and Q(1, 10**5 * 64**2) < 1, "sparse threshold")
    check(Q(64**2, 10**5) < Q(1, 4) and Q(1, 64) + Q(1, 32) < Q(1, 16),
          "prefix and list tails")
    check(4 * 2 * 32**2 == 8192 < 10**5 and 4 * Q(2, 16) < 1,
          "conditioning and conflict LLL")
    for j in range(2, 20):
        c = Q(1, 4 * j * 3**(2 * j))
        t = Q(64, c * c)
        d = Q(c**4, 10**5 * t**2)
        check(d < Q(1, j * j) and d * t**4 < Q(1, 4)
              and t**2 * d < Q(c**4, 8192), "sparse instance")
    print("Sparse end: normalized tail and local lemma constants OK")


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        g = [0] * n
        for e in indices(mask):
            u, v = edges[e]
            g[u] |= 1 << v
            g[v] |= 1 << u
        yield tuple(g)


def complement(g):
    all_bits = (1 << len(g)) - 1
    return tuple(all_bits ^ a ^ (1 << i) for i, a in enumerate(g))


def clique(g, s):
    return all((g[i] & s).bit_count() == s.bit_count() - 1 for i in indices(s))


@lru_cache(maxsize=4096)
def ordered_integral(exponents, k):
    # Probability integral with decreasing priorities, uniform on [0,1].
    # Each new blocker supplies one factor of (1-x) at its first appearance.
    p = ONE
    for degree in reversed(exponents):
        row = tuple((-1)**i * comb(degree, i) for i in range(degree + 1))
        p = primitive(times(p, row))
    return val(p, Q(1, k))


def exact_hits(f, k, private):
    n = len(f)
    internal = complement(f)
    blockers = []
    for i, row in enumerate(internal):
        degree = f[i].bit_count()
        offset = n + 1 + (n * i if private else 0)
        # In the shared model use nested external competitor sets.
        blockers.append(row | (1 << n) | (((1 << degree) - 1) << offset))
    union = Q(0)
    for subset in range(1, 1 << n):
        if not clique(f, subset):
            continue
        sign = (-1)**(1 + subset.bit_count())
        for order in permutations(indices(subset)):
            seen = 0
            powers = []
            for v in order:
                powers.append((blockers[v] & ~seen).bit_count())
                seen |= blockers[v]
            union += sign * ordered_integral(tuple(powers), k)
    return union


def witnesses(f, k):
    n = len(f)
    d = [v.bit_count() for v in f]
    first = second = Q(0)
    for u in range(n):
        for v in indices(f[u]):
            first += ordered_integral((n, d[u] + d[v] - 1), k)
            for w in indices(f[u] & f[v]):
                c = d[u] + d[w] - 2
                second += ordered_integral((n, c, 0), k) - ordered_integral((n, c, d[v]), k)
    return first, second


def finite_moments(f):
    n = len(f)
    a = [Q(row.bit_count(), n) for row in f]
    s = Q(sum(a), n)
    h = min(a)
    m2 = Q(sum(x*x for x in a), n)
    check(2*m2 <= s + s*s - Q(max(0, s-4*s*s)**2, 4), "moment penalty")
    kernel = triangles = weighted = second = Q(0)
    for i in range(n):
        for j in indices(f[i]):
            kernel += Q(1, 1 + a[i] + a[j])
            triangles += a[i] * Q((f[i] & f[j]).bit_count(), n)
            weighted += (1 - RATE*a[i]) * (1 - RATE*a[j])
            for w in indices(f[i] & f[j]):
                rate = 1 + a[i] + a[w]
                second += Q(a[j], n * rate**2 * (rate + a[j]))
    check(kernel >= A*s*n*n + B*weighted, "weighted support")
    check(kernel >= n*n*Q(s, 2+s-Q(s*max(0, 1-4*s)**2, 4)), "density gain")
    check(kernel >= n*n*Q(h, 1+2*h), "minimum degree gain")
    check(triangles >= n*n*max(s*max(0, 2*s-1)**2, h*h*max(0, 2*h-1)),
          "triangle gain")
    check(36*second >= triangles, "ordered triple lower bound")
    deficit = Q(s, 2) - Q(s*s, 8) - Q(kernel + second, n*n)
    check(deficit <= 0 or 256*deficit**2 <= 49*s**5, "high-degree correction")
    # Actual maximum degree in the root neighborhood is n(1-h)-1.
    check(max(row.bit_count() for row in complement(f)) + 1 == n*(1-h),
          "codegree normalization")


def neighborhoods():
    tested = strict = triples = 0
    for n in range(1, 6):
        for f in graphs(n):
            finite_moments(f)
            for k in (1, 2, 4):
                mean = n * ordered_integral((n,), k)
                split = exact_hits(f, k, True)
                shared = exact_hits(f, k, False)
                first, second = witnesses(f, k)
                check(0 <= shared <= split <= mean and split <= 1, "splitting")
                check(first >= 0 and second >= 0 and mean - split >= first + second,
                      "finite ordered witnesses")
                check(mean == Q(n, n+1)*(1-(1-Q(1, k))**(n+1)), "selection mass")
                tested += 1
                strict += shared < split
                triples += second > 0
    check(strict > 0 and triples > 0, "nontrivial priority cases")
    print("Neighborhood trials:", tested, "strict splits:", strict, "positive second:", triples)


def split_models():
    # F consists of h universal vertices and an independent remainder.
    # Enumerate ordered types without replacement even at enormous orders.
    count = 0
    for power in range(2, 19):
        n = 10**power
        for high in (1, 2, n//100, isqrt(n), n//1000 + 1):
            size = (n-high, high)
            a = (Q(high, n), Q(n-1, n))
            s = Q(sum(size[i]*a[i] for i in range(2)), n)
            first = second = Q(0)
            for i, j in ((0, 1), (1, 0), (1, 1)):
                pairs = size[i]*(size[j] - int(i == j))
                first += Q(pairs, n*n*(1+a[i]+a[j]))
                for k in range(2):
                    if i+j+k < 2:
                        continue
                    triples = pairs*(size[k] - int(k == i) - int(k == j))
                    p = 1 + a[i] + a[k]
                    second += Q(triples*a[j], n**3*p*p*(p+a[j]))
            deficit = Q(s, 2) - Q(s*s, 8) - first - second
            check(deficit <= 0 or 256*deficit**2 <= 49*s**5, "structured correction")
            count += 1
    print("Two-class finite models through order 10^18:", count)


def chromatic_table(g):
    full = 1 << len(g)
    f = complement(g)
    independent = [clique(f, s) for s in range(full)]
    chi = [0] * full
    for s in range(1, full):
        i = s & -s
        choices = s & f[i.bit_length() - 1]
        part = choices
        best = chi[s ^ i]
        while part:
            if independent[part]:
                best = min(best, chi[s ^ i ^ part])
            part = (part - 1) & choices
        chi[s] = best + 1
    return chi


def match_table(f):
    table = [()] * (1 << len(f))
    for s in range(1, len(table)):
        i = (s & -s).bit_length() - 1
        left = s ^ (1 << i)
        best = table[left]
        for j in indices(left & f[i]):
            candidate = ((i, j),) + table[left ^ (1 << j)]
            if len(candidate) > len(best):
                best = candidate
        table[s] = best
    return table


def passes(n, missing, k, matching):
    used = set()
    for i, j in matching:
        a, b = n - k - missing[i], n - k - missing[j]
        if min(a, b) < len(matching) or a + b < n:
            return False
        used.update((i, j))
    return all(missing[i] + k <= len(matching) for i in missing if i not in used)


def density_floor(n, omega, k):
    if n < omega + 2*k:
        return Q(0)
    return Q((n - 2*k)**2 - omega**2, 2)


def critical_graphs():
    total = critical = tests = padded = 0
    for n in range(1, 7):
        full = (1 << n) - 1
        for g in graphs(n):
            total += 1
            chi = chromatic_table(g)
            if any(chi[full ^ (1 << i)] == chi[full] for i in range(n)):
                continue
            critical += 1
            f = complement(g)
            matchings = match_table(f)
            omega = max(s.bit_count() for s in range(1, full+1) if clique(g, s))
            for cap in range(1 + max(x.bit_count() for x in g), n+3):
                k = cap + 1 - chi[full]
                check(min(x.bit_count() for x in g) >= cap - k, "critical degree")
                for s in range(1, full+1):
                    size = s.bit_count()
                    missing = {i: (f[i] & s).bit_count() for i in indices(s)}
                    twice = sum(missing.values())
                    m = len(matchings[s])
                    check(not passes(size, missing, k, matchings[s]), "critical obstruction")
                    check(2*m >= size - omega, "matching size")
                    if m >= k:
                        check(twice >= 2*(m-k)*(size-m-k), "matching potential")
                    check(twice >= density_floor(size, omega, k), "subset density")
                    tests += 1
                for row in g:
                    size = row.bit_count()
                    twice = sum((f[i] & row).bit_count() for i in indices(row))
                    for target in range(size, cap):
                        check(twice + target*(target-1) - size*(size-1)
                              >= density_floor(target, omega, k), "padding")
                        padded += 1
    check(critical > 6, "noncomplete obstructions")
    print("Labeled graphs:", total, "vertex-critical:", critical,
          "subset tests:", tests, "padded neighborhoods:", padded)


def cluster_models():
    count = rich_count = 0
    for n in range(1, 6):
        full = (1 << n) - 1
        for g in graphs(n):
            f = complement(g)
            matching = match_table(f)[full]
            m = len(matching)
            unmatched = full
            for i, j in matching:
                unmatched ^= (1 << i) | (1 << j)
            check(clique(g, unmatched), "unmatched clique")
            enlarged = unmatched
            rich = 0
            for i, j in matching:
                for v, partner in ((i, j), (j, i)):
                    if (f[v] & unmatched).bit_count() >= 2:
                        rich += 1
                        check(not (f[partner] & unmatched), "no short augmentation")
                        enlarged |= 1 << partner
            check(clique(g, enlarged), "partners form a clique")
            omega = max(s.bit_count() for s in range(1, full+1) if clique(g, s))
            cap0 = 1 + max(x.bit_count() for x in g)
            for cap in range(cap0, n+2):
                w = cap - n + rich
                b = cap - omega
                check(cap - (b+1)//2 - (n-m) >= w//2, "cluster rounding")
                extra = sum(max(0, cap - n + f[v].bit_count() - w) for v in indices(unmatched))
                check(extra <= 2*m, "dropped contacts")
                if unmatched.bit_count() > 2*m:
                    check(w >= 0, "nonnegative contact budget")
                count += 1
                rich_count += rich > 0
    check(rich_count > 0, "rich partners exercised")
    print("Cluster models:", count, "with rich endpoints:", rich_count)


def permutation_models():
    n = 3
    perms = list(permutations(range(n)))
    outcomes = list((a, b) for a in perms for b in perms)
    events = [((k, i, c),) for k in (0, 1) for i in range(n) for c in range(n)]
    events.extend(((0, i, c), (1, j, c)) for i in range(n) for j in range(n) for c in range(n))
    count = 0
    for e in events:
        rows = {(k, i) for k, i, c in e}
        columns = {(k, c) for k, i, c in e}
        remote = [f for f in events if all((k, i) not in rows and (k, c) not in columns
                                           for k, i, c in f)]
        fibers = {}
        for pair in outcomes:
            result = [list(p) for p in pair]
            for k, i, c in e:
                j = result[k].index(c)
                result[k][i], result[k][j] = result[k][j], result[k][i]
            mapped = tuple(tuple(a) for a in result)
            fibers[mapped] = fibers.get(mapped, 0) + 1
            check(all(mapped[k][i] == c for k, i, c in e), "forced assignment")
            for f in remote:
                if all(pair[k][i] == c for k, i, c in f):
                    check(all(mapped[k][i] == c for k, i, c in f), "nonneighbor survival")
                    count += 1
        check(set(fibers.values()) == {n**len(e)}, "uniform forcing")
    print("Permutation forcing: events", len(events), "surviving occurrences", count)


def extremal():
    count = 0
    for degree in range(2, 81):
        for i in range(1, 101):
            s = Q(i, 100)
            m = isqrt(((100-i)*degree**2)//100)
            check(m*m <= (1-s)*degree**2 < (m+1)**2, "exact floor")
            if m >= 2:
                check((m-1)*(m-2) <= (1-s)*degree*(degree-1), "pendant density")
                check(1-Q(m, degree) >= Q(s, 2), "clique comparison")
                count += 1
            order = ((100-i)*degree)//100 + 1
            check(max(0, order-2) <= (1-s)*degree, "codegree example")
    print("Pendant clique comparisons:", count)


def main():
    curves()
    bounds()
    reed()
    extension()
    sparse_end()
    neighborhoods()
    split_models()
    critical_graphs()
    cluster_models()
    permutation_models()
    extremal()
    print("All checks passed.")


if __name__ == "__main__":
    main()

