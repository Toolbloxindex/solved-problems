"""Exact certificates for PROOF.md, including finite models of the identities.

All checks run in both Python modes. Continuous arguments are in the proof.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt
from pathlib import Path


def check(ok, name):
    if not ok:
        raise RuntimeError(name)


def quotient(a, b):
    q, remainder = divmod(a, b)
    check(remainder == 0, "integer quotient")
    return q


def syntax():
    source = Path(__file__).read_text(encoding="utf-8")
    check(chr(47) not in source, "slash")
    for node in ast.walk(ast.parse(source)):
        check(not isinstance(node, (ast.Div, ast.Assert)), "forbidden node")
        if isinstance(node, ast.Constant):
            check(type(node.value) in (str, int, bool, type(None)), "exact constants")
    proof = Path(__file__).with_name("PROOF.md")
    if proof.is_file():
        doc = proof.read_text(encoding="utf-8")
        check(chr(8212) not in doc and "-" * 3 not in doc, "proof rules")
        for a, b in ("()", "[]"):
            check(doc.count(chr(92) + a) == doc.count(chr(92) + b), "math delimiters")
        for j in range(1, 28):
            check(doc.count(chr(92) + "tag{" + str(j) + "}") == 1, "equation number")


# Polynomials in nonnegative indeterminates. A string of sorted letters is a monomial.
class Poly(dict):
    def __init__(self, value):
        if isinstance(value, dict):
            super().__init__((k, v) for k, v in value.items() if v)
        elif isinstance(value, str):
            super().__init__({value: 1})
        else:
            super().__init__({"": value} if value else {})

    def __add__(self, other):
        result = Counter(self)
        result.update(Poly(other))
        return Poly(result)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) + (-self)

    def __mul__(self, other):
        terms = Counter()
        for a, x in self.items():
            for b, y in Poly(other).items():
                terms["".join(sorted(a + b))] += x * y
        return Poly(terms)

    __rmul__ = __mul__

    def __pow__(self, n):
        check(isinstance(n, int) and n >= 0, "natural power")
        r = Poly(1)
        for _ in range(n):
            r = r * self
        return r

    def nonnegative(self, reason):
        check(all(x >= 0 for x in self.values()), reason)


def lower_algebra():
    k, n, x, y, z, s, a, b, i, j = map(Poly, "knxyzsabij")
    k = 1 + k
    h = k**2 - k
    check(n + k**2 + k*h == n + k**3, "normalization")
    (k**4 - h*k**2).nonnegative("two-step excess")
    (k**4 - h*k).nonnegative("low heights")
    (4*k**4 - (4*k+h)*k).nonnegative("exceptional Haar set")
    # Edge densities after clearing Z and the two factors C.
    check(x*(x+h)*y*(y+h)*z == x*y*z*(x+h)*(y+h), "reversible density")
    check(x*y*(z+h)-x*y*z == x*y*h, "two-step majorant")
    # Threshold identity after adding the term with y and u interchanged.
    check((i-j)*(x-s)+(j-i)*(y-s) == j*(y-x)+i*(x-y), "threshold symmetrization")
    # For equal indicators the expression vanishes. For unequal ones only
    # the distance of the first variable from the threshold remains.
    for left, right in product((False, True), repeat=2):
        test = (left-right)*(s+x-s if left else s-x-s)
        test.nonnegative("threshold integrand")
    (2*((2*s+x)-s)-(2*s+x)).nonnegative("large event contribution")
    ((2*x+s)-x-x).nonnegative("small event contribution")
    check((x-y)**2 == x*x+y*y-2*x*y, "conditional variance")
    H = h+y
    (8*H+x-4*(H+h)).nonnegative("first split threshold")
    # B2 plus a slack is A2. The two reflected endpoints have unchanged difference.
    check((z-x)-(z-y) == y-x, "reflection")
    (2*(a+b+h)+s-2*(a+h)).nonnegative("complementary threshold")
    H = Poly("H")
    # In the small second split A2 and h are each at most H times one thirty-second.
    check(Q(1, 32)+Q(1, 32) == Q(1, 16) < Q(1, 8), "endpoint maximum")
    check(2*(H-16*(a+h)) == (H-32*a)+(H-32*h), "endpoint slack identity")
    check(H-8*(a+h) == H*Q(1, 2)+Q(1, 4)*((H-32*a)+(H-32*h)),
          "strict endpoint margin")
    # Order the three heights. Quantify every ordering, including ties.
    for values in product((1, 8, 9, 32, 33, 257, 2049), repeat=3):
        lo, mid, hi = sorted(values)
        cases = tuple(permutations(values))
        check((hi > 8*mid) == any(a <= c and b > 8*c for a, b, c in cases), "upper tail")
        check((mid > 32*lo) == any(a >= c and c > 32*b for a, b, c in cases), "lower tail")
    alpha, p, t = Q(1, 2**40), Q(1, 2**19), Q(1, 384)
    check(p > 2*alpha and (p-2*alpha)**2 >= 3*alpha, "first square")
    check(t > 33*alpha and (t-33*alpha)**2 >= 2*p+2*alpha, "second square")
    check(6*(p+t)+2*alpha < Q(1, 48), "tail sum")
    grid_step = Q(1, 2**16)
    check(8*32 == 256 == grid_step*2**24, "grid cover")
    check(grid_step*2*256 == Q(1, 128), "relative error")
    rho = Q(1, 48)+Q(1, 128)+2**24*alpha
    check(rho < Q(1, 32) and 8*rho+4*alpha < Q(1, 4), "one row")
    check(2*Q(1, 8) == Q(1, 4) and 4*Q(1, 8) == 1-2*Q(1, 4), "gap endpoints")
    check(1-Q(1, 4)-Q(1, 2) == Q(1, 4), "Haar contradiction")
    check((2*Q(1, 2048))**4 == alpha, "lower constant")
    print("Lower bound with symbolic identities, tail inequalities and grid constants passed")


def tv(p, q):
    return sum(abs(x-y) for x, y in zip(p, q))*Q(1, 2)


def kernel(q, k=None, count=None):
    # Finite Haar analogues, with zero weights allowed.
    m = len(q)
    ids = range(m)
    check(all(q[x] == q[-x] >= 0 for x in ids), "even profile")
    C = [Q(sum(q[y]*q[x-y] for y in ids), m) for x in ids]
    check(min(C) > 0, "row denominators")
    Z = Q(sum(q[x]*C[x] for x in ids), m)
    law = [Q(q[x]*C[x], m*Z) for x in ids]
    rows = [[Q(q[y]*q[x-y], m*C[x]) for y in ids] for x in ids]
    r = [[Q(Z*q[x-y], C[x]*C[y]) for y in ids] for x in ids]
    edge = [[law[x]*rows[x][y] for y in ids] for x in ids]
    check(sum(law) == 1 and all(sum(row) == 1 for row in rows), "unit laws")
    for x, y in product(ids, repeat=2):
        check(edge[x][y] == edge[y][x] == edge[x][x-y], "exchangeability")
        check(rows[x][y] == r[x][y]*law[y], "density")
        mu = rows[x]
        shift = [mu[(v-y+x) % m] for v in ids]
        check(tv(mu, shift) <= 2*tv(mu, rows[y]), "two reflections")
    two = [[sum(edge[x][y]*rows[y][u] for y in ids) for u in ids] for x in ids]
    d = sum(tv(a, b) for a, b in zip(edge, two))
    if k is not None:
        h = k*k-k
        check(all(C[x] == q[x]+h for x in ids), "idempotent convolution")
        check(Z == count+k**3, "Fourier energy")
        check(d*Z <= h*k*k, "path defect")
    tests = [Q(1, 64), Q(1, 2), Q(1), Q(2), Q(4)]
    total = [0]*len(tests)
    changed = [0]*len(tests)
    events = [[0, 0] for _ in tests]
    variation = 0
    pair_law = Counter()
    for x, y, u in product(ids, repeat=3):
        base = law[x]*edge[y][u]
        f, g = r[x][y], r[x][u]
        path = base*f
        check(path == law[y]*rows[y][x]*rows[y][u], "conditional draws")
        check(path == law[y]*rows[y][y-x]*rows[y][y-u], "reflected path")
        pair_law[x, u] += path
        variation += base*max(0, f-g)
        W, V = Q(q[y-x], C[y]), Q(q[u-x], C[u])
        check(W*g == V*f, "scaled ratio")
        for pos, t in enumerate(tests):
            val = base*((W > t)-(V > t))*(f-Q(Z*t, C[x]))
            check(val >= 0, "threshold sign")
            total[pos] += val
            if V > t:
                changed[pos] += base*(g-f)
            if W >= 2*t and V <= t:
                events[pos][0] += path
            if W <= t*Q(1, 2) and V > t:
                events[pos][1] += path
    check(all(pair_law[x, u] == two[x][u] for x, u in product(ids, repeat=2)), "endpoints")
    check(total == changed and max(total) <= d, "threshold expectation")
    check(all(a <= 2*d and b <= d for a, b in events), "threshold tails")
    check(variation == sum(edge[x][y]*tv(rows[x], rows[y])
                           for x, y in product(ids, repeat=2)), "row identity")


def finite_laws():
    # The character sum over a subgroup of order a equals a on its annihilator.
    for m in (6, 8, 9, 10, 12, 15, 16):
        for a in range(2, m):
            if m % a:
                continue
            for k in (a, a+1):
                kernel([k+m*(x == 0)-a*(x % a == 0) for x in range(m)], k, m-a)
    kernel([300, 1, 0, 2, 1, 2, 0, 1])
    kernel([1, 4000, 6, 2, 100, 100, 2, 6, 4000])
    print("Finite path laws with reversibility, thresholds, changes of measure and reflections passed")


def analytic_constants():
    # The Mellin integral after v -> inverse of 4v has factor 2^(z-1).
    z = Poly("z")
    check(2*(z*Q(1, 2))-1 == z-1, "Gaussian power")
    check(z*Q(1, 2)*2 == z, "gamma recursion")
    check(z-2+1 == z-1, "Mellin exponent")
    check(-(1-z*Q(1, 2))*2 == z-2, "Laplace substitution")
    # At b >= 1024, each affine numerator grows by at most (b+1) over b.
    b = 1024
    T = 2**b
    check((b+1)**4 < 2*b**4, "uniform dyadic induction")
    check(T >= 12*b and 8 <= T**3, "overlap")
    check(Q(8, 1)*(1+3*b)+5+3*b+4+24+8 <= 128*b <= T, "smoothing")
    check(6*(Q(4, 3)+1) <= 24, "Fejer error by integration")
    check(2*(2+3*b)+8 <= 64*b, "sampled mean")
    check(8*(4*T**6+16) <= T**9, "coefficient decay")
    check(32 <= T**2 and 2*T**3 <= T**8, "taper norm")
    # After scaling by the reciprocal cutoff, the two tails of L contribute
    # at most one unit. Translation in the label gives four plus two.
    check(2*Q(1, 2) == 1 and 2*2+2 == 6, "annulus integrals")
    check(8*Q(1, T**12) <= Q(1, T**9) and 128*b <= T, "normalization and variance")
    check(8*Q(1, T**12)*T <= Q(1, T**3), "overlap loss on a period")
    check(2*Q(1, 2)**2 < 1 and Q(7, 8)**4 > Q(1, 2), "geometric ratios")
    check(Q(7, 8)**2 > Q(3, 4), "partial coloring ratio")
    n = Poly("n")
    ((2*n+2)**2*(n+1)-(2*n+1)**2*(n+2)).nonnegative("central binomial induction")
    check((2+8)*8 <= 2**10, "block tails")
    d = 2**17
    L = 512*d
    check(13*d-L*Q(1, 4) <= -100, "mask loss")
    check(21*d-L*Q(1, 8) <= -200, "uniform truncation")
    B = 2**30
    check(1+12+6*L+6*d < B, "sparse support")
    check(Q(1, 6)*Q(1, 4) == Q(1, 24), "grid sign mass")
    check(Q(1, 24)**2 == Q(1, 576) <= Q(1, 4), "phase cancellation")
    check(2*575**576 < 576**576 and d >= 200*576, "random shifts")
    check(24-200 < -150, "joint grid choice")
    check(1+T**12*(1+T**50) <= T**100, "projection error")
    check(2*T**12 <= T**50, "range adjustment")
    check(2*T**12*T**8 <= T**30, "output decay")
    check(2+8*T**50 <= T**94, "variance adjustment")
    check(T**3+8 <= T**47 and T**4 <= b*T**50, "mean adjustment")
    print("Physical profile and compressed lift constant bounds passed")


def lift_algebra():
    # The geometric blocks telescope. Sign coefficients square to the geometric series.
    nmax = 128
    coeff = [Q(comb(2*n, n), 4**n) for n in range(nmax)]
    for n in range(nmax):
        check((n+1)*coeff[n]**2 <= 1, "binomial majorant")
        check(sum(coeff[j]*coeff[n-j] for j in range(n+1)) == 1, "sign series")
        if n:
            check(2*n*coeff[n] == (2*n-1)*coeff[n-1], "binomial recursion")
    for choice in range(1, 17):
        r = 1-Q(choice, 16)**2
        w = [1-r]+[r**(2**(j-1))-r**(2**j) for j in range(1, 8)]
        check(min(w) >= 0 and sum(w) == 1-r**128, "telescope")
        h = sum(sum(coeff[n]*r**n for n in range(2**(j-1), 2**j))
                for j in range(1, 8))
        check(1+h == sum(c*r**n for n, c in enumerate(coeff)), "scale cutoffs")
    u, v, t = map(Poly, "uvt")
    check((u+v)**2-(u**2+v**2+2*u*v*t) == 2*u*v*(1-t), "two phase loss")
    check((1+t)*Q(1, 2)+(t-1)*Q(1, 2) == t, "positive bit")
    check((1+t)*Q(1, 2)-(t-1)*Q(1, 2) == Poly(1), "negative bit")
    for i, j in product(range(10), repeat=2):
        check(2*(2**(i+1)+2**(j+1))+1 <= 2**(i+j+4), "coordinate degree")
    for l in range(1, 61):
        primes = [p for p in range(2, l+1) if l % p == 0 and
                  all(p % a != 0 for a in range(2, p))]
        for k, j in product(range(-6, 7), repeat=2):
            total = 0
            for mask in range(2**len(primes)):
                m = 1
                for pos, p in enumerate(primes):
                    if mask & (1 << pos):
                        m *= p
                if k % m == 0 and j % m == 0:
                    total += (-1)**mask.bit_count()
            check(total == (gcd(l, k, j) == 1), "primitive projection")
    print("Binary expansion, sign loss and primitive-mode projection passed")


def prime_constants():
    # The logarithmic estimates use M = 2^q. Check at q = 1024 and growth.
    q = 1024
    M = 2**q
    check(2**8 >= 4*(4+16) and 4+16+1 <= 2**16, "prime estimates")
    check(32*(q+1) <= M and q+2 < 2*(q+1), "uniform logarithmic bounds")
    check(16-1-3-1 > 2, "enough primes in interval")
    for n in range(3, 50):
        check(n+3*quotient(n+(n % 2), 2) <= 3*n, "prime product induction")
    check(M**2 >= 3*q and 16 < M**2, "private primes")
    check((6+5*M)*q <= M**2, "CRT size")
    check(2+20*q <= M, "number of relations")
    check(3+23*q <= M**2, "bit length of excluded factors")
    check(M**4 - 4*q > 3*M**2 and M**4 > 1+M**2, "unexcluded prime")
    check(M**12 > 4*M**2, "phase peakedness")
    check(M**4 > 10*q and M**6 >= 4*(M**4+7), "block scales")
    check(2**30 >= 100 and q+1 <= 2*q, "growth in log M")
    check(20 < 2**(3*100-11) and 10 < 2**69, "summed angle errors")
    # T^10 <= M^(1 over 10) and the coefficient product bound
    check(3+32*9 < 2**10 and 10*10 <= 2**30, "product norm margin")
    check(14 <= M**2 and 4+4 <= 10-2, "Poisson error from p greater than M^10")
    check(65+2 <= 2*34 and 34+1 <= 128, "depth constant")
    u = Q(1, 16)
    check((1-u)*(3-2*u*u)-u**3 >= 2, "mass lower")
    check(4+2*u*u+u**3 <= 5 and 2+u <= 4, "mass upper and variance")
    check(1-u >= Q(1, 2) and Q(5, 2)+u < 3, "rounded size")
    # Finite check of the integer prime estimate, including higher powers.
    y = 2**16
    sieve = bytearray([1])*(16*y+1)
    sieve[:2] = bytes(2)
    for i in range(2, isqrt(16*y)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes(len(sieve[i*i::i]))
    check(16*sum(sieve[y+1:]) >= y, "prime count")
    print("Prime supply, exclusion budget and norm inequalities passed")


def crt_fixture():
    modes = [(1, 0), (1, 1), (2, 1), (3, -1), (3, 1)]
    primes = [101, 103, 107, 109, 113]
    R = 1
    for p in primes:
        R *= p
    L = [0, 0]
    for (a, b), p in zip(modes, primes):
        part = quotient(R, p)
        e = part*pow(part, -1, p)
        L[0] += b*e
        L[1] -= a*e
    L = [v % R for v in L]
    L[0] += 7*R
    ns = [a*L[0]+b*L[1] for a, b in modes]
    check(min(ns) > 0 and len(set(ns)) == len(ns), "distinct positive frequencies")
    for i, p in enumerate(primes):
        check([n % p == 0 for n in ns] == [j == i for j in range(len(ns))], "private divisor")
    signed = [(0, 0)]+modes+[(-a, -b) for a, b in modes]
    ns = [a*L[0]+b*L[1] for a, b in signed]
    for i, j in product(range(len(ns)), repeat=2):
        check((ns[i]+ns[j] == 0) == all(a+b == 0 for a, b in zip(signed[i], signed[j])),
              "square mean survives projection")


def gauss_fixture(p):
    # A phase is its integer numerator modulo P times p-1. Equal residues
    # modulo the common period represent exactly equal roots of unity.
    P = p*p
    gen = next(g for g in range(2, p)
               if len({pow(g, j, p) for j in range(p-1)}) == p-1)
    logs = {pow(gen, j, p): j for j in range(p-1)}
    period = P*(p-1)
    units = [a for a in range(P) if a % p]
    for t in range(0, p-1, 2):
        chi = {a: (-(pow(a, p-1, P)-1)*(p-1)+P*t*logs[a % p]) % period for a in units}
        check(all(chi[a] == chi[P-a] for a in units), "even character")
        for a, b in product(units, repeat=2):
            check((chi[a]+chi[b]-chi[(a*b) % P]) % period == 0, "multiplication law")
        for n in range(1-p, p):
            tn = 0 if not n else (n*chi[n % P]-n*(p-1)) % period
            for k in range(P):
                surviving = []
                for a in range(1, p):
                    phases = [(n*chi[(a*(1+p*j)) % P]+k*a*(1+p*j)*(p-1)) % period
                              for j in range(p)]
                    if (n+k*a) % p:
                        # All p-th roots occur with a common phase factor.
                        check(len(set(phases)) == p and
                              all((v-phases[0])*p % period == 0 for v in phases), "zero inner sum")
                    else:
                        check(len(set(phases)) == 1, "constant inner sum")
                        surviving.append(phases[0])
                if k % p:
                    expected = [(tn-n*chi[k]) % period] if n else []
                    check(surviving == expected, "Gauss formula and unit rows")
                elif n:
                    check(not surviving, "nonunit vanishing")
                elif k:
                    check(sorted(surviving) == [j*p*(p-1) for j in range(1, p)], "negative row")
                else:
                    check(surviving == [0]*(p-1), "mass row")
    for a in range(1, p):
        # Even characters average to zero at a unless 2 log(a) = 0 modulo p-1.
        check((2*logs[a] % (p-1) == 0) == (a in (1, p-1)), "orthogonality")


def arithmetic():
    crt_fixture()
    for p in (3, 5, 7, 11):
        gauss_fixture(p)
    for H in range(1, 24):
        check(sum(comb(H, j)**2 for j in range(H+1)) == comb(2*H, H), "phase constant")
        check((2*H+1)*comb(2*H, H) >= 4**H, "phase average")
    print("CRT, exact roots of unity, prime-square sums and phase averaging passed")


def rounding():
    # The least possible Q is four. Multiply the entropy estimate by Q.
    check(8*Q(1, 4)**3+16*Q(1, 4)**30 <= Q(1, 4), "entropy")
    check(2*Q(1, 4)**32 <= 1, "geometric tail")
    j = Poly("j")+1
    (128*(j-Q(1, 2))**2-32*j).nonnegative("tail exponent")
    m, v = map(Poly, "mv")
    check(m*v*Q(1, 4)*Q(1, 4) == m*(v*Q(1, 16)), "entropy scale")
    check(3**4*Q(4, 3)**16 < 2**15, "Hamming ball")
    check(16*64 <= 2**12, "partial coloring sum")
    check((1-Q(7, 8))**2*64 == 1, "geometric derivative")
    check(Q(4, 3) < 2 and 4*Q(1, 2) > 1, "logarithm bounds")
    check((3-1)**2 > 2, "dyadic series")
    check(3*(2+3)*2**12 <= 2**17, "off-grid rounding factor")
    b = 1024
    check(2**36*(3+6*b) <= 2**b and 2*(3+6*b) >= 3+6*(b+1), "variance cost")
    for N in range(1, 50):
        def fejer(r, t):
            return max(0, 1-Q(abs(t), r))
        for r in (N, 2*N):
            mult = Counter(a-b for a in range(r) for b in range(r))
            for t in range(-2*N, 2*N+1):
                check(Q(mult[t], r) == fejer(r, t), "Fejer coefficients")
        mask = {t: 2*fejer(2*N, t)-fejer(N, t) for t in range(-2*N, 2*N+1)}
        check(all(mask[t] == 1 for t in range(-N, N+1)), "interpolation multiplier")
        check(len({t % (8*N) for t in mask}) == len(mask), "unaliased grid")
    for j in range(1, 10):
        for a in range(2**j+1):
            u = Q(a, 2**j)
            w = min(u, 1-u)
            check(u*(1-u) <= w <= 2*u*(1-u), "endpoint comparison")
            if a % 2:
                for t in (a-1, a+1):
                    check(0 <= t <= 2**j and t % 2 == 0, "dyadic move")
    print("Entropy, partial coloring, dyadic steps and interpolation passed")


def sidon():
    for k in range(2, 33):
        base = [2**i for i in range(k)]
        signed = [a-b for a, b in product(base, repeat=2)]
        counts = Counter(signed)
        check(counts[0] == k and len(counts) == k*(k-1)+1, "padding square")
        check(all(t == 0 or val == 1 for t, val in counts.items()), "Sidon property")
        alpha2 = [6*a+1 for a in base]
        square = Counter(u-v for u, v in product(alpha2+[-a for a in alpha2], repeat=2))
        freqs = [abs(a+sign*b) for a, b in combinations(alpha2, 2) for sign in (-1, 1)]
        check(len(set(freqs)) == k*(k-1) and min(freqs) > 0, "two-sided support")
        check(all(x % 2 == 0 and square[x] == square[-x] == 2 for x in freqs), "multiplicity")
        check(all(square[2*a] == square[-2*a] == 1 for a in alpha2), "diagonal correction")
        check(square[0] == 2*k and len(square) == 1+2*k+2*len(freqs), "complete expansion")
        fourth = Q(sum(v*v for v in square.values()), 16)
        check(fourth == Q(3*k*k, 4)-Q(3*k, 8), "fourth moment")
        check(fourth-Q(k, 8) == Q(k, 2)**2+Q(len(freqs), 2), "criterion")
        check(Q(k, 2)**2 > Q(len(freqs), 4), "half barrier of mean")
    combined = set()
    for m in range(1, 129):
        k = 1
        while comb(k+1, 2) <= m:
            k += 1
        block = {2**j-2**i for i, j in combinations(range(k), 2)}
        extra = m-len(block)
        check(0 <= extra < k and (Q(k, 2)+extra)**2 <= 16*m, "padding cost")
        i = 1
        while len(block) < m:
            block.add(i)
            i += 1
        scale = max(combined, default=0)+1
        enlarged = {scale*z for z in block}
        check(min(enlarged) >= scale and len(enlarged) == m, "cardinality")
        check(combined.isdisjoint(enlarged), "frequency disjointness")
        combined.update(enlarged)
    print("Sidon squares, moments, padding and disjoint dilation passed")


def other_templates():
    # Vector Cauchy has the same two-term slack for each real component.
    x, y, z, t = map(Poly, "xyzt")
    check(2*(x*x+y*y)-(x+y)**2 == (x-y)**2, "two representations")
    check((x*x+y*y)*(z*z+t*t)-(x*z+y*t)**2 == (x*t-y*z)**2, "Cauchy slack")
    check((x+y+z)**2-x*x-y*y-z*z == 2*(x*y+y*z+z*x), "off-diagonal sum")
    check((x+y)*(z+t) == x*z+x*t+y*z+y*t, "product coefficients")
    # Newton recursion at signs with power sums d,k,d,k, multiplied by factorials.
    d, k = map(Poly, "dk")
    f2 = d*d-k
    f3 = d*f2-2*k*d+2*d
    f4 = d*f3-3*k*f2+6*d*d-6*k
    check(f4 == d**4-(6*k-8)*d**2+3*k**2-6*k, "quartic formula")
    check(8*(9-6*3+3) == -2*24, "quartic leading coefficient")
    for K in range(4, 15):
        B = 2*K**5
        digits = [B**i for i in range(K)]
        check(all(z > 2*sum(digits[:i]) for i, z in enumerate(digits)), "signed uniqueness")
        freq = {abs(sum(a*b for a, b in zip(terms, signs)))
                for terms in combinations(digits, 4)
                for signs in product((-1, 1), repeat=4)}
        check(0 not in freq and len(freq) == 8*comb(K, 4), "four-term support")
        D = min(range(K % 2, K+1, 2), key=lambda x: abs(x*x-3*K))
        check((D-1)**2 <= 3*K <= (D+1)**2, "nearest sign sum")
        signs = [1]*quotient(D+K, 2)+[-1]*quotient(K-D, 2)
        e4 = sum(a*b*c*d for a, b, c, d in combinations(signs, 4))
        check(24*e4 == D**4-(6*K-8)*D**2+3*K*K-6*K, "signed symmetric value")
        phase = sum(Q(1-s, 4*z) for s, z in zip(signs, digits))
        for s, z in zip(signs, digits):
            check((z*phase-Q(1-s, 4)) % 1 <= Q(1, 2*(B-1)), "digit tail")
    print("Weighted, product and fourth-order templates passed")


def cardinality():
    # All comparisons involving huge powers are on exponents or on ratios.
    pmin, pmax = Q(1, 64), Q(16, 64)
    check(pmin**2*Q(1, 2) == Q(1, 8192) and 3*pmax**2 == Q(3, 16), "block fraction")
    check(pmax*128 == 32 and pmax**2 <= 1, "block cost and support")
    check(1-Q(1, 8192) <= (1-Q(1, 16384))**2, "geometric remainder")
    check(32*16384 == 2**19 and 33*16384+2**18 <= 2**20, "padding budget")
    check(3*(1+Q(3, 2)) <= 8 and 2 <= Q(3, 2)**2, "padding leading factor")
    b, B = 1024, 2**30
    check(6*B*4 <= 2**35, "log saving")
    check(2*(2**20*b)**4 <= 2**b and (b+1)**4 <= 2*b**4, "uniform saving")
    check(6*b*B == 6144*B and b == 2*(482+20+10), "finite specification")
    check(2**20*b == 2**30 and 482 > 480, "finite ratio")
    # D = m T^4. Clearing the square in the grid error needs 1 <= b^2 m^3 T^7.
    check(b*b >= 1 and 8-1 == 7, "Chebyshev grid margin")
    print("All-cardinality bounds and integer exponents of the large witness passed")


def witness():
    S = (1, 2, 4, 6, 7, 8)
    check(min(S) > 0 and len(set(S)) == 6, "six positive frequencies")
    n, m = max(S), 256
    rows = [[1]+[0]*n, [0, 1]+[0]*(n-1)]
    for _ in range(2, n+1):
        rows.append([2*x-y for x, y in zip([0]+rows[-1], rows[-2])])
    poly = [sum(rows[a][i] for a in S) for i in range(n+1)]
    check(poly == [0, -6, -20, 56, 120, -112, -224, 64, 128], "Chebyshev recursion")
    least = None
    for j in range(-m, m):
        # Polynomial after the affine substitution, scaled by m^n.
        c = [sum(poly[k]*comb(k, i)*j**(k-i)*m**(n-k) for k in range(i, n+1))
             for i in range(n+1)]
        bern = [sum(Q(c[i]*comb(r, i), comb(n, i)) for i in range(r+1))
                for r in range(n+1)]
        for i in range(n+1):
            recovered = sum(bern[r]*comb(n, r)*comb(n-r, i-r)*(-1)**(i-r) for r in range(i+1))
            check(recovered == c[i], "Bernstein conversion")
        candidate = min((Q(v, m**n), j, r) for r, v in enumerate(bern))
        if least is None or candidate < least:
            least = candidate
    check(least == (Q(-50187598112146203, 31525197391593472), 226, 3), "minimum coefficient")
    check(least[0] > -Q(199, 125) and Q(199, 125)**2 < 6*Q(13, 20)**2, "finite depth")
    print("Small witness with 4608 Bernstein coefficients and all inverse conversions passed")


def main():
    syntax()
    lower_algebra()
    finite_laws()
    analytic_constants()
    lift_algebra()
    prime_constants()
    arithmetic()
    rounding()
    sidon()
    other_templates()
    cardinality()
    witness()
    print("Exact arithmetic and finite checks passed. See PROOF.md for the analysis.")


if __name__ == "__main__":
    main()
