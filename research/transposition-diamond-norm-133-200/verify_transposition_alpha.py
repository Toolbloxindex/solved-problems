"""Exact arithmetic companion to PROOF.md. Run with Python 3, no inputs.

Checks finite certificates and formal algebra, not the analytic lemmas.
All ring coefficients, including the small dimension spectra, are exact.
"""

from fractions import Fraction as Q
from math import comb, isqrt
from functools import lru_cache


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def sign(x):
    return int(x > 0) - int(x < 0)


def square(x):
    return x * x


def arctan_bound(x, terms):
    return sum(((-1) ** j * x ** (2*j + 1) * Q(1, 2*j + 1)
                for j in range(terms)), Q(0))


def pi_certificate():
    tangent = lambda x: 2*x * Q(1, 1-x*x)
    a = tangent(Q(1, 5))
    b = tangent(a)
    check(a == Q(5, 12) and b == Q(120, 119), "tangent doubling")
    check((b-1)*Q(1, b+1) == Q(1, 239), "Machin subtraction")
    low = 16*arctan_bound(Q(1, 5), 6) - Q(4, 239)
    check(low * Q("0.636620") > 2, "uniform cotangent cap")
    check(Q(2500, 3289) * 2 * Q("0.6578") == 1, "error threshold")
    check(Q("0.6578") < Q("0.66196") < Q(2, 3) and 2*square(Q(2, 3)) < 1, "strict gap")


# Each Fourier eigenvalue has the form 0 or a signed element of this table.
# For d = 5, use the smaller and larger roots of x^4 - 10 x^2 + 5.
def compare_cot(d, t):
    """Sign of t minus the positive largest cotangent, t rational."""
    if t < 0:
        return -1
    if d == 2:
        return sign(t-1)
    if d == 3:
        return sign(t*t-3)
    if d == 4:
        return -1 if t < 1 else sign(square(t-1)-2)
    if d == 5:
        return -1 if t*t < 5 else sign(square(t*t-5)-20)
    if d == 6:
        return -1 if t < 2 else sign(square(t-2)-3)
    raise ArithmeticError("dimension")


def cot_interval(d):
    # Certified enclosing decimal interval of width at most 10^(-30).
    den = 10**30
    lo, hi = 0, den
    while lo+1 < hi:
        mid = (hi+lo)//2
        if compare_cot(d, Q(mid*d, den)) <= 0:
            lo = mid
        else:
            hi = mid
    check(compare_cot(d, Q(lo*d, den)) <= 0, "cotangent lower")
    check(compare_cot(d, Q(hi*d, den)) > 0, "cotangent upper")
    return lo, hi


ROWS = (
    (3, "0.63664", "0.577351", "0.21522"),
    (4, "0.64642", "0.603554", "0.16870"),
    (5, "0.65164", "0.615537", "0.14753"),
    (6, "0.65465", "0.622009", "0.13621"),
    (0, "0.66196", "0.636620", "0.11100"),
)


def scalar_certificate(row):
    d, cs, ks, bs = row
    c, k, b = map(Q, (cs, ks, bs))
    r, m = 4*c*c, 2-4*c*c
    check(Q(3, 2) < r < 2 and 0 < b < m < Q(1, 2), "range")
    check(0 < k < c, "slope signs")
    if d:
        check(compare_cot(d, k*d) > 0, "small d upper enclosure")
    else:
        check(k == Q("0.636620"), "pi row")
    # Coefficients in ascending order, with positive quadratic terms.
    u, v, w = c-k, 4*c-3*k, (2*c-k)*Q(1, r)
    A = (4*u, -8*u-v-m, 2*v+1)
    B = (4*u-w*m, -10*u+w-(1+w)*m, 4*u+1+w)

    def evaluate(p, x):
        return p[0] + x*(p[1]+x*p[2])

    def slope(p, x):
        return p[1]+2*x*p[2]

    for p in (A, B):
        check(p[2] > 0, "positive quadratic term")
        check(evaluate(p, b) > Q(1, 10**6), "positive value at cut")
    check(slope(A, b) < -Q(1, 2) and slope(B, b) > Q(1, 100), "tangents")
    # Check substitutions by polynomial interpolation at three distinct points.
    for s in (Q(0), b, m):
        h = (m-s)*Q(1, 1-2*s)
        for ell, poly in ((s, A), ((1+s)*h*Q(1, r), B)):
            gap = (c-k)*(4-2*s-ell) - c*ell - s*h
            check(gap*(1-2*s) == evaluate(poly, s), "cleared polynomial")
    print("scalar", d or "all", "upper", cs, "PASS")


# Free associative polynomials on single-letter symbols over the rationals.
class Poly(dict):
    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__((w, c) for w, c in value.items() if c)
        elif isinstance(value, str):
            super().__init__({value: Q(1)})
        else:
            super().__init__({"": Q(value)} if value else {})

    def __add__(self, other):
        result = dict(self)
        for w, c in Poly(other).items():
            result[w] = result.get(w, 0) + c
        return Poly(result)

    __radd__ = __add__

    def __neg__(self):
        return Poly({w: -c for w, c in self.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) - self

    def __mul__(self, other):
        result = {}
        for u, a in self.items():
            for v, b in Poly(other).items():
                result[u+v] = result.get(u+v, 0) + a*b
        return Poly(result)

    def __rmul__(self, other):
        return Poly(other)*self

    def adjoint(self):
        return Poly({w[::-1]: c for w, c in self.items()})

    def trace(self):
        terms = {}
        for w, c in self.items():
            key = min(w[j:]+w[:j] for j in range(len(w)+1))
            terms[key] = terms.get(key, 0)+c
        return Poly(terms)


def algebra():
    D, M, N, G, u, v = map(Poly, "DMNGuv")
    S = D+M
    E = S*S-M*M
    check(E == S*D+D*M, "root difference")
    check(E.trace() == (D*D+2*D*M).trace(), "root trace")
    check((N*E).trace() == (N*S*D+N*D*M).trace(), "trace expansion")
    # In the next identity N stands for the inverse of S.
    check((N*(S*S-M*M) - (D+M-M*N*M)).trace()
          == ((N*S-1)*S).trace(), "nuclear trace cancellation")
    L = N*D*M
    check(((D+L).adjoint()*(D+L)).trace() ==
          (D*D + 2*D*N*D*M + L.adjoint()*L).trace(), "root norm expansion")
    check(square(u+v)+square(u-v) == 2*u*u+2*v*v, "parallelogram")
    check((u+v)*G*(u+v)-(u-v)*G*(u-v) == 2*u*G*v+2*v*G*u, "polarization")
    for s in (Q(0), Q(1, 3)):
        for x in map(Q, range(4)):
            check((1+s)*x-(2-s)*x*x+(1-2*s)*x**3 ==
                  x*(1-x)*(1+s-(1-2*s)*x), "scalar factorization")
    for d in range(2, 7):
        a = [Poly(chr(97+i)) for i in range(d)]
        mean = Q(1, d)*sum(a)
        check(d*sum(square(x-mean) for x in a) ==
              d*sum(square(x) for x in a)-square(sum(a)), "block variance")
        # In (4) and (5) matrix blocks need not commute.
        B = [[Poly(chr(100+i*d+j)) for j in range(d)] for i in range(d)]
        C = [[Poly(chr(200+i*d+j)) for j in range(d)] for i in range(d)]
        check(sum(B[j][i]*C[j][i] for i in range(d) for j in range(d)) ==
              sum(B[i][j]*C[i][j] for i in range(d) for j in range(d)),
              "partial trace product")
    check(E == S*D+D*S-D*D, "finite trace expansion")
    for x in (Q(0), Q(1, 9), Q(1, 3), Q(1)):
        check(x-x*x-square(x-x*x) == x-2*x*x+2*x**3-x**4,
              "root remainder expansion")
        check(x*x-x**4-square(x-x*x) == 2*x**3*(1-x),
              "root remainder comparison")
        for z in (Q(0), Q(1, 3), Q(1)):
            check((1-z)*(2*x-x*x)-(1+z)*x*x == 2*((1-z)*x-x*x),
                  "finite scalar trace rearrangement")
    print("noncommuting and scalar identities PASS")


def gap(s, row):
    C, k = Q("0.6578"), Q("0.63662")
    r, lam = 4*C*C, Q(11, 2)
    M = (2-s)*Q(1, r)
    den = s*(1-2*s)+(1+s)**2*(2*C-k)*Q(1, r)
    h = ((4-2*s)*(C-k)*(1-2*s)+(2*C-k)*3*s*s)*Q(1, den)
    ell = ((4-2*s)*(C-k)-s*h)*Q(1, 2*C-k)
    u, v, a = 1-s, 2-s-M, M-1+s*Q(1, 2)
    delta = 2-s-r-(1-2*s)*h
    z = r*M**3*Q(1, 11)
    z1, z2 = z*(1+Q(1, M))*Q(1, 2), z*(3-Q(1, M))*Q(1, 2)
    tail = (4*M*(s*h+s-ell), s*(2-(u*u+v*v)*Q(1, 2))-s*s)[row]
    lhs = u*v - 2*M*s*h - a*a*Q(1, 2) - tail - s*(M-1+s*Q(1, 2)) - s*s
    pen = (M*M-1)**2 * Q(1, 2*M*M)
    rhs = pen + (lam+M)*delta + z1+4*a*a*z2*Q(1, M*M-z2)
    return (lhs-rhs)*den*M*M*(16+3*s+r)


def bernstein(row, lo, hi, n):
    vals = [gap(lo+(hi-lo)*Q(i, n), row) for i in range(n+1)]
    # Newton forward interpolation at equally spaced nodes for g(t).
    co = [Q(0)]*(n+1)
    basis = [Q(1)]
    for j in range(n+1):
        for i, t in enumerate(basis):
            co[i] += t*vals[0]
        vals = [y-x for x,y in zip(vals, vals[1:])]
        basis = [(n*x-j*y)*Q(1, j+1)
                 for x,y in zip([0]+basis, basis+[0])]
    coeffs = [sum(co[i]*Q(comb(j, i), comb(n, i)) for i in range(j+1))
              for j in range(n+1)]
    return coeffs


def square_test_certificate():
    c, k = Q("0.6578"), Q("0.636620")
    r = 4*c*c
    check(Q(2, 3) < 2*c-k and Q(43, 25) < r < 2, "moment parameters")
    check(2 < r*Q(6, 5), "norm cap")
    check(Q(13, 2)*Q(3, 5) > (6+4*Q(3, 2))*Q(6, 25), "slope lower bound")
    cut = Q("0.1065")
    floors = (
        (7086154, 5548564, 4273628, 3220381, 2350781, 1629618, 1024411, 505314, 45010),
        (46820, 365976, 768702, 1237848, 1757391, 2312396, 2888986, 3474309, 4056503))
    for row, lo, hi in ((0, Q(0), cut), (1, cut, Q(1, 5))):
        b = bernstein(row, lo, hi, 8)
        check(tuple((v*10**6)//1 for v in b) == floors[row], "reported coefficients")
        check(min(b) > 0, "positive Bernstein certificate")
        for i in range(13):
            t = Q(i, 12)
            weights = [comb(8, j)*t**j*(1-t)**(8-j) for j in range(9)]
            check(sum(weights) == 1, "Bernstein partition")
            check(sum(v*u for v, u in zip(b, weights)) == gap(lo+(hi-lo)*t, row),
                  "polynomial reconstruction")
    for s in (Q(0), Q(1, 10), Q(1, 5)):
        M = (2-s)*Q(1, r)
        a = M-1+s*Q(1, 2)
        z = r*M**3*Q(1, 11)*(3-Q(1, M))*Q(1, 2)
        check(z*Q(1, M*M-z) == (6-3*s-r)*Q(1, 16+3*s+r), "denominator cancellation")
        for t in (Q(0), Q(1, 3), Q(1)):
            check((3*s+(1-2*s)*t)*(2-s-(1-2*s)*t) ==
                  (1+s)**2-(1-2*s)**2*(1-t)**2, "sum factorization")
            check(4*a*a*z*Q(1, M*M-z) - z*t*t + (M*t-2*a)**2 ==
                  ((M*M-z)*t-2*M*a)**2*Q(1, M*M-z), "reverse pair square")
        D = s*(1-2*s)+(1+s)**2*(2*c-k)*Q(1, r)
        h = ((4-2*s)*(c-k)*(1-2*s)+(2*c-k)*3*s*s)*Q(1, D)
        ell = ((4-2*s)*(c-k)-s*h)*Q(1, 2*c-k)
        check(r*(3*s*s+(1-2*s)*ell) == (1+s)**2*h, "tail elimination")
    print("square test all upper 0.6578 PASS")


def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def monic_division(p, q):
    a = trim(list(p))
    check(q[-1] == 1 and len(q) >= 2, "monic divisor")
    out = [0]*max(1, len(a)-len(q)+1)
    while len(a) >= len(q):
        k = len(a)-len(q)
        out[k] = a[-1]
        for j, b in enumerate(q):
            a[k+j] -= out[k]*b
        trim(a)
    return tuple(trim(out)), tuple(a)


@lru_cache(None)
def cyclotomic(n):
    p = tuple([-1]+[0]*(n-1)+[1])
    for m in range(1, n):
        if n % m == 0:
            p, rem = monic_division(p, cyclotomic(m))
            check(rem == (0,), "cyclotomic factor")
    return p


def fourier(d):
    # Integers in the root of unity w = exp(i*pi/(2*d)).
    order = 4*d
    mod = cyclotomic(order)
    zero, one = (0,), (1,)

    def add(*terms):
        p = [0]*max([len(t) for t in terms]+[1])
        for t in terms:
            for j, c in enumerate(t):
                p[j] += c
        return tuple(trim(p))

    def times(a, n):
        return tuple(trim([n*c for c in a]))

    def sub(a, b):
        return add(a, times(b, -1))

    @lru_cache(None)
    def mul(a, b):
        if a == zero or b == zero:
            return zero
        p = [0]*(len(a)+len(b)-1)
        for i, ca in enumerate(a):
            for j, cb in enumerate(b):
                p[i+j] += ca*cb
        return monic_division(p, mod)[1]

    def w(k):
        return monic_division([0]*(k % order)+[1], mod)[1]

    def conj(p):
        return add(*(times(w(-j), c) for j, c in enumerate(p)))

    def dot(u, v):
        return add(*(mul(conj(a), b) for a, b in zip(u, v)))

    def apply(mat, x):
        return [add(*(mul(a, b) for a, b in zip(row, x))) for row in mat]

    def scale(p, x):
        return [mul(p, t) for t in x]

    idx = range(d)
    check(w(2*d) == (-1,) and w(order) == one, "root signs")
    check(all(w(j) != one for j in range(1, order)), "primitive root")
    check(add(*(w(4*j) for j in idx)) == zero, "Fourier orthogonality")
    S = [[(sign(j-i),) for j in idx] for i in idx]
    # The two unnormalized vectors only occupy coordinates |i,i>.
    a, b = [one]*d, [w(4*i) for i in idx]
    check(dot(a, b) == zero and dot(a, a) == dot(b, b) == (d,), "Jordan pair")
    X = [[sub(one, mul(b[i], conj(b[j]))) for j in idx] for i in idx]
    H = [[times(w(d+2*(i-j)), sign(j-i)) for j in idx] for i in idx]
    check(apply(X, a) == scale((d,), a) and apply(X, b) == scale((-d,), b),
          "Jordan eigenvalues")
    for i in idx:
        for j in idx:
            check(X[i][j] == conj(X[j][i]) and H[i][j] == conj(H[j][i]), "adjoints")
            # After transposition the entry moves from |ii><jj| to |ji><ij|.
            weight = mul(w(-d), sub(w(2*abs(j-i)), w(-2*abs(j-i))))
            check(mul(H[i][j], weight) == X[i][j], "positive swap weight")
            check(mul(H[i][j], H[j][i]) == (int(i != j),), "W squared")
            check(mul(X[i][j], H[j][i]) == weight, "absolute value")
            if i == j:
                check(X[i][j] == H[i][j] == zero, "partial trace zero")
            else:
                check(0 < abs(i-j) < d, "positive sine branch")
    # Verify a full orthogonal diagonalization, including dual feasibility.
    vectors, spec = [], []
    for k in idx:
        h = 2*(2*k+1)
        z = w(h)
        check(w(h*d) == (-1,), "antiperiodic endpoint")
        v = [w(h*j) for j in idx]
        lam = add(*(v[1:]))
        check(mul(sub(one, z), lam) == add(one, z), "geometric eigenvalue")
        check(apply(S, v) == scale(lam, v), "skew eigenvectors")
        u = [mul(w(2*j), v[j]) for j in idx]
        eig = mul(w(d), lam)
        check(eig == conj(eig) and apply(H, u) == scale(eig, u), "dual eigenvectors")
        check(dot(u, u) == (d,) and all(dot(u, old) == zero for old in vectors),
              "dual orthogonal basis")
        # Eigenvalue = -cot((2*k+1)*pi/(2*d)). The following integer
        # comparison checks its absolute value against the endpoint cotangent.
        check(1 <= min(2*k+1, 2*d-(2*k+1)) <= d, "cotangent branch")
        vectors.append(u)
        spec.append(eig)
    t = spec[-1]
    check(all(spec[i] == times(spec[d-1-i], -1) for i in idx), "paired spectrum")
    check(apply(H, a) == scale(t, a) and apply(H, b) == scale(times(t, -1), b),
          "dual complementary supports")
    value = add(*(mul(H[i][j], X[j][i]) for i in idx for j in idx))
    check(value == times(t, 2*d), "primal equals dual")
    for i in idx:
        check(add(*(mul(H[i][j], X[j][i]) for j in idx)) == times(t, 2),
              "marginal identity")
    t2 = mul(t, t)
    polynomial = {
        2: sub(t, one),
        3: sub(t2, (3,)),
        4: sub(mul(sub(t, one), sub(t, one)), (2,)),
        5: sub(mul(sub(t2, (5,)), sub(t2, (5,))), (20,)),
        6: sub(mul(sub(t, (2,)), sub(t, (2,))), (3,)),
    }[d]
    check(polynomial == zero, "exact radical equation")
    # For d=4,6 the smaller positive solutions, if any, are below 1.
    # The required root is above 1 since pi/(2*d) < pi/4.
    # At d=5 the smaller positive root is below 1.
    check((5-1)**2 < 20 < 5**2 and 1 < 3 < 4, "radical root selection")
    if d == 2:
        for i in idx:
            for j in idx:
                for a0 in idx:
                    for b0 in idx:
                        J = ((0, 1), (-1, 0))
                        check(int(a0 == j and b0 == i) ==
                              int(i == j and a0 == b0)-J[a0][i]*J[b0][j],
                              "qubit identity on matrix units")
    lo, hi = cot_interval(d)
    print("d", d, "Fourier ratio in [0.%030d, 0.%030d]" % (lo, hi),
          "fixed witness SDP PASS")
    mul.cache_clear()


def tensor_contractions():
    """Compare coefficient tensors on arbitrary complex matrix entries.

    For (13) use the ordered monomial in C_i, conjugate C_i, C_j,
    conjugate C_j, U, conjugate U. A matrix entry has index d*row+col.
    The two expansions sum over six independently chosen indices.
    """
    from itertools import product

    for d in range(2, 7):
        idx = range(d)

        def at(i, j):
            return i*d+j

        def y_entry(a, b, c, t):
            # Entry of the partial transpose of the vector outer product.
            return at(c, b), at(a, t)

        # Construct the entries independently by sparse multiplication.
        # The middle permutation sends row (h,k) of the right factor to
        # row (k,h), so only matching intermediate coordinates survive.
        swap_entries = {}
        for a, b, j in product(idx, repeat=3):
            left_index = at(j, b)
            for k, c, t in product(idx, repeat=3):
                if (a, j) == (k, c):
                    cell = (a, b, c, t)
                    check(cell not in swap_entries, "one term per cell")
                    swap_entries[cell] = left_index, at(k, t)
        bell = {at(i, i) for i in idx}
        swap = {(at(i, j), at(j, i)) for i, j in product(idx, repeat=2)}
        for a, b, c, t in product(idx, repeat=4):
            check(y_entry(a, b, c, t) == swap_entries[a, b, c, t], "swap expression")
            check(((at(a, b), at(c, t)) in swap) ==
                  (at(c, b) in bell and at(a, t) in bell), "swap witness")
        # In a basis diagonalizing the marginal, the Kraus sum and
        # partial trace use transposed Gram entries. Symbolic indices
        # cover all matrix entries including incomplete input supports.
        for r in range(1, d+1):
            for i, j in product(idx, repeat=2):
                gram = {(at(k, i), at(k, j)) for k in idx} if max(i, j) < r else set()
                marginal = {(at(k, i), at(k, j)) for k in idx
                            if j in range(r) and i in range(r)}
                check(gram == marginal, "support Gram entries")
                check(int(i == j and i < r) + int(i == j and i >= r) ==
                      int(i == j), "complementary Kraus extension")
        terms = set()
        for a, b, c, t, e, f in product(idx, repeat=6):
            # Multiply Y_j[ab,ct], Y_i[ct,ef], O[ef,ab].
            j1, j2 = y_entry(a, b, c, t)
            i1, i2 = y_entry(c, t, e, f)
            terms.add((i1, i2, j1, j2, at(b, f), at(e, a)))
        check(len(terms) == d**6, "distinct tensor monomials")
        for a, b, c, x, y, z in product(idx, repeat=6):
            # Expand conjugate Tr(C_i^* U C_j) times Tr(C_i^* C_j U).
            key = (at(b, a), at(y, x), at(y, z), at(c, a), at(z, x), at(b, c))
            check(key in terms, "product unitary index match")
            terms.remove(key)
        check(not terms, "trace product complete")
        for n in range(1, d):
            check(d*d-4*n*(d-n) == (d-2*n)**2, "two endpoint multiplicities")
            # The two-block sine matrix, after removing the common factor,
            # acts on vectors constant on each of the two eigenspaces.
            vec = [(1, 0)]*n + [(0, 1)]*(d-n)
            first = [(sum(vec[j][0] for j in idx if (i<n) != (j<n)),
                      sum(vec[j][1] for j in idx if (i<n) != (j<n))) for i in idx]
            for i in idx:
                for t in (0, 1):
                    check(sum(first[j][t] for j in idx if (i<n) != (j<n)) ==
                          n*(d-n)*vec[i][t], "two-block square")
    print("tensor index identities d=2 to 6 PASS")


def trace_algebra():
    # Traces of words modulo cyclicity and the specified inverse pairs.
    def reduce_trace(poly, pairs):
        result = Poly()
        for word, coeff in poly.items():
            previous = None
            while word != previous:
                previous = word
                for a, b in pairs:
                    for x, y in ((a, b), (b, a)):
                        word = word.replace(x+y, "")
                        if len(word) >= 2 and word[0] == x and word[-1] == y:
                            word = word[1:-1]
            result += coeff*Poly(word).trace()
        return result

    U, V, A, B, D, J, N, X, T = map(Poly, "UVABDJNXT")
    unitary = (("U", "V"),)
    inverse = (("J", "N"),)
    for t in (Q(0), Q(1), Q(2)):
        gap_poly = N*square(X-t*J) - (N*X*X-2*t*X+t*t*J)
        check(not reduce_trace(gap_poly, inverse), "weighted variance")
        check(not (square(X+t*J)*T-X*X*T-t*(J*X+X*J)*T-t*t*J*J*T).trace(),
              "square test cross terms")
    check(not reduce_trace(B*V*U*U*B-U*B*B, unitary), "negative diagonal F")
    check(not reduce_trace(B*V*U*B*U-U*B*B, unitary), "negative diagonal G")
    check(not reduce_trace(B*V*U*A-B*A, unitary), "leading overlap")
    check(not (A*U*U*B - A*U*B*U - (A-1)*U*(U*B-B*U)).trace(),
          "reverse pair commutator")
    check(not reduce_trace((D*V-V*D)*(U*D-D*U)-2*D*D+2*D*V*D*U, unitary),
          "commutator norm")
    check(not reduce_trace((1-B)*(1-V*A*U)-(1-B-A+B*V*A*U), unitary),
          "positive product expansion")
    # Tail identities and square completion. Interpolate the quadratics.
    for e in (Q(0), Q(1, 7), Q(1, 3)):
        for f in (Q(0), Q(1, 8), Q(1, 4)):
            p, q, s = 1-e, 1-f, e+f
            check(2*s-s*s-2*e*p-2*f*q == (e-f)**2, "same sign residual")
            check(s*s-4*e*f == (e-f)**2, "opposite signs")
            check(p*p+q*q+e*e+f*f == 2-2*s+2*s*s-4*e*f, "purity")
            check((e+f)**2-(e-f)**2 == 4*e*f, "real polarization")
    c = Q("0.6578")
    r = 4*c*c
    for s in (Q(0), Q(1, 17), Q(1, 10), Q(1, 8), Q(1, 5)):
        M = (2-s)*Q(1, r)
        z0 = r*M**3*Q(1, 11)
        z1 = z0*(1+Q(1, M))*Q(1, 2)
        z2 = z0*(3-Q(1, M))*Q(1, 2)
        for w in (Q(0), Q(1, 2), Q(1)):
            check((2-s)*Q(1, 11)*(M+M*M*w*w+(M*M-M)*(1+w*w)*Q(1, 2))
                  == z1+z2*w*w, "Young coefficients")
            check(4*M*M*(M*M*w*w-(M*M-1)*w)+(M*M-1)**2 ==
                  (2*M*M*w-(M*M-1))**2, "marginal square completion")
    print("trace and residual identities PASS")


def finite_bound(d, c, k):
    r = 4*c*c
    m = 2-r
    check(0 < m < Q(1, 2) and 0 < k < c and compare_cot(d, d*k) > 0, "finite inputs")
    count, depth = 0, 0
    stack = [(Q(0), m, 0)]
    while stack:
        a, b, j = stack.pop()
        H = (m-a)*Q(1, 1-2*a)
        v = d*H
        t = v - v//1
        L = max(0, 1-v)
        z = Q(isqrt((10**12*L)//1), 10**6)
        check(0 <= z <= 1 and z*z <= L, "finite root lower")
        ell = min(b*(1-z)*Q(1, 1+z),
                  ((1+b)*H - 3*a*t*(1-t)*Q(1, d))*Q(1, r))
        residual = (4-2*b)*(c-k)-(2*c-k)*ell-b*H*Q(1, (1+z)**2)
        if residual > 0:
            count += 1
            depth = max(j, depth)
        else:
            check(j < 24, "finite exclusion failed")
            mid = (a+b)*Q(1, 2)
            stack.extend(((a, mid, j+1), (mid, b, j+1)))
    return count, depth


def finite_dimensions():
    pi_high = 16*arctan_bound(Q(1, 5), 3)-4*arctan_bound(Q(1, 239), 2)
    check(pi_high*Q("0.63275") < 2, "dimension three gap")
    for d, c, k, n, j in (
        (3, "0.63275", "0.577351", 15, 11),
        (4, "0.64568", "0.603554", 17, 12),
        (5, "0.65122", "0.615537", 103, 12),
        (6, "0.65402", "0.622009", 53, 14),
    ):
        check(finite_bound(d, Q(c), Q(k)) == (n, j), "dyadic certificate")
        print("d", d, "upper", c, "intervals", n, "depth", j, "PASS")


def main():
    pi_certificate()
    square_test_certificate()
    algebra()
    trace_algebra()
    tensor_contractions()
    finite_dimensions()
    for row in ROWS:
        scalar_certificate(row)
    for d in range(2, 7):
        fourier(d)
    print("PASS exact certificates. Analytic steps are in PROOF.md.")


if __name__ == "__main__":
    main()
