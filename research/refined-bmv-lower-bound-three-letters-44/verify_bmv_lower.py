"""Exact verification of the algebra in PROOF.md, using only the standard library."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod, factorial


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


# Sparse Laurent polynomials in p,s,e,t,f. In differential identities
# e and f stand for s**(p/5) and t**(p/5). Equality uses all five formal variables.
ZERO = (0, 0, 0, 0, 0)


class Poly:
    def __init__(self, value):
        if isinstance(value, dict):
            self.data = {m: a for m, a in value.items() if a}
        else:
            check(isinstance(value, (int, F)), "rational scalar expected")
            self.data = {ZERO: value} if value else {}

    def __add__(self, other):
        out = self.data.copy()
        for term, a in polynomial(other).data.items():
            out[term] = out.get(term, 0) + a
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -a for m, a in self.data.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        out = {}
        items = polynomial(other).data.items()
        for m, a in self.data.items():
            for n, b in items:
                k = tuple(i + j for i, j in zip(m, n))
                out[k] = out.get(k, 0) + a * b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            check(len(self.data) == 1, "negative exponent on a sum")
            (m, a), = self.data.items()
            check(a == 1, "nonunit monomial")
            return Poly({tuple(n * i for i in m): 1})
        out = Poly(1)
        for _ in range(n):
            out = out * self
        return out

    def diff(self, i):
        out = {}
        for m, a in self.data.items():
            if m[i]:
                k = list(m)
                k[i] -= 1
                out[tuple(k)] = a * m[i]
        return Poly(out)

    def sub(self, *args):
        check(len(args) == 5, "substitution arity")
        return sum((a * prod(polynomial(b)**e for b, e in zip(args, m) if e)
                    for m, a in self.data.items()), Poly(0))


def polynomial(x):
    return x if isinstance(x, Poly) else Poly(x)


def equal(x, y, label):
    diff = polynomial(x) - y
    if diff.data:
        raise ArithmeticError((label, next(iter(diff.data.items()))))


p, s, e, t, f = (Poly({tuple(int(i == j) for j in range(5)): 1})
                 for i in range(5))
half = F(1, 2)
w, r = e**5, f**5
N = (3*p+1)*(3*p+2)*half


def complete(n, args):
    if len(args) == 1:
        return args[0]**n
    return sum(args[0]**i * complete(n-i, args[1:]) for i in range(n+1))


def degree_three():
    x, y, z = s, e, t
    den = (x+y)*(y+z)*(z+x)
    h = complete(3, (x, y, z)) - 10*x*y*z

    def num(a, b, d):
        return ((a-b)*(a-d) *
                (a*(a+3*b)*(a+3*d)*(b+d) + 8*b*b*d*d))

    cycles = [(x, y, z), (y, z, x), (z, x, y)]
    equal(num(x, y, z), (x-y)*(x-z)*(
        (x+2*y+2*z)*den-2*(y-z)**2*(x*y+y*z+z*x)), "rank and Cauchy")
    equal(sum((a-b)*(a-d)*(b-d)**2 for a, b, d in cycles), 0, "alternant")
    equal(sum(num(*v) for v in cycles), h*den, "three cyclic kernels")
    print("PASS  (3,3) cyclic identity and Cauchy factorization")


def det(matrix):
    n = len(matrix)
    total = 0
    for perm in permutations(range(n)):
        inv = sum(perm[i] > perm[j] for i, j in combinations(range(n), 2))
        total += (-1)**inv * prod(matrix[i][j] for i, j in enumerate(perm))
    return total


def degree_four():
    M = [[6, -1, 4, -4, -3], [-1, 4, -2, 0, 0], [4, -2, 12, -6, -6],
         [-4, 0, -6, 6, 2], [-3, 0, -6, 2, 6]]
    check(M == list(map(list, zip(*M))), "symmetric Gram matrix")
    minors = [det([row[:k] for row in M[:k]]) for k in range(1, 6)]
    check(minors == [6, 23, 204, 364, 264] and min(minors) > 0, "pivots")

    def block(a, b, u, v):
        def vec(z):
            return [q-a*a for q in (b*b, a*b, b*z, a*z, z*z)]
        f, g = vec(u), vec(v)
        form = sum(M[i][j]*f[i]*g[j] for i, j in product(range(5), repeat=2))
        return 2*u*v*(6*b*b+8*a*b)*(u-a)*(v-a)+(u+v)*a*form

    x, y, z, q = s, e, t, f
    rhs = (block(x, z, y, q)+block(z, x, y, q)
           + block(y, q, x, z)+block(q, y, x, z))
    D = complete(4, (x, y, z, q)) - 35*x*y*z*q
    equal(rhs, 2*(x+z)*(y+q)*D, "opposite pairs")
    count = 0
    for a, b, d in product(range(7), repeat=3):
        last = 6-a-b-d
        if last < 0:
            continue
        i = (a > 0)+(d > 0)
        j = (b > 0)+(last > 0)
        special = sorted((a, d)) == sorted((b, last)) == [1, 2]
        check(rhs.data.get((0, a, b, d, last), 0) == 2*i*j-70*special,
              "quartic table")
        count += 1
    check(count == 84, "quartic support")
    print("PASS  (4,4) all 84 coefficients, leading minors", minors)


def ds(h):
    return h.diff(1) + F(1, 5)*p*e*s**(-1)*h.diff(2)


def dt(h):
    return h.diff(3) + F(1, 5)*p*f*t**(-1)*h.diff(4)


def diagonal(h):
    return h.sub(p, s, e, s, e)


def at_one(h):
    return h.sub(p, 1, 1, t, f)


def endpoint(z, power):
    return (1-(3*p+2)*z*power**3+(3*p+1)*z*z*power**3
            - N*(1-z)**2*power**2)


def g(z, power):
    return (1-z)*(p*(1-z)-z*(1-power))


def hfunc(z, root):
    return (1-z)*(1-5*root**4+4*root**5)


d = F(1, 16)
cstar = F(19, 200)*p**(-1)


def Zdef(u, z, root, c):
    v = root**10
    return (endpoint(z, root**5)+N*half*p**(-1)*(v-u)*g(z, root**5)
            + N*c*(v-u)**2*z*root**(-10)*hfunc(z, root)*(1-d*u*root**(-10)))


def positive_expansion(h):
    check(all(min(m) >= 0 and m[2] % 5 == 0 and m[3:] == (0, 0)
              for m in h.data), "polynomial in p,s,w")
    in_w = Poly({(i, j, k//5, 0, 0): v for (i, j, k, _, _), v in h.data.items()})
    expr = in_w.sub(1+p, 1+s, 1+e, t, f)
    check(expr.data and min(expr.data.values()) > 0, "positive expansion")
    return len(expr.data)


def coefficient_table(H0, rem):
    rows = [
        [(0,), (60000, 30000), (124275, 64275), (64560, 34560)],
        [(0,), (77100, 44200, 7100), (156765, 84980, 8215), (79152, 39184, 32)],
        [(181800, 255600, 73800), (621540, 795180, 239640),
         (700758, 824016, 245283), (258624, 277216, 73952)],
        [(143600, 183200, 39600), (529280, 625360, 170080),
         (625366, 684932, 196166), (232960, 225824, 54704)]]
    for k, target in enumerate([H0, rem]):
        value = Poly(0)
        for i in range(2):
            for j, col in enumerate(rows[2*k+i]):
                check(min(col) >= 0, "table sign")
                value += (s-1)**i*(w*w-1)**j*sum(z*(p-1)**l for l, z in enumerate(col))
        equal(target, value, "lower anchor coefficient table")


def small_anchor(c):
    W = (s-1)*(w-1)**2*half
    V = (s-1)*((s*w*w-s)*half*p**(-1)-(s-1)*w-s*(w-1)**2*half)
    J = (s-1)*s*(w-w**(-1))**2*(1-d*w**(-2))
    fs = endpoint(s, w)
    phi = r-5*e**4*f+4*w
    X = fs+N*(W*(t*r-s*w)+V*(r-w)-c*J*phi)
    equal(ds(fs), 2*N*((p+1)*w*W+p*w*s**(-1)*V), "X diagonal derivative")
    equal(diagonal(X), fs, "X diagonal")
    equal(diagonal(ds(X)-dt(X)), 0, "X jump")
    equal(at_one(X), 0, "X endpoint")
    for h in (W, V, J):
        for _ in range(3):
            equal(at_one(h), 0, "triple zero")
            h = ds(h)

    if c == 0:
        H = s*w**(-1)*(p*ds(V)+(p+1)*s*ds(W))
        I = s*w**(-1)*(p+1)*ds(W)
        Q = H+(t-s)*I
        equal(ds(dt(X))*s*t, N*w*r*Q, "base mixed derivative")
        equal(at_one(Q), 0, "base endpoint")
        equal(at_one(ds(I)), 0, "base min kernel endpoint")
        equal(ds(dt(Q)), ds(I), "base min kernel")
        jump = diagonal(ds(Q)-dt(Q))
        equal(2*w*jump, (p+1)*(w*w-1)*((4-p)*(s-1)+3), "base jump")
        H2 = (2*p*p*(s-1)*w*w+3*p*s*w*w+p*s+2*p*w*w+s*(w*w-1))
        equal(2*s*s*w*ds(ds(I)), p*(p+1)*H2, "base derivative")
        positive_expansion(H2)
        print("PASS  uncorrected lower anchor for p at most 4")
        return X

    q = -F(1, 5)*p
    A = c*p*(s*ds(J)+(p+q)*J)
    B = p*s*(ds(V)-c*ds(J))
    C = (p+1)*s*ds(W)
    Q = e**(-1)*(e**4*A+f**4*(B+t*C))
    equal(ds(dt(X))*s*t, N*e*f*Q, "corrected mixed derivative")
    B1 = (s*ds(B)+q*B)*w**(-1)
    C1 = (s*ds(C)+q*C)*w**(-1)*(1+F(5, 4)*p**(-1))
    R = B1+t*C1
    equal(ds(dt(Q))*s*t, (p+q)*(e*f)**4*R, "second congruence")
    equal(ds(dt(R)), ds(C1), "min kernel")
    equal(at_one(Q), 0, "Q endpoint")
    equal(at_one(R), 0, "R endpoint")
    equal(at_one(ds(C1)), F(3, 4)*p*(p+1)*(4*p+5), "min kernel endpoint")
    jump = diagonal(ds(Q)-dt(Q))
    jump2 = diagonal(ds(R)-dt(R))
    equal(e**(-3)*jump, ds(A)-3*q*A*s**(-1)+ds(B)-p*B*s**(-1)
          +s*ds(C)-(p+1)*C, "first normalized jump")
    equal(jump2, ds(B1)+s*ds(C1)-C1, "second normalized jump")
    H0 = 20000*w**4*e**(-3)*jump
    H1 = 16000*w**5*jump2
    H2 = 40*s*s*w*ds(ds(C1))
    # Isolate a cubic coefficient whose positivity uses w >= 1.
    T = 128*w**6-1600*w**4+22572*w**2-7980
    equal(T, 128*w*w*(w*w-F(25, 4))**2+17572*w*w-7980, "cubic coefficient")
    rem = H1-p**3*(s-1)*T
    check(max(m[0] for m in rem.data) <= 2, "all cubic terms removed")
    coefficient_table(H0, rem)
    equal(H2, (p+1)*(4*p+5)*(18*p**3*(s-1)*w*w+p*p*s*(37*w*w-1)
          +18*p*p*w*w+24*p*s*w*w+6*p*s+5*s*(w*w-1)), "last factorization")
    counts = [positive_expansion(h) for h in (H0, rem, H2)]
    print("PASS  corrected lower anchor, positive coefficient counts", counts)
    return X


def splitting(X, c):
    # x=1, y=s, z=t. Multiply by (s-1)(t-1)(t-s).
    sN, tN = s*s*w**3, t*t*r**3
    lhs = (s-1)*(tN-sN)-(t-s)*(sN-1)-N*(s-1)*(t-1)*(t-s)*w*r
    Z = tN*Zdef(r**(-2), s*t**(-1), e*f**(-1), c)
    equal(lhs, (t-s)*X+(s-1)*Z, "general splitting")
    expanded = (tN-sN-(t-s)*((3*p+2)*s*w**3+N*(t-s)*w*w*r)
                + (t-s)*N*half*p**(-1)*(w*w-1)*(p*(t-s)*r-s*(r-w))
                + N*c*(t-s)*s*(w-w**(-1))**2*(1-d*w**(-2))*(r-5*e**4*f+4*w))
    equal(Z, expanded, "expanded upper term")
    print("PASS  formal splitting for arbitrary p with correction", bool(c))


def large_anchor(c):
    # s denotes u here, t=v**(1/(2p)), f=t**(p/5). Dv differentiates in v.
    def Dv(h):
        return half*p**(-1)*r**(-2)*t*dt(h)

    def edge(h):
        return h.sub(p, s, e, 1, 1)

    def diag(h):
        return h.sub(p, r*r, e, t, f)

    v = r*r
    G, H = g(t, r), hfunc(t, f)
    L = t*r**(-2)*H
    P = L*r**(-2)
    Z = Zdef(s, t, f, c)
    equal(dt(endpoint(t, r))*t, -2*N*v*G, "F derivative")
    equal(diag(Z), endpoint(t, r), "Z diagonal")
    equal(diag(Z.diff(1)-Dv(Z)), 0, "Z jump")
    equal(edge(Z), 0, "Z endpoint")
    for h in (G, L, P):
        for _ in range(3):
            equal(edge(h), 0, "order at right endpoint")
            h = Dv(h)
    M = (-half*p**(-1)*Dv(G)-2*c*(1-d)*(L+(v-s)*Dv(L))
         -3*c*d*(2*(v-s)*P+(v-s)**2*Dv(P)))
    equal(Dv(Z.diff(1)), N*M, "mixed Z")
    equal(edge(M), 0, "M endpoint")
    T = 2*c*(1-d)*Dv(Dv(L))+12*c*d*Dv(P)+6*c*d*(v-s)*Dv(Dv(P))
    equal(Dv(M.diff(1)), T, "T of M")
    equal(edge(T), 0, "T endpoint")
    equal(diag(T.diff(1)-Dv(T)), -2*c*(1-d)*Dv(Dv(Dv(L)))-24*c*d*Dv(Dv(P)),
          "T jump")
    equal(Dv(T.diff(1)), -6*c*d*Dv(Dv(Dv(P))), "max kernel")
    jump = diag(M.diff(1)-Dv(M))
    equal(jump, half*p**(-1)*Dv(Dv(G))+6*c*(1-d)*Dv(L)+12*c*d*P, "M jump")
    k = 2*p-1
    base = t*dt(dt(G))-k*dt(G)
    equal(base, (1-t)*(4*p*p-1-(p*p-1)*r)+3*t*(1-r), "base curvature")
    equal(dt(1-5*f**4+4*r)*t, -4*p*f**4*(1-f), "last factor derivative")
    if c != 0:
        a = half*p**(-1)
        check((1-d)*(1-F(1, 8)) >= 12*d, "third derivative margin")
        # Compare coefficients of H, -H', H'' in -L''' and (1-a)P''.
        def rising(b, k):
            return prod(b+i for i in range(k))
        for j, ratio in enumerate([1, F(3, 2), 3]):
            equal(comb(3, j)*rising(1-a, 3-j),
                  ratio*(1-a)*comb(2, j)*rising(2-a, 2-j), "product derivative")
        chi = 1-5*f**4+4*r
        eta = f**4*(1-f)
        equal(1-r, chi+5*eta, "chi relation")
        right = (F(57, 25)*p*(((26*p-15)*F(1, 16)*(1-t)+F(15, 16)*t)*chi
                               +F(15, 4)*p*(1-t)*eta))
        equal(8*p**3*v**2*t**(-1)*jump, base-right, "corrected chain rule")
        reduced = 3-F(541, 200)*chi-4*eta
        equal(base-right, (p*p*(1-t)*reduced
              - F(171, 80)*p*t*chi
              + (1-t)*((F(171, 80)*p-1)*chi+(F(9, 20)*p*p-5)*eta)
              + 3*t*(1-r)), "scalar reduction")
    print("PASS  upper anchor derivatives and jumps with correction", bool(c))


def exponential_bound():
    # 2000 times u*exp(5u) times the univariate lower bound.
    x = s
    chi = 1-5*t**4+4*t**5
    eta = t**4*(1-t)
    expr = (2000*x*(3-F(541, 200)*chi-4*eta)-855*chi)*t**(-5)
    equal(expr, (590*x-855)*t**(-5)+(19050*x+4275)*t**(-1)-13640*x-3420,
          "exponential polynomial")
    n = 12
    coeff = [((118*k-855)*5**k+19050*k+4275
              -3420*(k == 0)-13640*(k == 1))*(factorial(n)//factorial(k))
             for k in range(n+1)]
    check(118*(n+1) > 855, "positive tail")
    for k in range(n+1):
        scale = factorial(n)//factorial(k)
        const = -855*5**k+4275-3420*(k == 0)
        linear = 0 if k == 0 else 590*5**(k-1)+19050-13640*(k == 1)
        check(coeff[k] == scale*(const+k*linear), "Taylor product")
    minima = []
    for i in [0, 1, 2]:
        b = [sum(coeff[k]*comb(k, j)*i**(k-j) for k in range(j, n+1))
             for j in range(n+1)]
        out = b if i == 2 else [sum(b[j]*comb(n-j, k-j) for j in range(k+1))
                                for k in range(n+1)]
        check(min(out) >= 0, "Taylor chart")
        minima.append(min(out))
    check(minima == [0, 3253916228700, 136963123500], "exact chart minima")
    print("PASS  Taylor certificate, chart minima", minima)


def cyclic_counts():
    # Canonical representatives modulo rotations, without identifying reversals.
    def necklace(word):
        return min(word[i:]+word[:i] for i in range(len(word)))

    def collect(items):
        out = {}
        for word, coeff in items:
            rep = necklace(word)
            out[rep] = out.get(rep, 0)+coeff
        return {rep: a for rep, a in out.items() if a}

    six = []
    for idx in combinations(range(6), 3):
        six.append((''.join('B' if j in idx else 'A' for j in range(6)), 1))
    check(collect(six) == collect([("AAABBB", 6), ("AABABB", 6),
                                    ("BBABAA", 6), ("ABABAB", 2)]), "necklaces")
    # U,V Hermitian. Check the last squared commutator identity in Section 9.
    factors = [('UV', 1), ('VU', -1)]
    norm = collect((a[::-1]+b, i*j) for a, i in factors for b, j in factors)
    check(norm == collect([('UUVV', 2), ('UVUV', -2)]), "Frobenius identity")
    # Independently test the finite geometric sums. The two
    # geometric quotients telescope on multiplying by the two differences.
    for n in (1, 2, 3, 4, 5, 12, 13, 27):
        D = complete(n, (Poly(1), s, t))
        equal((s-1)*(t-s)*(t-1)*D,
              (s-1)*(t**(n+2)-s**(n+2))-(t-s)*(s**(n+2)-1),
              "complete polynomial recurrence")
        equal((1-s)**2*complete(n, (Poly(1), s, s)),
              1-(n+2)*s**(n+1)+(n+1)*s**(n+2), "repeated node")
    print("PASS  cyclic counts, squared norm and telescoping tests")


def mm(A, B):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in A]


def add(A, B):
    return [[a+b for a, b in zip(row, other)] for row, other in zip(A, B)]


def diagmat(a):
    return [[x if i == j else 0 for j in range(len(a))] for i, x in enumerate(a)]


def tr(A):
    return sum(row[i] for i, row in enumerate(A))


def matrix_power(A, n):
    acc = diagmat([1]*len(A))
    for _ in range(n):
        acc = mm(acc, A)
    return acc


def word_sum(A, B, n, m):
    # Derive the word sum by the last letter without using compositions.
    row = [diagmat([1]*len(A))]
    for _ in range(m):
        row.append(mm(row[-1], B))
    for _ in range(n):
        new = [mm(row[0], A)]
        for j in range(1, m+1):
            new.append(add(mm(row[j], A), mm(new[-1], B)))
        row = new
    return tr(row[-1])


def integer_complete(n, values):
    h = [1]+[0]*n
    for v in values:
        for i in range(1, n+1):
            h[i] += v*h[i-1]
    return h[n]


def matrix_check(roots, B, n, m):
    check(m == 3 or n == m, "test exponent")
    a = [z**3 for z in roots]
    b = [z**n for z in roots] if m == 3 else a
    A = diagmat(a)
    linear = comb(n+m, m)
    cyc = comb(n+m-1, m-1)
    check(m*linear == (n+m)*cyc, "mark count")
    path = 0
    for idx in product(range(len(a)), repeat=m):
        weight = prod(B[idx[j-1]][i] for j, i in enumerate(idx))
        path += weight*(integer_complete(n, [a[i] for i in idx])
                        - cyc*prod(b[i] for i in idx))
    gap = word_sum(A, B, n, m)-linear*tr(matrix_power(mm(diagmat(b), B), m))
    check(path*linear == gap*cyc, "word and kernel expansions")
    return F(gap, linear)


def witnesses():
    # A and B have kernels. The negative word tests the need for cancellation.
    V = [[50, -100], [6, 0], [1, 1]]
    B = mm(V, list(zip(*V)))
    A = diagmat([0, 1, 8])
    word = mm(mm(mm(mm(mm(A, A), B), A), B), B)
    check(tr(word) == -492592, "negative individual trace")
    check(tr(matrix_power(mm(A, B), 3)) == 95680, "alternating word")
    tests = [(1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (12, 3), (13, 3),
             (17, 3), (32, 3), (4, 4)]
    gaps = [matrix_check([0, 1, 2], B, n, m) for n, m in tests]
    check(min(gaps) > 0, "rank deficient test")
    check(10*gaps[2] == 3*(tr(mm(matrix_power(A, 3), matrix_power(B, 3)))
          +2*tr(word)-3*95680), "cyclic word counts at (3,3)")
    # A complex PSD example is tested through its real block representation.
    R = [[2, -1], [1, 3], [3, 0], [1, -2]]
    I = [[1, 2], [0, -1], [1, -3], [1, 1]]
    V = [x+[-z for z in y] for x, y in zip(R, I)]
    V += [y+x for x, y in zip(R, I)]
    C = mm(V, list(zip(*V)))
    for n, m in tests:
        check(matrix_check([1, 2, 2, 5]*2, C, n, m) > 0, "complex test")
        check(matrix_check([0, 1, 2], diagmat([3, 2, 5]), n, m) == 0,
              "commuting equality and sharp constant")
    print("PASS  exact word and path tests, negative word", tr(word))
    print("PASS  rank deficient gaps at (3,3) and (4,4)", gaps[2], gaps[-1])
    print("PASS  complex block and commuting equality tests for", len(tests), "bidegrees")


def stress_tests():
    # Exact finite probes only. Neither family justifies a general conclusion.
    def test(A, B):
        for n in (4, 5, 6, 8):
            check(word_sum(A, B, n, n) > comb(2*n, n)*tr(matrix_power(mm(A, B), n)),
                  "equal count probe")

    for scale in (10, 10**6):
        # Scaled Cha and Lee family at x=1/scale.
        test([[scale, 0, 0], [0, 1, -1], [0, -1, 1]],
             [[1, -1, 0], [-1, 1, 0], [0, 0, scale]])
        for size in (3, 4, 5, 6):
            # S is the Gram matrix of the consecutive differences of unit vectors.
            D = diagmat([scale**(size-1-i) for i in range(size)])
            S = [[2*(i == j)-(abs(i-j) == 1) for j in range(size)]
                 for i in range(size)]
            A = diagmat([scale**(2*i) for i in range(size)])
            B = mm(D, mm(S, D))
            test(A, B)
    print("PASS  40 exact finite probes at equal counts 4, 5, 6 and 8")


def rational_kernels():
    # Arguments are fifteenth powers. Every fractional power in (6) to (8)
    # is rational, including in the corrected range.
    for n in (4, 12, 13, 27):
        exponent = F(n, 3)
        count = comb(n+2, 2)
        corr = F(19*3, 200*n) if n > 12 else 0

        def value(root):
            z, power = root**15, root**(5*n)
            return (1-(n+2)*z*power**3+(n+1)*z*z*power**3
                    - count*(1-z)**2*power**2)

        def low(a, b):
            x, y = sorted([a, b])
            s0, t0 = x**15, y**15
            w0, r0 = x**(5*n), y**(5*n)
            W = (s0-1)*(w0-1)**2*half
            V = (s0-1)*((s0*w0*w0-s0)*F(3, 2*n)
                        -(s0-1)*w0-s0*(w0-1)**2*half)
            J = (s0-1)*s0*(w0-w0**(-1))**2*(1-d*w0**(-2))
            return value(x)+count*(W*(t0*r0-s0*w0)+V*(r0-w0)
                                   -corr*J*(r0-5*x**(4*n)*y**n+4*w0))

        def high(a, b):
            x, y = sorted([a, b])
            u, v = x**(10*n), y**(10*n)
            t0 = y**15
            G = (1-t0)*(exponent*(1-t0)-t0*(1-y**(5*n)))
            H = (1-t0)*(1-5*y**(4*n)+4*y**(5*n))
            return (value(y)+count*F(3, 2*n)*(v-u)*G
                    +count*corr*(v-u)**2*t0*v**(-1)*H*(1-d*u*v**(-1)))

        points = [F(1001, 1000), F(11, 10), F(2), F(5)]
        for kernel, knots in [(low, points), (high, [x**(-1) for x in points])]:
            for i in range(1, 5):
                check(det([[kernel(a, b) for b in knots[:i]] for a in knots[:i]]) > 0,
                      "rational strictly positive determinant")
        for a, b, j in combinations([1, 2, 3, 5, 7], 3):
            x, y, z = [v**15 for v in (a, b, j)]
            lhs = integer_complete(n, [x, y, z])-count*(a*b*j)**(5*n)
            rhs = (F(x**(n+2), (y-x)*(z-x))*low(F(b, a), F(j, a))
                   + F(z**(n+2), (z-x)*(z-y))*high(F(a, j), F(b, j)))
            check(lhs == rhs, "direct rational kernel identity")
    print("PASS  32 positive rational kernel minors and 40 direct splits")


def main():
    cyclic_counts()
    degree_three()
    degree_four()
    for c in (0, cstar):
        splitting(small_anchor(c), c)
        large_anchor(c)
    exponential_bound()
    rational_kernels()
    witnesses()
    stress_tests()
    print("ALL EXACT CHECKS PASSED")


if __name__ == "__main__":
    main()
