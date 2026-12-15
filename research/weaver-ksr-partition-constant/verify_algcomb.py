#!/usr/bin/env python3
"""Weaver partition bounds: algebra and near-root frame checks. Python 3, stdlib."""
import resource

# A hard decimal byte limit, respecting both existing soft and hard limits.
cap = min([232_000_000] + [n for n in resource.getrlimit(resource.RLIMIT_AS)
                           if n != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod, hypot, sqrt

checks = 0


def check(ok, label):
    global checks
    if not ok:
        raise ArithmeticError(label)
    checks += 1


class Poly:
    """Sparse commutative polynomial over Z. A sorted tuple is a monomial."""
    def __init__(self, value):
        if isinstance(value, dict):
            self.c = {m: a for m, a in value.items() if a}
        elif isinstance(value, str):
            self.c = {(value,): 1}
        elif type(value) is int:
            self.c = {(): value} if value else {}
        else:
            raise TypeError(value)

    @staticmethod
    def cast(v):
        return v if isinstance(v, Poly) else Poly(v)

    def __eq__(self, other):
        return self.c == self.cast(other).c

    def __add__(self, other):
        out = self.c.copy()
        for k, v in self.cast(other).c.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -a for m, a in self.c.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        for m, a in self.c.items():
            for n, b in self.cast(other).c.items():
                k = tuple(sorted(m + n))
                out[k] = out.get(k, 0) + a*b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        if type(n) is not int or n < 0:
            raise ValueError(n)
        return prod([self]*n, start=Poly(1))


def symbolic():
    r, a, z, p, x, g, h, v, w, l = map(Poly, "razpxghvwl")
    b = r-1
    D = (1-z)*(1+b*z)
    check(D == 1+(r-2)*z-b*z**2, "D expansion")
    # w(z)=rz/(1-z), t(z)=rz/D. Clear both denominators in (8).
    check(r*z*((1-z)+r*z)*(1-z) == r*z*D, "one-factor equality curve")
    check(v*(r+v)*(1+w)-w*(r+w)*(1+v) ==
          (v-w)*(r+v+w+v*w), "monotonicity in w")
    # t_i = l+sum(lambda^2)/(1-l), w_i=l/(1-l), h=sum(lambda^2)
    check(r*(l*(1-l)+h)-l*(r*(1-l)+l) == r*h-l*l,
          "Cauchy slack numerator")
    for size in range(2, 9):
        lam = [Poly("lam%d" % k) for k in range(size)]
        check(size*sum(t*t for t in lam)-sum(lam)**2 ==
              sum((s-t)**2 for s, t in combinations(lam, 2)), "sum of squares")
    # Numerator for C over D.
    cn = D+(r-2)*z*(1+b*z)+z
    check(cn == (1+b*z)*D + b*b*z**3, "cofactor cost")
    un = z*cn + a*D*D
    check(un == (z+(r-2)*a*z+a+b*(1-a)*z*z)*D + b*b*z**4,
          "formula (1) over r*z*D")
    check(z*cn + b*z*z*D*D - (1+2*b*z+(r-2)*b*z*z)*z*D
          == b*b*z**4*(1-D), "comparison with (2) at a=b*z^2")
    check(2*(r-2)-b == r-3, "trivial-bound threshold")
    d2 = 1-z*z
    check(d2+z == (1+z)*d2+z**3, "two-color cost")
    check(a+v*v-2*h*v == (h-v)**2+a-h*h, "two-color optimization")
    check((1-h)*(1+h) == 1-h*h, "lower remainder rationalization")
    # Difference of weighted covariance matrices. l and w stand for
    # positive and negative weights (1-x) and (-x).
    L, W = 1-x, -x
    left = ((1-a*L*g)*(1-a*W*g) + p*L*g*(1-a*W*g)
            + (1-p)*W*g*(1-a*L*g))
    A, B = a*(1-a)*x*(1-x), p-a-(1-2*a)*x
    check(left == 1+B*g+A*g*g, "equation (13)")
    check((a*L)**2+B*a*L+A == p*L*(a*L-a*W), "no pole crossing")
    center = p+a-2*p*a
    disc = B*B-4*A
    check(disc == x*x-2*center*x+(p-a)**2, "edge discriminant")
    check(disc == (x-center)**2-4*p*(1-p)*a*(1-a), "both edge roots")
    check(1-center == (1-p)*(1-a)+p*a, "complementary square")
    check((1-a)+b*a == 1+(r-2)*a, "lower expansion")
    k, u = Poly("k"), Poly("u")
    check(cn-D == b*z*(1+(r-2)*z), "variance cost ratio")
    check(D**2 + k*k*z*z*(1+(r-2)*z) - (2*k+r-2)*z*D ==
          (k*z-1)**2*D + b*z*z*(k*k*z*z-D), "variance comparison")
    check((u+2)**2-(u+3) == u*u+3*u+1, "threshold at r=4+u")
    check(2*(u-1)**2+u*u-1 == (u-1)*(3*u-1), "r=3 factorization")
    print("Symbolic cost, slack, threshold and spectral edge identities passed")


def rational_comparison():
    a, z, r = Q(1, 50), Q(1, 10), 3
    D = (1-z)*(1+(r-1)*z)
    w, t = r*z/(1-z), r*z/D
    C = 1+(1-Q(2, r))*w+t/r
    ans = a/t+C/r
    check(t == w*(1+w/r)/(1+w), "rational t")
    check(ans == Q(71, 150)-Q(1, 10125), "three-part certificate")
    # B_3 = base + 2 sqrt(radicand), no numerical square roots.
    base = Q(1, r) - a/(r-1) + a
    radicand = (base-a)*a
    check((base, radicand) == (Q(103, 300), Q(97, 15000)), "old bound")
    check(base < ans < Q(474, 1000) < Q(504, 1000), "separation")
    check(4*radicand > (Q(504, 1000)-base)**2, "old exceeds 0.504")
    # L_3=(sqrt(49/50)+sqrt(2/50))^2/3.
    check(a*(1-a)*(r-1) == 2*Q(7, 50)**2, "exact lower radical")
    check((ans-Q(1, r)*(1+(r-2)*a))**2 > 4*a*(1-a)*(r-1)/r**2,
          "fixed-a gap remains")
    small = Q(1, 2450)
    check(a+2401*small == 1 and a*a+2401*small*small == 2*a*a,
          "nonuniform squared norms")
    check((1+4*a+a)/3 == Q(11, 30) < ans, "variance example")
    print("Three-part example, exact upper =", ans)


def words(*factors):
    """Free products of integer linear combinations, reducing RJ=JR=1."""
    out = Counter({"": 1})
    for factor in factors:
        new = Counter()
        for prefix, coefficient in out.items():
            for suffix, weight in factor.items():
                stack = list(prefix)
                for letter in suffix:
                    if stack and stack[-1]+letter in ("RJ", "JR"):
                        stack.pop()
                    else:
                        stack.append(letter)
                new["".join(stack)] += coefficient*weight
        out = new
    return {key: value for key, value in out.items() if value}


def shear_algebra():
    # J=R^{-1}, Y is the observation matrix. No commutations are allowed.
    # Insert y=(Y-J)v in (7), omitting the common top entry.
    expr = Counter({"Y": -1, "J": 2})
    expr.subtract(words({"J": -1}, {"R": 1}, {"J": -1}))
    check({s: c for s, c in expr.items() if c} == {"Y": -1, "J": 1},
          "shear substitution")
    # In y* R y, y=sum_i(I+J V_i)f_i. Letters U,V are the normalized
    # derivatives at the two indices, T is their mixed derivative.
    for same in (False, True):
        j = "U" if same else "V"
        result = Counter(words({"": 1, "UJ": 1}, {"R": 1}, {"": 1, "J"+j: 1}))
        if same:
            target = {"R": 1, "U": 2, "UJU": 1}
        else:
            result.subtract({"R": 1, "U": 1, "V": 1, "T": 1})
            target = {"UJV": 1, "T": -1}
        check({s: c for s, c in result.items() if c} == target,
              "ordered coefficient in the cofactor identity")
    print("Noncommuting shear and diagonal correction identities passed")


def wedge_sign(seq):
    if len(set(seq)) < len(seq):
        return 0
    return (-1)**sum(a > b for a, b in combinations(seq, 2))


def exterior():
    # Order e0,bar(e0),e1,bar(e1),... . The phase from -i*i^(m-3)/i^m is +1.
    for m in range(3, 8):
        basis = [(a, b, c) for a, b in combinations(range(m), 2)
                 for c in range(m)]
        def contraction(a, b, c):
            return ((a, 1) if b == c else
                    (b, -1) if a == c else (-1, 0))
        for u, v in product(basis, repeat=2):
            a, b, c = u
            d, e, f = v
            ids = [2*a, 2*b, 2*c+1, 2*d+1, 2*e+1, 2*f]
            # Complete by disjoint consecutive pairs from J^(m-3).
            complement = [j for j in range(2*m) if j not in ids]
            actual = 0
            if all(j ^ 1 in complement for j in complement):
                actual = wedge_sign(ids+complement)
            i, s = contraction(*u)
            j, t = contraction(*v)
            check(actual == int(u == v)-(i == j)*s*t, "base exterior index")
    print("Exterior basis pairings in dimensions 3 through 7 passed")


def negative_index(matrix):
    """Exact symmetric elimination, allowing singular and isotropic blocks."""
    M = matrix
    index = 0
    while M:
        # A nonzero off-diagonal entry in a zero-diagonal matrix gives
        # a nonisotropic sum of two basis vectors.
        i = next((i for i in range(len(M)) if M[i][i]), None)
        if i is None:
            pair = next(((i, j) for i, j in combinations(range(len(M)), 2)
                         if M[i][j]), None)
            if pair is None:
                break
            i, j = pair
            M[i] = [a+b for a, b in zip(M[i], M[j])]
            for row in M:
                row[i] += row[j]
        pivot = M[i][i]
        index += int(pivot < 0)
        row = M.pop(i)
        row.pop(i)
        for k, entries in enumerate(M):
            value = entries.pop(i)
            if value:
                factor = Q(value, pivot)
                M[k] = [a-factor*b for a, b in zip(entries, row)]
    return index


def signature_deformation():
    # m=4,5,6. Use B = diag(1,...,1,0,...,0) of rank k, perturbed
    # by t(E01+E10), and X = diag(-1,10,...,10). Here c=0. Up to
    # positive scale the polynomial on X+sI is
    # (10+s)^(m-2) * (10+s+(k-1)(s-1)), independent of t.
    for m in range(4, 7):
        triples = [(2*a, 2*b, 2*c+1) for a, b in combinations(range(m), 2)
                   for c in range(m)]
        def entry(left, right, i, j):
            # -i * i^(m-3) / i^m = 1. Complete by the diagonal pairs of X.
            seq = left + tuple(a ^ 1 for a in right) + (2*i, 2*j+1)
            if len(set(seq)) < 8:
                return 0
            rest = [a for a in range(2*m) if a not in seq]
            if any(a ^ 1 not in rest for a in rest):
                return 0
            return wedge_sign(seq+tuple(rest))*prod(-1 if a == 0 else 10
                                                    for a in rest if a % 2 == 0)

        def slope(left, right):
            return entry(left, right, 0, 1) + entry(left, right, 1, 0)

        # Test extraction of the first pair from both surviving slope terms.
        # The factor i on E divided by i^(m-1) against i^(m-4) gives -1.
        def reduced(seq):
            if len(set(seq)) < 6:
                return 0
            rest = [a for a in range(2, 2*m) if a not in seq]
            if any(a ^ 1 not in rest for a in rest):
                return 0
            return -wedge_sign(seq+tuple(rest))*10**(m-4)

        for phi in triples:
            if min(phi) < 2:
                continue
            for i, j in product(range(1, m), repeat=2):
                h = (2*i, 2*j+1)
                check(slope(phi, (0,)+h) == reduced(phi+(3, 2*i+1, 2*j)),
                      "bar w2 slope sign")
            for i, j in combinations(range(1, m), 2):
                d = (2*i, 2*j)
                check(slope(phi, (1,)+d) == reduced(phi+(2, 2*i+1, 2*j+1)),
                      "w2 slope sign")

        diff = [[slope(u, v) for v in triples] for u in triples]
        base = [[0]*len(triples) for _ in triples]
        for k in range(1, m+1):
            check(10 > k-1, "interior in deformation test")
            base = plus(base, [[entry(u, v, k-1, k-1)
                                for v in triples] for u in triples])
            for t in ((0,) if k == 1 else (-1, 0, 1)):
                M = plus(base, scale(t, diff))
                check(M == transpose(M), "Hermitian exterior matrix")
                rank = k-int(t != 0)
                check(negative_index(M) <= m-int(rank == 1), "signature bound")
    print("Both exterior slope signs and rank deformations in dimensions 4 to 6 passed")


# Dense rational matrices, used only in small dimensions.
def transpose(A):
    return [list(row) for row in zip(*A)]


def plus(*args):
    return [[sum(entries) for entries in zip(*rows)] for rows in zip(*args)]


def scale(a, A):
    return [[a*v for v in row] for row in A]


def minus(A, B):
    return plus(A, scale(-1, B))


def times(A, *factors):
    for B in factors:
        cols = transpose(B)
        A = [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in A]
    return A


def det2(A):
    return A[0][0]*A[1][1]-A[0][1]*A[1][0]


def adj2(A):
    return [[A[1][1], -A[0][1]], [-A[1][0], A[0][0]]]


def inv2(A):
    return scale(Q(1, det2(A)), adj2(A))


def tr2(A):
    return A[0][0]+A[1][1]


def psd(A):
    """Symmetric Schur elimination including null rows."""
    if A != transpose(A):
        return False
    while A:
        pivot = A[0][0]
        if pivot < 0:
            return False
        if not pivot:
            if any(A[0]):
                return False
            A = [row[1:] for row in A[1:]]
        else:
            A = [[row[j]-Q(row[0]*A[0][j], pivot) for j in range(1, len(A))]
                 for row in A[1:]]
    return True


def conv(a, b):
    out = [0]*(len(a)+len(b)-1)
    for j, u in enumerate(a):
        for k, v in enumerate(b):
            out[j+k] += u*v
    return out


def near_root(A, r, unit):
    """Sum characteristic polynomials, then bracket the top zero exactly."""
    coeff = [0]*(2*r+1)
    best = float("inf")
    for word in product(range(r), repeat=len(A)):
        blocks = [[[0, 0], [0, 0]] for _ in range(r)]
        for a, color in zip(A, word):
            blocks[color] = plus(blocks[color], a)
        poly = [1]
        largest = 0
        for C in blocks:
            poly = conv(poly, [det2(C), -tr2(C), 1])
            gap = hypot(C[0][0]-C[1][1], 2*C[0][1])
            largest = max(largest, (tr2(C)+gap)/(2*unit))
        best = min(best, largest)
        coeff = [a+b for a, b in zip(coeff, poly)]

    grid = 1 << 32
    # Positive Taylor coefficients iff the shift exceeds every real root.
    # Shift the integer polynomial at unit*k/grid and clear denominators.
    def above(k):
        return all(sum(coeff[i]*comb(i, j)*(unit*k)**(i-j)*grid**(2*r-i)
                       for i in range(j, 2*r+1)) > 0 for j in range(2*r+1))

    lo, hi = 0, 2*grid
    check(not above(lo) and above(hi), "initial root bracket")
    while hi-lo > 1:
        mid = (lo+hi)//2
        if above(mid):
            hi = mid
        else:
            lo = mid
    check(not above(lo) and above(hi), "final root bracket")
    root = hi/grid
    a = max(map(tr2, A))/unit
    bound = (1+2*sqrt((r-1)*a)+(r-2)*a)/r
    check(best <= root+1e-12 and lo/grid <= bound+1e-12, "selection and (2)")
    print("r=%d, n=%d, best partition=%.9f, root upper=%.10f" %
          (r, len(A), best, root))
    return Q(hi, grid)


def frame_test(r, y=None, shifted=False, extra=False, offset=None):
    # Work in integer units, including at the certified near-root points.
    data = [(3, 4), (-4, 3), (5, 0), (0, 3), (0, 4)]
    if extra:
        data = data[:3]+[(0, 5), (4, 3), (-3, 4)]
    unit = 75 if extra else 50
    A = [[[a*a, a*b], [a*b, b*b]] for a, b in data]
    I = [[1, 0], [0, 1]]
    Z = scale(0, I)
    check(plus(*A) == scale(unit, I), "Parseval normalization")
    check(all(det2(C) == 0 and tr2(C) <= 25 for C in A), "rank and cap")
    if offset is not None:
        upper = near_root(A, r, unit)
        point = upper + offset
        mult = point.denominator
        A = [scale(mult, C) for C in A]
        y = unit*point.numerator
        unit *= mult
        check(offset > 0 and Q(y, unit)-upper == offset, "test distance")
    Y = scale(y, I)
    if shifted:
        # A non-scalar observation point and a non-isotropic frame.
        A.pop()
        Y = plus(Y, [[3, -2], [-2, 6]])
        check(psd(minus(Y, plus(*A))) and det2(minus(Y, plus(*A))) > 0,
              "interior for shifted test")
    indices = range(len(A))
    B = [scale(Q(1, r), U) for U in A]

    def omit(deleted):
        active = [i for i in indices if i not in deleted]
        K, coeffs = Z, [0]*(2*r+1)
        for word in product(range(r), repeat=len(active)):
            blocks = [Y]*r
            for i, j in zip(active, word):
                blocks[j] = minus(blocks[j], A[i])
            poly = [1]
            for C in blocks:
                poly = conv(poly, [det2(C), tr2(C), 1])
            coeffs = [x+v for x, v in zip(coeffs, poly)]
            K = plus(K, scale(prod(map(det2, blocks[1:])), adj2(blocks[0])))
        norm = r**len(active)
        check(all(c > 0 for c in coeffs), "Taylor certificate above roots")
        check(coeffs[1] == r*tr2(K), "trace derivative from all assignments")
        return Q(coeffs[0], norm), scale(Q(1, norm), K)

    P, K = omit(())
    if r == 3 and y == 49 and not shifted:
        check(P/50**(2*r) == Q(3343629121, 140625000000),
              "printed average polynomial certificate")
    check(det2(K) > 0 and K[0][0] > 0, "positive physical gradient")
    R = scale(1/P, K)
    Ri = inv2(R)
    w, V, t = [], [], []
    for i in indices:
        val, grad = omit((i,))
        w.append(val/P-1)
        V.append(minus(scale(1/P, grad), R))
        t.append(r*tr2(times(B[i], R)))
        check(t[i]+r*tr2(times(B[i], V[i])) == w[i], "trace identity (8)")
        check(t[i]*(1+w[i]) >= w[i]*(1+w[i]/r) >= 0, "one-factor inequality")

    second = {}
    for i in indices:
        second[i, i] = Z
    for i, j in combinations(indices, 2):
        val, grad = omit((i, j))
        second[i, j] = second[j, i] = minus(scale(1/P, grad), plus(R, V[i], V[j]))
        check(val/P >= 1+w[i]+w[j], "mixed auxiliary positivity")
    # All f_i simultaneously on a single color block. Symmetry gives every copy.
    M = [[0]*(2*len(A)) for _ in range(2*len(A))]
    for i, j in product(indices, repeat=2):
        block = minus(scale(Q(2*r-2, 2*r-1), times(V[i], Ri, V[j])),
                      second[i, j])
        for a, b in product(range(2), repeat=2):
            M[2*i+a][2*j+b] = block[a][b]
    check(psd(M), "strong block inequality (3)")
    # Also evaluate (3) without its strengthening, for the full set of columns.
    plain = [[0]*len(M) for _ in range(len(M))]
    for i, j in product(indices, repeat=2):
        block = minus(times(V[i], Ri, V[j]), second[i, j])
        for a, b in product(range(2), repeat=2):
            plain[2*i+a][2*j+b] = block[a][b]
    check(psd(plain), "direct block inequality (3)")
    H = plus(*(times(V[i], B[i]) for i in indices))
    chi = plus(*(times(B[i], second[i, j], B[j])
                 for i, j in product(indices, repeat=2)))
    delta = minus(times(transpose(H), Ri, H), chi)
    check(psd(delta) and tr2(delta) > 0, "nonzero Hodge slack")
    check(plus(*(times(plus(R, V[i]), B[i]) for i in indices))
          == minus(times(R, Y), I), "linear shear coefficient")
    rhs = Y
    for i in indices:
        corr = times(B[i], plus(R, scale(2, V[i])), B[i])
        check(corr == scale((2*w[i]-t[i])/r, B[i]), "diagonal correction")
        rhs = plus(rhs, scale(-1-w[i], B[i]), corr)
    residual = minus(Ri, rhs)
    check(psd(residual), "direct matrix inequality (5)")
    check(plus(rhs, delta) == Ri, "exact residual of (5)")
    cost = plus(*(scale(1+(1-Q(2, r))*w[i]+t[i]/r, B[i]) for i in indices))
    check(minus(Y, cost) == rhs, "color simplification (9)")
    if offset is None:
        print("r =", r, "Y (units 1/50) =", Y, "assignments =", r**len(A),
              "normalized average polynomial =", P/unit**(2*r))
    else:
        # Numerical diagnostics in the original Parseval units. The exact
        # Schur tests above also cover every complex test vector.
        def min_eigen(C):
            a, b, d = float(C[0][0]), float(C[0][1]), float(C[1][1])
            return (a+d-hypot(a-d, 2*b))/2

        vec = [(-1)**(j//2)*(j+1) for j in range(len(plain))]
        quad = sum(float(plain[i][j]*unit)*x*z
                   for i, x in enumerate(vec) for j, z in enumerate(vec))
        eig = min_eigen(scale(Q(1, unit), residual))
        check(quad >= -1e-9 and eig >= -1e-9, "numerical near-root (3), (5)")
        print("  offset=%.1e, (3) quadratic=%.7g, (5) min eigenvalue=%.7g"
              % (float(offset), quad, eig))


def patterns(k):
    """Canonical strings of labels in order of first appearance."""
    if k == 0:
        yield ()
    else:
        for prefix in patterns(k-1):
            for v in range(max(prefix, default=-1)+2):
                yield prefix+(v,)


def walk_moment(k):
    total = Poly(0)
    alpha = Poly("alpha")
    for rows in patterns(k):
        n = max(rows)+1
        for cols in patterns(k):
            if n+max(cols)+1 != k+1:
                continue
            edges = Counter(zip(rows, cols))
            edges.update(zip(rows[1:]+rows[:1], cols))
            if all(mult == 2 for mult in edges.values()):
                total += alpha**(n-1)*prod(Poly("tau%d" % j)
                                            for j in Counter(cols).values())
    return total


def moments():
    alpha = Poly("alpha")
    series = [Poly(1)]
    for k in range(1, 7):
        rhs = Poly(0)
        power = [Poly(1)]
        for j in range(1, k+1):
            power = conv(power, series)[:k]
            rhs += Poly("tau%d" % j)*alpha**(j-1)*power[k-j]
        series.append(rhs)
        actual = walk_moment(k)
        check(rhs == actual, "walk recurrence at order %d" % k)
        check(sum(actual.c.values()) == factorial(2*k)//(factorial(k)*factorial(k+1)),
              "tree count at order %d" % k)
    print("All leading walk patterns through moment six passed")


def main():
    check(0 < cap <= 232_000_000, "memory ceiling")
    check(resource.getrlimit(resource.RLIMIT_AS) == (cap, cap), "hard address limit")
    symbolic()
    rational_comparison()
    shear_algebra()
    exterior()
    signature_deformation()
    for r in (2, 3, 4):
        for y in (60, 49):
            frame_test(r, y)
        frame_test(r, 55, shifted=True)
    for r in range(2, 6):
        frame_test(r, offset=Q(1, 10000))
        frame_test(r, extra=True, offset=Q(1, 1000000))
    moments()
    print("Hard address-space limit in bytes =", cap)
    print("Peak RSS in KiB on Linux =", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print("PASS,", checks, "checks, 0 failures")


if __name__ == "__main__":
    main()

