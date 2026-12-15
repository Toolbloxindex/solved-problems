#!/usr/bin/env python3
"""Exact finite-size gap certificates. Run with Python 3 on Linux. No packages."""
import resource

# Bound the whole address space, including any code imported below.
LIMIT = 220_000_000
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
cap = min([LIMIT] + [v for v in (soft, hard) if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from math import comb, lcm
from collections import defaultdict


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


class K:
    """An element of Q(sqrt(D)) in the positive embedding. One D per run of check."""
    D = None
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)

    def __bool__(self):
        return bool(self.a or self.b)

    def __add__(self, y):
        if not isinstance(y, K):
            if not isinstance(y, (int, F)):
                return NotImplemented
            y = K(y)
        return K(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.a, -self.b)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if not isinstance(y, K):
            if not isinstance(y, (int, F)):
                return NotImplemented
            return K(self.a * y, self.b * y)
        return K(self.a*y.a + self.D*self.b*y.b, self.a*y.b + self.b*y.a)

    __rmul__ = __mul__

    def __truediv__(self, y):
        if isinstance(y, K):
            norm = y.a*y.a - self.D*y.b*y.b
            return (self * K(y.a, -y.b)) / norm
        return K(self.a/y, self.b/y)

    def positive(self):
        a, b = self.a, self.b
        if not b:
            return a > 0
        if b > 0:
            return a >= 0 or self.D*b*b > a*a
        return a > 0 and a*a > self.D*b*b


class Poly:
    """Dense polynomial in r with coefficients in K, stored lowest power first."""
    __slots__ = ("v",)

    def __init__(self, *values):
        v = [x if isinstance(x, K) else K(x) for x in values]
        while v and not v[-1]:
            v.pop()
        self.v = tuple(v)

    def __bool__(self):
        return bool(self.v)

    def __add__(self, y):
        if not isinstance(y, Poly):
            y = Poly(y)
        a, b = self.v, y.v
        if len(a) < len(b):
            a, b = b, a
        return Poly(*(x+b[i] if i < len(b) else x for i, x in enumerate(a)))

    __radd__ = __add__

    def __neg__(self):
        return Poly(*(-x for x in self.v))

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if not isinstance(y, Poly):
            return Poly(*(x*y for x in self.v))
        if not self or not y:
            return Poly()
        v = [K()] * (len(self.v) + len(y.v) - 1)
        for i, a in enumerate(self.v):
            for j, b in enumerate(y.v):
                v[i+j] = v[i+j] + a*b
        return Poly(*v)

    __rmul__ = __mul__

    def bernstein(self, j, degree):
        # Coefficient of B_{j,degree}(2r) on the full interval 0 <= r <= 1/2.
        require(len(self.v) <= degree+1, "Bernstein degree too low")
        return sum((c * F(comb(j,i), 2**i * comb(degree,i))
                    for i,c in enumerate(self.v[:j+1])), K())


@lru_cache(None)
def word_key(w):
    """Minimum over translations, reflection, adjoint, allowed swaps and contractions."""
    require(bool(w), "unexpected scalar word")
    todo, seen = [w], {w}
    while todo:
        a = todo.pop()
        for i in range(len(a)-1):
            if a[i] == a[i+1]:
                v = a[:i] + a[i+1:]
            elif abs(a[i]-a[i+1]) >= 2:
                v = a[:i] + (a[i+1], a[i]) + a[i+2:]
            else:
                continue
            if v not in seen:
                seen.add(v)
                todo.append(v)
    low, high = min(w), max(w)
    return min((v for a in seen for b in (a, a[::-1])
                for v in (tuple(x-low for x in b), tuple(high-x for x in b))),
               key=lambda v: (len(v), v))


def model(n):
    r = Poly(0, 1)
    one = Poly(1)
    if n == 4:
        z = K(0, 1)  # 2 cos(pi/4)
        scale = 1+r
        a = -F(3, 4)*scale
        b = Poly(z-1) - F(3, 4)*(1+2*r)
        w, coeff = [1, z, 1], [a, b, a]
        free = {(1, 1): F(8, 5)*scale*scale}
    elif n == 5:
        z = K(F(1, 2), F(1, 2))  # 2 cos(pi/5)
        scale = one
        a = (4*r-6)*F(1, 5)
        b = (z-1)+(1+r)*a
        w, coeff = [1, z, z, 1], [a, b, b, a]
        positions = [(1,1), (2,2), (3,2), (3,1), (7,2),
                     (8,6), (6,3), (6,2), (7,0), (7,6)]
        rows = [
            [316,237,-97,-107,-215,-300,271,-106,49,-165],
            [206,235,-126,-110,-171,-237,163,-113,65,-68],
            [154,187,-87,-78,-116,-187,123,-84,122,-103],
        ]
        x = 4*r
        free = {ij: ((x-1)*(x-2)*u - 2*x*(x-2)*v + x*(x-1)*w0)*F(1,200)
                for ij, (u,v,w0) in zip(positions, zip(*rows))}
    else:
        raise ValueError(n)
    c = scale - a + r*b
    pad = [Poly()] + coeff + [Poly()]
    for i, wi in enumerate(w):
        require(not (c+pad[i+1]-r*(pad[i]+pad[i+2])-wi*scale), "sine matching")
        require(not (z*wi - (w[i-1] if i else 0) -
                     (w[i+1] if i+1 < len(w) else 0)), "path eigenvector")
    X = {(): c, **{(i,): v for i, v in enumerate(coeff)}}
    C = (z/2)*sum(wi*wi for wi in w)*scale*scale
    return r, z, X, C, free


def residual(n):
    """Construct the Gram matrix by coefficient matching, verify the full polynomial."""
    k = n-1
    r, z, X, C, free = model(n)
    g = 1-z*r
    # Residual before the Gram subtraction, summed over windows and both orientations.
    rem = defaultdict(Poly)
    rem[(0,)] = 2*r*C
    for d in range(1, k):
        rem[(0,d)] = 2*C
    for i,j in product(range(k), repeat=2):
        for u,v in product(X, repeat=2):
            key = word_key(u[::-1]+(i,j)+v)
            rem[key] -= X[u]*X[v]*(1-g if i == j else 1)

    words = [(i,j) for i in range(k) for j in range(k) if abs(i-j) == 1]
    words += [(i,j) for i in range(k) for j in range(i+2,k)]
    basis = [{(i,j): Poly(1), (i,): r} if abs(i-j) == 1 else {(i,j): Poly(1)}
             for i,j in words]
    m = len(words)
    rev = []
    for i,j in words:
        u,v = k-1-i, k-1-j
        rev.append(words.index((v,u) if v < u-1 else (u,v)))
    require(all(rev[rev[i]] == i for i in range(m)), "bad reflection")
    M = [[Poly() for _ in range(m)] for _ in range(m)]
    pivots = {}
    seen = set()
    for i in range(m):
        for j in range(i+1):
            if (i,j) in seen:
                continue
            orbit = sorted({(i,j), (j,i), (rev[i],rev[j]), (rev[j],rev[i])})
            seen.update(orbit)
            col = defaultdict(Poly)
            for s,t in orbit:
                for u,v in product(basis[s], basis[t]):
                    col[word_key(u[::-1]+v)] += basis[s][u]*basis[t][v]
            key = word_key(words[i][::-1]+words[j])
            require(not (col[key]-len(orbit)), "leading multiplicity")
            require(all(len(a)<len(key) for a in col if a != key), "triangular order")
            if (i,j) in free:
                val = free.pop((i,j))
                for s,t in orbit:
                    M[s][t] = val
                for a,p in col.items():
                    rem[a] -= val*p
            else:
                require(key not in pivots, "duplicate pivot")
                pivots[key] = (orbit, col)
    require(not free and len(seen) == m*m, "incomplete Gram data")
    for key in sorted(pivots, key=len, reverse=True):
        orbit, col = pivots[key]
        val = rem[key]*F(1,len(orbit))
        for s,t in orbit:
            M[s][t] = val
        for a,p in col.items():
            rem[a] -= val*p
    require(all(not v for v in rem.values()), "unmatched word coefficient")
    # Repeat the identity directly with all ordered entries. No orbit multiplicities here.
    direct = defaultdict(Poly)
    direct[(0,)] -= 2*r*C
    for d in range(1,k):
        direct[(0,d)] -= 2*C
    for u,v in product(X, repeat=2):
        for i in range(k):
            direct[word_key(u[::-1]+(i,)+v)] -= g*X[u]*X[v]
            for j in range(k):
                direct[word_key(u[::-1]+(i,j)+v)] += X[u]*X[v]
    for i,j in product(range(m), repeat=2):
        require(not (M[i][j]-M[j][i]), "Gram asymmetry")
        for u,v in product(basis[i], basis[j]):
            direct[word_key(u[::-1]+v)] += M[i][j]*basis[i][u]*basis[j][v]
    require(all(not v for v in direct.values()), "ordered expansion mismatch")
    return M, len(direct), len(pivots)


def positive_definite(A):
    """Exact Schur complements with positive pivots."""
    while A:
        a = A[0][0]
        if not a.positive():
            return False
        A = [[A[i][j] - A[i][0]*A[0][j]/a for j in range(1,len(A))]
             for i in range(1,len(A))]
    return True


def check(n, degree):
    K.D = {4: 2, 5: 5}[n]
    M, count, pivots = residual(n)
    deg = max(len(p.v)-1 for row in M for p in row)
    require(deg == degree, "unexpected Gram degree")
    for j in range(degree+1):
        A = [[p.bernstein(j, degree) for p in row] for row in M]
        require(positive_definite(A), f"n={n} Bernstein index {j}")
    print(f"n={n}  words={count}  pivots={pivots}  Gram={len(M)}x{len(M)}  "
          f"degree={deg}  positive Bernstein matrices={degree+1}")


# The scalar part of the proof. k is the number of bonds.
C = F(497, 500)
EPS = F(1, 100000)


def mass(k):
    return F(k*(k+1)*(k+2), 6)


def threshold(k, b):
    return (k-2*b+b*b/2)/(mass(k)-2*b*k+b*b)


def benchmark(k):
    return (k-F(1,k))/(mass(k)-1)


# Fixed rational parameters from the paper. Keeping these choices preserves
# all the thresholds when the endpoint cross term is bounded by E in (8').
NUMERATORS = (
    485, 472, 459, 445, 431, 419, 406, 395, 384, 374, 365, 356, 348, 340, 332, 325, 319, 313,
    307, 301, 296, 291, 286, 281, 277, 273, 269, 265, 261, 258, 254, 251, 248, 245, 242, 239,
    236, 233, 231, 228, 226, 224, 221, 219, 217, 215, 213, 211, 209, 207, 205, 204, 202,
)


def cubic(k):
    w = [i*(k+1-i) for i in range(1, k+1)]
    q = [sum(x*y for x,y in zip(w, w[d:])) for d in range(k+1)]
    A, B, U = mass(k), q[1], q[1]-q[2]
    require(sum(w) == A == q[0]-B, "parabolic normalization")
    require(all(x>y for x,y in zip(q, q[1:])), "parabolic correlations")
    require(0 < B <= A*k*k and U == F(k*(k-1)*(k+2), 2), "weight bounds")
    L = F(1,k-1)
    for d in range(2,k):
        v = F(w[d], 2*(k-1))
        L += 2*((k-d)*(1-v)**2 + (d-1)*v*v)/(B-q[d])
    # Compute the same weighted sum of squared entries directly from the rows.
    L2 = F(0)
    for i in range(k):
        for sign in (-1, 1):
            near = int(0 <= i+sign < k)
            L2 += F(2*near, (2*(k-1))**2)
            for d in range(2,k):
                coeff = int(0 <= i+sign*d < k) - near*F(w[d],2*(k-1))
                L2 += coeff**2/(B-q[d])
    require(L2 == L, "endpoint coefficient norm")
    j = NUMERATORS[k-5]
    b = F(j,1000)
    t = threshold(k, b)
    cost = b*b*L + (2*b+b*b*t)*(k-1)/U
    require(cost <= t, f"corrected absorption (11), k={k}")
    # Check the slope and constant in the affine expansion in g.
    for g in (t,F(1)):
        const = k-g*A-2*b*(1-g*k)+b*b*(F(1,2)-g)
        require(const == -(A-2*b*k+b*b)*(g-t), "cubic constant")
        ecoeff = g*B-(2*b+g*b*b)*(k-1)+b*b
        require(ecoeff <= g*B+b*b and g*B+b*b > 0, "denominator in (2)")
        require(b*b*L+(2*b+b*b*g)*(k-1)/U <= g, "absorption on interval")
    require(A-2*b*k+b*b > 0 and b*b*(k-1) < U, "monotonicity")
    require(0 < t < min(benchmark(k), C*k/A), "strict threshold comparison")
    return j, t


def sqrt_upper(x):
    from math import isqrt
    require(x >= 0, "negative radicand")
    scale = 10**9
    y = F(1+isqrt(x.numerator*scale**2//x.denominator), scale)
    require(y*y >= x and y > 0, "invalid root bound")
    return y


def check_geometry(k, u, p):
    """Count the sites in the translated windows used in (13) through (15)."""
    length = k-u
    start = [a for s in range(1,p+1) for a in (u+s,-s)]
    # Use zero-based indices. Work on the smallest ring in the theorem.
    m = 2*k + 2
    hits = [0]*k
    boundary = [0]*k
    jumps = [0]*m
    for a in start:
        overlap = min(k,a+length)-max(0,a)
        require(overlap == length-max(-a,a-u), "intersection length")
        for i in range(k):
            hits[i] += (a <= i < a+length)
            boundary[i] += (i == a-1 or i == a+length)
        jumps[(-a)%m] += 1
        jumps[(k-a)%m] -= 1
    require(min(hits) >= p and sum(t < 2*p for t in hits) <= 2*(u+p),
            "coverage count")
    require(max(boundary) == 1 and sum(boundary) == 2*p, "adjacent positions")
    # Weights of 2p times the averaged operator, with the unused gap placed
    # at index k+p. Check that the signed differences have the stated norm.
    require(sum(d*d for d in jumps) == 4*p, "first differences")
    avg = [0]*m
    for i in range(k+p+1, k+p+1+m):
        avg[i%m] = avg[(i-1)%m] + jumps[i%m]
    require(min(avg) == 0 and max(avg) == 2*p and sum(avg) == 2*p*k,
            "averaged weights")
    require(all(avg[i] == avg[(length-1-i)%m] for i in range(m)), "centering")
    radial = [avg[(length//2+i)%m] for i in range(m//2)]
    require(all(x>=y for x,y in zip(radial,radial[1:])), "unimodality")
    mixed = sum((i+1)*(length-i)*(2*avg[i]-avg[i-1]-avg[i+1])
                for i in range(length))
    require(mixed == 2*p*(length-p-1), "mixed first differences")


def check_witness():
    """Direct check on five qubits, separate from the universal Gram certificate."""
    K.D = 5
    q = F(9,10)
    r = q/(1+q*q)
    g = 1 - K(F(1,2),F(1,2))*r
    H = [[F(0) for _ in range(32)] for _ in range(32)]
    for i in range(4):
        for state in range(32):
            if (state >> i) & 3:
                continue
            col = [(state+(2 << i), F(1)), (state+(1 << i), -q)]
            for a,x in col:
                for b,y in col:
                    H[a][b] += x*y/(1+q*q)
    # H(H-gI) is positive semidefinite. Count zero pivots as well.
    A = [[sum(x*y for x,y in zip(H[i],H[j])) - g*H[i][j]
          for j in range(32)] for i in range(32)]
    rank = 0
    for i in range(32):
        pivot = A[i][i]
        if not pivot:
            require(not any(A[i][i:]), "zero pivot with a nonzero row")
            continue
        require(pivot.positive(), "open witness gap")
        rank += 1
        for j in range(i+1,32):
            if A[j][i]:
                factor = A[j][i]/pivot
                for l in range(i+1,32):
                    A[j][l] = A[j][l] - factor*A[i][l]
    require(rank == 22, "open witness multiplicity")
    # Construct the extremal eigenvector in the one-excitation subspace.
    z = K(F(1,2),F(1,2))
    w = [K(1), z, z, K(1)]
    vec = [K() for _ in range(32)]
    for i,wi in enumerate(w):
        vec[2 << i] += wi
        vec[1 << i] -= q*wi
    require(any(vec) and all(not (sum(x*y for x,y in zip(row,vec))-g*vi)
                             for row,vi in zip(H,vec)), "open eigenvector")
    require(1-2*r == F(1,181), "periodic witness value")
    print("XXZ q=9/10  exact five-qubit lower bound and matching eigenvector passed")


def shift_check(k, tail=False):
    # For the tail k denotes its lower endpoint. All bounds below then hold
    # simultaneously for every integer at least k.
    h = F(1,k)
    a = (1+h)*(1+2*h)/6
    v = a*((1-C)/C+EPS)
    D = (1+h)/2 + F(1,5)
    if tail:
        b = 5*v
        p_lo, p_hi = F(1,18)-h/2, F(1,18)+h/2
        y_lo, y_hi = F(1,18), p_hi+h
        z = b+y_hi/2
    else:
        b = (5*v*k//1)*h
        p_lo = p_hi = ((k+9)//18)*h
        y_lo = y_hi = p_hi+h
        z = (b+y_hi/2)/(1+2*h)
    require(0 < p_lo and 2*(b + p_hi) < 1 and b+h < 1, "window geometry")
    if not tail:
        for u in range(int(k*b)+1):
            check_geometry(k,u,int(k*p_lo))
    lower = 2*C-1-6*C*z-2*C*EPS
    upper = (1-y_lo)/2 + EPS*a + sqrt_upper(v*(1/(2*p_lo)+EPS))
    energy = 2*upper-1+(p_hi+b)/2+sqrt_upper(D)+D/(2*p_lo)-lower**2
    if tail:
        require(lower > F(39,50) and upper < F(57,100) and energy < F(69,10),
                "rational tail enclosure")
    margin = (lower-upper)**2-(1-C+C*EPS)*energy
    require(lower > upper > 0 and energy > 0 and margin > 0, f"shift inequality k={k}")
    return margin


def check_scalar():
    # Sharp cases and the comparison with the four-site formula at g=1/2.
    for n,D,z in [(4,2,K(0,1)), (5,5,K(F(1,2),F(1,2)))]:
        K.D = D
        t = 1-z/2
        k = n-1
        require(t.positive() and (C*k/mass(k)-t).positive(), "sharp case")
        require((benchmark(k)-t).positive(), "endpoint comparison")
        if n == 4:
            # 1 - 1/sqrt(2) > (9 - 3 sqrt(5))/8 iff 3 sqrt(5) > 1+4 sqrt(2)
            require((45-(1+4*z)*(1+4*z)).positive(), "four-site slope improvement")
        else:
            require(benchmark(k) == F(15,76), "five-site prior")
            # At q=9/10 the exact local gap is 1-90*z/181.
            gap = 1-F(90,181)*z
            require((gap-t).positive() and (benchmark(k)-gap).positive(), "XXZ witness")
    # Verify the exact elementary consistency tests on all short lengths.
    require(len(NUMERATORS) == 53, "parameter count")
    small = [cubic(k) for k in range(5,58)]
    require([t for j,t in small[:3]] == [F(331809,2430818), F(53827,526654),
                                         F(12374681,155569362)], "tabulated thresholds")
    print("Cubic numerators for k=5..57", " ".join(str(j) for j,t in small))
    print("First three cubic thresholds", " ".join(str(t) for j,t in small[:3]))
    margins = [shift_check(k) for k in range(58,400)]
    require(min(margins) > F(1,200) and margins.index(min(margins))+58 == 196,
            "finite margin summary")
    tail = shift_check(400, tail=True)
    require(min(margins+[tail]) > F(1,10000), "margin lower bound")
    # (1-1/k^2)/(1-1/A) > C on the tail of the threshold table.
    require(1-F(1,58**2) > C, "strict comparison at long lengths")
    print("Shift estimates passed for 58..399 and the entire tail k>=400")


def matrix_sum(*terms):
    """Integer numerator of a linear combination, with a positive common scale."""
    den = lcm(*(c.denominator for c,a in terms))
    n = len(terms[0][1])
    out = [[0]*n for _ in range(n)]
    for c,a in terms:
        scale = c.numerator*(den//c.denominator)
        if scale:
            for row,src in zip(out,a):
                for i,x in enumerate(src):
                    if x:
                        row[i] += scale*x
    return out, den


def matmul(a,b):
    n = len(a)
    out = [[0]*n for _ in range(n)]
    sparse = [[(j,x) for j,x in enumerate(row) if x] for row in b]
    for row,dst in zip(a,out):
        for i,x in enumerate(row):
            if x:
                for j,y in sparse[i]:
                    dst[j] += x*y
    return out


def zero_form(label,*terms):
    a,_ = matrix_sum(*terms)
    require(not any(map(any,a)),label)


def positive_form(label,*terms):
    """Exact PSD test by fraction-free symmetric elimination, allowing null rows."""
    a,_ = matrix_sum(*terms)
    n = len(a)
    require(all(a[i][j] == a[j][i] for i in range(n) for j in range(i)),label)
    prev = 1
    for i in range(n):
        diag = a[i][i]
        require(diag >= 0,label)
        if not diag:
            require(not any(a[i][i:]),label)
            continue
        for j in range(i+1,n):
            x = a[i][j]
            for t in range(j,n):
                quotient,rem = divmod(diag*a[j][t] - x*a[i][t],prev)
                require(not rem, "inexact Schur division")
                a[j][t] = quotient
        prev = diag


def ring_test(colors, excitations, p, q):
    """Check forms (6), (7), (8') on entire invariant subspaces of a ring.

    Each bond projects onto the span of p|ab> - q|ba> for a<b. Matrices
    are stored as integers with the factors d=p^2+q^2 displayed explicitly.
    """
    m,k = 12,5
    basis = []
    for sites in combinations(range(m),excitations):
        for labels in ([(1,)*excitations] if colors == 2 else [(1,2),(2,1)]):
            state = [0]*m
            for i,c in zip(sites,labels):
                state[i] = c
            basis.append(tuple(state))
    n = len(basis)
    index = {x:i for i,x in enumerate(basis)}
    d = p*p+q*q
    proj = []
    for i in range(m):
        j = (i+1)%m
        a = [[0]*n for _ in basis]
        for s,x in enumerate(basis):
            if x[i] < x[j]:
                y = list(x)
                y[i],y[j] = y[j],y[i]
                t = index[tuple(y)]
                a[s][s],a[t][t] = p*p,q*q
                a[s][t] = a[t][s] = -p*q
        zero_form("projector", (1,matmul(a,a)),(-d,a))
        proj.append(a)
    require(matmul(proj[0],proj[1]) != matmul(proj[1],proj[0]),"commuting test")
    for j in range(2,m-1):
        require(matmul(proj[0],proj[j]) == matmul(proj[j],proj[0]),"distant commutation")
    rotations = [[index[x[-r:]+x[:-r]] for x in basis] for r in range(m)]

    def cyclic(a):
        out = [[0]*n for _ in basis]
        for i,row in enumerate(a):
            for j,x in enumerate(row):
                if x:
                    for shift in rotations:
                        out[shift[i]][shift[j]] += x
        return out

    def total(terms):
        a,den = matrix_sum(*terms)
        require(den == 1,"integer scale")
        return a

    H = cyclic(proj[0])
    E = matmul(H,H)
    Rj = [cyclic(matmul(proj[0],a)) for a in proj]
    R = total([(1,a) for a in Rj[2:-1]])
    zero_form("correlation sum",(1,E),(-d,H),(-1,Rj[1]),(-1,Rj[-1]),(-1,R))
    zero_form("ring closure",(1,H),(-1,total([(1,a) for a in proj])))
    # Within each fixed exterior configuration the common kernel is a line.
    # An adjacent swap from ab to ba (a<b) multiplies amplitudes by p/q.
    groups = defaultdict(list)
    for i,x in enumerate(basis):
        groups[x[k+1:]].append(i)
    vectors = []
    for group in groups.values():
        inv = [sum(basis[i][a] > basis[i][b] for a,b in combinations(range(k+1),2))
               for i in group]
        v = [p**t*q**(max(inv)-t) for t in inv]
        vectors.append((group,v,sum(z*z for z in v)))
    scale = lcm(*(norm for group,v,norm in vectors))
    G = [[int(i==j)*scale for j in range(n)] for i in range(n)]
    for group,v,norm in vectors:
        for i,s in zip(group,v):
            for j,t in zip(group,v):
                G[i][j] -= (scale//norm)*s*t
    K0 = total([(1,a) for a in proj[:k]])
    zero_form("support", (1,matmul(G,K0)),(-scale,K0))
    zero_form("support projection", (1,matmul(G,G)),(-scale,G))
    w = [(i+1)*(k-i) for i in range(k)]
    Q = [sum(x*y for x,y in zip(w,w[j:])) for j in range(k)]
    B,U = Q[1],Q[1]-Q[2]
    S = total(list(zip(w,proj)))
    diff = total([(d,G),(-scale,S)])
    V = cyclic(matmul(diff,diff))
    N = cyclic(G)
    W = total([(B-(Q[r] if r<k else 0),Rj[j])
               for j in range(2,m-1) for r in [min(j,m-j)]])
    # H/d is the normalization form. E, R, W, D and M2 carry scale d^2.
    zero_form("(6)", (F(1,scale),N),(-mass(k)/d,H),(F(B,d*d),E),
              (F(-1,d*d),W),(F(-1,(d*scale)**2),V))
    positive_form("W >= UR",(1,W),(-U,R))
    positive_form("R >= 0",(1,R))
    D = total([(k-1-max(0,k-min(j,m-j)),Rj[j]) for j in range(2,m-1)])
    M2local = matmul(K0,K0)
    zero_form("(7) first moment",(1,cyclic(K0)),(-k,H))
    zero_form("(7) second moment",(1,cyclic(M2local)),(-d,H),(1-k,E),(1,D))
    positive_form("(7) lower",(1,D))
    positive_form("(7) upper",(k-1,R),(-1,D))
    L = F(1,k-1)
    for j in range(2,k):
        v = F(w[j],2*(k-1))
        L += 2*((k-j)*(1-v)**2+(j-1)*v*v)/(B-Q[j])
    M3 = cyclic(matmul(K0,M2local))
    # Check the actual endpoint cross terms, including the case R=0, E>0.
    endpoints = total([(1,proj[0]),(1,proj[k-1])])
    cross = total([(1,cyclic(matmul(endpoints,K0))),(-d,H)])
    near = total([(1,Rj[j]) for j in range(2,k)]+[(1,Rj[m-j]) for j in range(2,k)])
    zero_form("endpoint identity",(1,cross),(-1,E),(1,R),(-1,near))
    positive_form("cross <= E",(1,E),(-1,cross))
    if excitations == 1:
        zero_form("one-excitation R",(1,R))
        zero_form("one-excitation cross",(1,cross),(-1,E))
        require(sum(map(sum,E)) > 0, "positive uniform-mode energy")
    positive_form("(8')",(F(1,2*d),H),(F(1,d*d),E),
                  (L/(d*scale)**2,V),(L/(d*d),W),(F(-1,d**3),M3))
    print(f"12-site ring d_local={colors}, excitations={excitations}, dimension={n}: "
          "exact operator checks (6), (7), (8') passed")


def check_rings():
    ring_test(2,1,10,9)
    ring_test(2,2,1,1)
    ring_test(3,2,1,1)


if __name__ == "__main__":
    check(4, 3)
    check(5, 6)
    check_witness()
    check_scalar()
    check_rings()
    require(resource.getrlimit(resource.RLIMIT_AS)[1] <= LIMIT, "address space cap")
    print("PASS  0 failures")
