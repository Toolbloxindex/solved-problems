"""Exact certificates for PROOF.md. All indices inside the code start at zero."""
from fractions import Fraction as F
from itertools import accumulate, combinations
from math import gcd, lcm, comb


def check(ok):
    if not ok:
        raise ArithmeticError("certificate failure")


# Short rows are completed by repeating their last entry.
TESTS = {
    4: (
        (1, 1, 0),
        (1,),
        (5, 5, 3, 1),
        (7, 7, 2, 0),
        (5, 4, 3, 0),
        (7, 7, 1, 0),
    ),
    5: (
        (1, 1, 0),
        (1,),
        (5, 4, 3, 1, 0),
        (5, 5, 2, 1),
        (4, 4, 1, 0),
        (9, 8, 5, 0),
        (7, 5, 5, 0),
        (10, 9, 4, 0),
        (8, 8, 1, 0),
    ),
    6: (
        (1, 1, 0),
        (1,),
        (5, 4, 3, 2, 1, 0),
        (5, 4, 2, 1, 1, 0),
        (5, 5, 3, 1),
        (5, 5, 2, 1, 0),
        (10, 7, 7, 0),
        (9, 9, 1),
        (7, 7, 3, 0),
        (5, 5, 1, 0),
        (10, 10, 1, 0),
        (10, 9, 4, 0),
        (2, 2, 1),
        (7, 6, 4, 0),
        (10, 10, 3, 0),
        (20, 20, 1, 0),
    ),
    7: (
        (1, 1, 0),
        (1,),
        (5, 4, 3, 3, 1, 0),
        (5, 4, 2, 1),
        (5, 5, 2, 1, 1, 0),
        (5, 4, 4, 1, 1, 1, 0),
        (9, 9, 1),
        (8, 8, 1, 0),
        (10, 9, 4, 0),
        (10, 7, 7, 0),
        (5, 3, 3, 2),
        (2, 2, 1),
        (7, 6, 4, 0),
        (7, 7, 2, 0),
        (5, 5, 1, 0),
        (14, 14, 1, 0),
        (28, 28, 1, 0),
    ),
    8: (
        (1, 1, 0),
        (1,),
        (5, 4, 3, 3, 2, 1, 0),
        (5, 4, 3, 2, 1),
        (5, 4, 2, 1),
        (5, 5, 2, 2, 1),
        (5, 5, 2, 1, 1, 1, 1, 0),
        (5, 5, 2, 1, 1, 1, 0),
        (4, 4, 2, 1, 0),
        (10, 10, 1),
        (10, 9, 5, 0),
        (9, 9, 2, 0),
        (10, 10, 1, 0),
        (4, 3, 3, 1, 0),
        (4, 3, 2),
        (7, 5, 5, 0),
        (13, 13, 4),
        (5, 4, 3, 0),
        (9, 8, 3, 0),
        (7, 7, 2, 0),
        (6, 6, 1, 0),
        (20, 20, 1, 0),
        (40, 40, 1, 0),
    ),
    9: (
        (1, 1, 0),
        (1,),
        (5, 4, 3, 3, 2, 1, 1, 0),
        (5, 5, 3, 2, 1),
        (5, 5, 3, 2, 1, 1, 1, 1, 0),
        (5, 4, 2, 1, 1, 1, 1, 1, 0),
        (5, 5, 3, 1, 1, 0),
        (10, 10, 1),
        (5, 3, 3, 1),
        (9, 8, 5, 0),
        (5, 5, 2, 1, 0),
        (5, 4, 4, 1, 0),
        (14, 14, 1, 0),
        (15, 15, 1),
        (5, 5, 1, 0),
        (7, 7, 1, 0),
        (10, 9, 4, 0),
        (4, 4, 2, 1),
        (4, 3, 3, 2),
        (10, 7, 7, 0),
        (7, 7, 1),
        (5, 5, 2, 1),
        (13, 13, 4),
        (9, 9, 2),
        (12, 12, 7),
        (10, 10, 3, 0),
        (7, 7, 3),
        (5, 4, 3, 0),
        (28, 28, 1, 0),
    ),
    10: (
        (1, 1, 0),
        (1,),
        (5, 4, 3, 3, 2, 1, 1, 1, 0),
        (5, 4, 2, 2, 1),
        (5, 5, 2, 1, 1, 1, 1, 1, 0),
        (5, 4, 4, 1),
        (9, 9, 1),
        (10, 10, 1),
        (5, 5, 2, 1, 0),
        (4, 4, 1, 0),
        (15, 15, 1),
        (7, 7, 1, 0),
        (20, 20, 1, 0),
        (10, 9, 4, 0),
        (5, 4, 3, 1, 0),
        (5, 5, 2, 1, 1, 1, 1, 1, 1, 0),
        (3, 3, 1, 0),
        (5, 5, 1, 1, 1, 0),
        (9, 9, 1, 0),
        (14, 14, 1, 0),
        (10, 10, 1, 0),
        (5, 4, 3, 0),
        (5, 5, 2, 1),
        (5, 4, 3, 1),
        (4, 3, 3, 2),
        (11, 11, 5),
        (3, 3, 2),
        (8, 7, 4, 0),
        (5, 5, 1, 1, 0),
        (4, 4, 1),
        (7, 7, 1),
        (3, 3, 1),
        (5, 5, 1),
        (8, 8, 1),
        (10, 10, 3, 0),
        (15, 15, 2),
        (7, 5, 5, 0),
        (13, 13, 5),
        (7, 7, 2),
    ),
}


TESTS[10] += tuple((i, i, 8) for i in range(24, 33)) + (
    (22, 22, 2, 2, 2, 1, 0), (10, 10, 2, 1), (41, 41, 8, 0),
    (71, 71, 16), (40, 40, 1, 0), (21, 21, 5)
)


def outside():
    sides = [[], [], [], []]
    for i in range(100):
        z, D, a = int(i > 44), int(i == 44), int(i < 44)
        rest = i if i < 44 else (99-i if i > 44 else 0)
        for side, w in zip(sides, (2*z-15*D, 13*D-2*z, 7*z-5*a, 50*rest-z)):
            side.append(w)
    return sides


def row(x, m):
    x = x + (x[-1],) * (m - len(x))
    check(len(x) == m and min(x) >= 0 and max(x) > 0)
    # Spectrum of the partial transpose of the rank one projector.
    w = sorted([-x[i]*x[j] for i in range(m) for j in range(i)]
               + [x[i]*x[j] for i in range(m) for j in range(i+1)])
    check(sum(w) == sum(t*t for t in x))
    return tuple(accumulate(w))


def dot(v, a):
    return sum(k*a[i] for i, k in v)


def primitive(items):
    g = gcd(*(k for i, k in items))
    check(g > 0)
    return tuple(sorted((i, k//g) for i, k in items if k))


def section(B, cols):
    # Nonnegative orthant intersected with homogeneous equations.
    rays = [(1 << j, {j: 1}) for j in cols]
    for a in B:
        pos, neg, flat = [], [], []
        for mask, v in rays:
            t = dot(v.items(), a)
            if t > 0:
                pos.append((mask, v, t))
            elif t < 0:
                neg.append((mask, v, -t))
            else:
                flat.append((mask, v))
        new = flat[:]
        for u, v, f in pos:
            for z, y, g in neg:
                w = u | z
                if any(t & w == t and t != u and t != z for t, _ in rays):
                    continue
                h = {i: g*k for i, k in v.items()}
                for i, k in y.items():
                    h[i] = h.get(i, 0) + f*k
                new.append((w, dict(primitive(list(h.items())))))
        rays = new
    return rays


def incident(v, active, cut):
    # Free the positive coordinates of v. Other gaps and active slacks
    # are nonnegative. Put the new cut at equality.
    K = [i for i, k in v]
    p, q = len(K), len(cut)
    B = [list(cut) + [0]*len(active)]
    for j, a in enumerate(active):
        b = list(a) + [0]*len(active)
        b[q+j] = -1
        B.append(b)
    for k, i in enumerate(K):
        j = next(j for j in range(k, len(B)) if B[j][i])
        B[k], B[j] = B[j], B[k]
        a = B[k]
        if a[i] < 0:
            a = B[k] = [-z for z in a]
        for j, b in enumerate(B):
            if k != j and b[i]:
                z = [a[i]*x - b[i]*y for x, y in zip(b, a)]
                g = gcd(*z)
                B[j] = [x//g for x in z] if g > 1 else z
    den = lcm(*(b[i] for b, i in zip(B, K)))
    cols = [j for j in range(len(B[0])) if j not in K]
    for _, y in section(B[p:], cols):
        vals = []
        for b, i in zip(B, K):
            z = -dot(y.items(), b)
            if z < 0:
                break
            if z:
                vals.append((i, z*(den//b[i])))
        else:
            vals.extend((j, k*den) for j, k in y.items() if j < q)
            check(bool(vals))
            yield primitive(vals)


def advance(V, previous, c):
    out = set()
    for v in V:
        f = dot(v, c)
        if f >= 0:
            out.add(v)
        if f == 0:
            continue
        active = [a for a in previous if dot(v, a) == 0]
        for u in incident(v, active, c):
            check(dot(u, c) == 0)
            if all(dot(u, a) >= 0 for a in previous):
                out.add(u)
    return out


EXCEPTIONS = {380: (148, 3840366), 390: (154, 3522143), 400: (161, 3235816)}


def sample(d):
    h, k = EXCEPTIONS[d]
    u = 1000000
    C = k*(7*u+2*k)
    B = C+2*k*u
    A = 3*C-16*u*u
    return A*A+(h-1)*B*B+(d-h)*C*C, (A+(h-1)*B+(d-h)*C)**2


def bounds(m, transition):
    L = []
    r = m*(m-1)//2
    for n in range(m, 2*m*m+2):
        d = m*n
        h = ((m-1)*n+1)//2
        check(r <= h <= d-r-m)
        a, b = (m-1)**2*d + 4*m*h, ((m-1)*d + 2*h)**2
        g = a*(d+2)**2 - (d+8)*b
        check(g != 0 and (g > 0) == (n >= transition))
        if g < 0:
            a, b = d+8, (d+2)**2
        if m == 10 and d in EXCEPTIONS:
            e, f = sample(d)
            check(e*b > f*a)
            a, b = e, f
        L.append((d, a, b))
    return L


def coefficients(v, m):
    r = m*(m-1)//2
    # S = a + d*z + h*w and Q = b + d*z*z + h*j.
    a = b = j = w = k = z = 0
    for t, x in reversed(v):
        if t == r-1:
            w, j = x, x*(x+2*k)
        else:
            ell = t+1
            if t >= r:
                ell -= m*m
                z += x
            a += x*ell
            b += x*ell*(x+2*k)
        k += x
    check(j == w*(w+2*z))
    return a, b, j, w, z


def check_tail(v, m):
    a, b, j, w, z = coefficients(v, m)
    ell, p = 2*z+w, z*(z+w)
    E = b-ell*a
    slope = 4*m*m*p - (m*m-1)*ell*ell
    check(z > 0 and E >= 0 and slope > 0)
    check((2*m*m+2)*slope > 4*m*E + ell*ell)


def dangerous(v, m, L):
    r = m*(m-1)//2
    s = r+m
    a, b, j, w, z = coefficients(v, m)
    for d, f, g in L:
        T, R = a+d*z, b+d*z*z
        h = r
        if w:
            # Nearest integer to the stationary point, then clamp.
            h = max(r, min(d-s, (g*j-2*f*T*w+f*w*w)//(2*f*w*w)))
        if g*(R+j*h) >= f*(T+w*h)**2:
            return True
    return False


def certify(m, transition):
    L = bounds(m, transition)
    q = m*m
    r = m*(m-1)//2
    V = {((i, 1),) for i in range(q)}
    C = [row(x, m) for x in TESTS[m]]
    check(TESTS[m][:2] == ((1, 1, 0), (1,)))
    one = ((0, 2), (q-1, 1))
    cen = primitive([(r-1, 2), (q-1, m-1)])
    check(all(dot(v, c) >= 0 for c in C for v in (one, cen)))
    for k in range(2):
        V = advance(V, C[:k], C[k])
    check(cen in V and one in V)
    full = len(V)
    for v in V:
        if v != cen:
            check_tail(v, m)
    V.difference_update((one, cen))
    V = {v for v in V if dangerous(v, m, L)}
    counts = [len(V)]
    for k in range(2, len(C)):
        V = advance(V, C[:k], C[k])
        V = {v for v in V if v not in (one, cen) and dangerous(v, m, L)}
        counts.append(len(V))
    if m == 10:
        for v in V:
            check(not dangerous(v, m, [u for u in L if u[0] not in EXCEPTIONS]))
        for side in outside():
            W = advance(V, C, side)
            check(not any(dangerous(v, m, L) for v in W if v not in (one, cen)))
        print("m 10 all four exterior sections passed")
    else:
        check(not V)
    print("m", m, "elementary crossover", transition, "finite n", len(L), "initial", full,
          "retained", *counts)


# Polynomials use increasing powers and integer coefficients.
def add(*terms):
    a = [0]*max(len(v) for f, v in terms)
    for f, v in terms:
        for i, t in enumerate(v):
            a[i] += f*t
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def deriv(a):
    return [i*a[i] for i in range(1, len(a))]


def shifted(a, left, right, den):
    # Coefficients after t = (left + right*x) times reciprocal of den*(1+x).
    deg = len(a)-1
    out = [0]*(deg+1)
    for i, u in enumerate(a):
        for j in range(i+1):
            v = u*comb(i, j)*left**(i-j)*right**j*den**(deg-i)
            for k in range(deg-i+1):
                out[j+k] += v*comb(deg-i, k)
    return out


def positive(a, left=3, right=4, den=1):
    b = shifted(a, left, right, den)
    check(b[0] > 0 and b[-1] > 0)
    if min(b) < 0:
        check(den < (1 << 30))
        return max(positive(a, 2*left, left+right, 2*den),
                   positive(a, left+right, 2*right, 2*den))
    return den


def polynomials(d, h):
    A, B, C = [-16, 21, 6], [0, 9, 2], [0, 7, 2]
    S = add((1, A), (h-1, B), (d-h, C))
    Q = add((1, mul(A, A)), (h-1, mul(B, B)), (d-h, mul(C, C)))
    return Q, S


def optimize():
    check(F(6, 380) < F(1, 50))
    gain = F(7, 5)-F(1, 50)
    check(gain*F(91, 688) > F(2, 13)+F(1, 50))
    check(gain*F(147, 864) > F(2, 13)+F(2, 50))
    for d, (winner, k) in EXCEPTIONS.items():
        check(45 <= winner <= d-55 and 3000000 < k < 4000000)
        f, g = sample(d)
        limit = 1
        for h in range(45, d-54):
            Q, S = polynomials(d, h)
            if h != winner:
                limit = max(limit, positive(add((f, mul(S, S)), (-g, Q))))
            else:
                H = add((1, mul(deriv(Q), S)), (-2, mul(Q, deriv(S))))
                t = [i for i in shifted(H, 3, 4, 1) if i]
                print("d", d, "winner", h, "H", H, "transformed", t)
                check(len(t) == 5 and t[0] > 0 and t[-1] < 0)
                check(sum(x*y < 0 for x, y in zip(t, t[1:])) == 1)
        print("largest subdivision denominator", limit)


def ldl(A, rank):
    # A = L diag(p) L^T. Zero pivots are accepted only on zero residual rows.
    n = len(A)
    L = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    p = []
    for j in range(n):
        def residual(i):
            return A[i][j]-sum(L[i][k]*p[k]*L[j][k] for k in range(j))
        a = F(residual(j))
        check(a >= 0)
        p.append(a)
        for i in range(j+1, n):
            v = F(residual(i))
            if a:
                L[i][j] = v*F(a.denominator, a.numerator)
            else:
                check(not v)
    check(sum(t > 0 for t in p) == rank)
    for i in range(n):
        for j in range(n):
            check(A[i][j] == sum(L[i][k]*p[k]*L[j][k] for k in range(n)))


def boundary(m, A, B, C, num, den):
    check(A >= B >= C > 0 and num >= den > 0)
    D = B-C
    H = [[2*C if i == j else (C-A if i+j == 1 else -D)
          for j in range(m)] for i in range(m)]
    v = [num, num]+[den]*(m-2)
    check(all(sum(q*t for q, t in zip(a, v)) == 0 for a in H))
    ldl(H, m-1)
    if num > den:
        check(A+(m-2)*B > (m+1)*C)
        check((3*C-A)*(2*C-(m-3)*D) == 2*(m-2)*D*D)


def witness_checks():
    # Gram in monomials x_i conjugate(y_i). After partial transpose,
    # entry ij,ji is the coefficient of conjugate(x_i) y_i x_j conjugate(y_j).
    total = 0
    for m, inputs in TESTS.items():
        boundary(m, m+1, m+1, m-1, 1, 1)
        H = [[2*int(i == j)-2*int(i+j == 1) for i in range(m)] for j in range(m)]
        ldl(H, m-1)
        for x in inputs:
            a = x+(x[-1],)*(m-len(x))
            G = [[i*j for j in a] for i in a]
            ldl(G, 1)
            w = []
            for i in range(m):
                w.append(G[i][i])
                for j in range(i):
                    check(G[i][j] == G[j][i] and G[i][j] >= 0)
                    # The swap block on ij,ji has eigenvectors (1,sign).
                    for sign in (-1, 1):
                        val = sign*G[i][j]
                        check((sign*G[i][j], G[j][i]) == (val, sign*val))
                        w.append(val)
            check(tuple(accumulate(sorted(w))) == row(x, m))
            total += 1
    boundary(3, 11, 6, 4, 2, 1)
    for d, (h, k) in EXCEPTIONS.items():
        unit = 1000000
        C = k*(7*unit+2*k)
        B, A = C+2*k*unit, 3*C-16*unit*unit
        boundary(10, A, B, C, k, unit)
        spec = [A]+[B]*(h-1)+[C]*(d-h)
        check(sample(d) == (sum(i*i for i in spec), sum(spec)**2))
    check(total == 154)
    print("witness Gram and swap checks", total, "boundary LDL checks", 2*len(TESTS)+1+len(EXCEPTIONS))


def algebra():
    # The rank defect in (3) is a polynomial identity, also at the quartic roots.
    A, B, C = [-16, 21, 6], [0, 9, 2], [0, 7, 2]
    D = add((1, B), (-1, C))
    chi = add((2, C), (-7, D))
    check(D == [0, 2] and chi == [0, 0, 4])
    check(add((3, C), (-1, A)) == [16])
    check(mul([16], chi) == [16*t for t in mul(D, D)])
    positive(C)
    positive(add((1, A), (-1, B)))
    # Divide the numerator in (29) by m+v with coefficients in Z[v].
    # Input and quotient lists here are in descending powers of m.
    numerator = [[0, 1], [1, 1, 4], [0, 2, 2, 4], [0]]
    quotient = [[0, 1], [1, 1, 3], [0, 1, 1, 1]]
    rest = numerator[:]
    for i, t in enumerate(quotient):
        check(rest[i] == t)
        rest[i+1] = add((1, rest[i+1]), (-1, [0]+t))
    check(rest[3] == [0, 0, -1, -1, -1])
    check(F(sum(quotient[1]), 4) == F(5, 4))
    check(F(sum(deriv(quotient[1]))-sum(quotient[1]), 4) == F(1, 2))
    check(F(sum(quotient[2]), 4) == F(3, 4))
    check(all((m*m+5*m+7) % 4 in (1, 3) for m in range(4)))
    print("polynomial identities passed")


# Redundant cross-checks with another representation of the first cone.
def independent_rows(m, x):
    x = x + (x[-1],)*(m-len(x))
    diag = [z*z for z in x]
    off = [a*b for a, b in combinations(x, 2)]
    w = sorted([-a for a in off] + diag + off)
    return [sum(w[:i]) for i in range(1, len(w)+1)]


def cross_m4():
    # Full equality form with six slacks, no filtering between rows.
    m, q = 4, 16
    A = [independent_rows(m, x) for x in TESTS[m]]
    rows = [a + [-int(t == i) for t in range(len(A))] for i, a in enumerate(A)]
    rays = section(rows, range(q+len(A)))
    eq = 0
    for _, v in rays:
        base = [sum(k for j, k in v.items() if i <= j < q) for i in range(q)]
        for n in range(4, 34):
            d = 4*n
            if n < 14:
                opt = [3]+[1]*(d-1)
            else:
                h = (3*n+1)//2
                opt = [5]*h+[3]*(d-h)
            a, b = sum(x*x for x in opt), sum(opt)**2
            for i in range(6, d-9):
                z = base[:6]+[base[5]]*(i-6)+[base[6]]*(d-10-i)+base[6:]
                g = a*sum(z)**2 - b*sum(x*x for x in z)
                check(g >= 0)
                if g == 0:
                    eq += 1
                    check(all(x*opt[-1] == y*z[-1] for x, y in zip(z, opt)))
    check(len(rays) == 496 and eq == 210)
    print("full m4", len(rays), "equality instances", eq)


def cross_initial(m):
    # Enumerate supports of sizes one through three by signed minors.
    q = m*m
    a, b = [independent_rows(m, x) for x in TESTS[m][:2]]
    V = {((i, 1),) for i in range(q)}
    T = advance(advance(V, [], a), [a], b)
    G = {((i, 1),) for i in range(q) if a[i] >= 0 and b[i] >= 0}
    for line in (a, b):
        for i, j in combinations(range(q), 2):
            if line[i]*line[j] < 0:
                v = primitive([(i, abs(line[j])), (j, abs(line[i]))])
                if dot(v, a) >= 0 and dot(v, b) >= 0:
                    G.add(v)
    for i, j, k in combinations(range(q), 3):
        u = a[j]*b[k]-a[k]*b[j]
        v = a[k]*b[i]-a[i]*b[k]
        w = a[i]*b[j]-a[j]*b[i]
        if u*v > 0 and w*v > 0:
            G.add(primitive([(i, abs(u)), (j, abs(v)), (k, abs(w))]))
    check(G == T)
    return len(T)


print("minor enumeration", *(cross_initial(m) for m in range(4, 11)))
cross_m4()
algebra()
witness_checks()
optimize()
for size, change in zip(range(4, 11), (14, 19, 23, 27, 31, 35, 40)):
    certify(size, change)
print("PASS")
