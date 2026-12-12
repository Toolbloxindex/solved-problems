#!/usr/bin/env python3
"""Exact certificate for a real IPT channel with non-EB square.

Dimension 10. Run python3 verify_quantum_ppt.py. All matrices use input-first Choi order.
Only the standard library is needed. All operations on data are over Z or Q.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt, lcm

# The four pencils and Hodge signs follow T. Correia's dimension-14 paper.
M = [
    [[1,0,0,0], [0,1,0,0], [0,0,1,0], [0,0,0,0], [0,0,0,0], [0,0,0,0]],
    [[-1,0,0,0], [0,0,0,0], [0,0,1,0], [1,1,1,0], [0,0,0,0], [0,0,0,0]],
    [[0,-1,-1,0], [-1,1,-1,0], [-1,-1,-1,0], [1,0,-1,0], [1,1,0,1], [-1,0,1,0]],
    [[1,-2,0,0], [-2,0,2,0], [0,2,1,0], [1,-1,1,0], [-1,0,1,0], [0,1,-1,1]],
]
# Use the zero block first on both sides.
SYM = sorted(combinations_with_replacement(range(4), 2), key=lambda ij: ij[1] > 1)
ALT = sorted(combinations(range(4), 2), key=lambda ij: ij[1] != 3)

# Witness data. Only the integers below are used, with NO root assumptions.
POINTS = [
    (83596629009253306188567, -1188352303279011753248062, -26623890273490769474958, -204017677438414591525743),
    (685292724353099148711516, -900719125425584111035803, -405935899568850927537923, -125684612476662548298156),
    (283880596860496564454893, -370321968615769478287169, 931548063151527391913621, -613182916963780169195863),
    (834421367291973859838847, -858123756803594470991017, -95020838647115300951443, 140844869873134199614370),
    (720111425269914641894186, -542473394848808035561654, 619513187311503626661823, 514652503301971797244620),
    (1017256102762120295639271, -548007980857953852894579, -256899111676687324937587, -245726999045369226834136),
    (988255180756785130048948, -143630616922808235741622, 425184391566222490527177, 532392537597130083321429),
    (1087167177363885185424678, 15526471915497450030416, 524884376825908728667680, 61842424172086320262455),
    (1016345080819328542948453, 178199929197439719416680, -626519297200927512927686, 65289122326301677250401),
    (1109199175203667219469881, 199447453086898194052238, 253650363865554222290120, -356456215300601482549343),
    (974643642447477579990007, 566196937010098929258164, -316652387112322191599967, 301203754664623185949878),
    (921188959700044858167189, 571722484635990175764419, 397804845117646320859648, -357487403442733137031082),
    (796221523986070010198840, 526391251764831301631444, 48099633007123000691951, -740359100330533607373123),
    (991762742366976250504302, 669782211519014039741801, -95971428452139744341661, -141737695187949799328866),
    (705884910293786475436739, 855809931362790918435777, -450538313894378844021238, 166831411444191752230768),
    (63285034921015584741032, 336797782127661899885448, 969505469828330600811796, 635706724530097043203068),
]


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def transpose(a):
    return [list(row) for row in zip(*a, strict=True)]


def eye(n, scale=1):
    return [[scale if i == j else 0 for j in range(n)] for i in range(n)]


def mul(a, b):
    require(len(a[0]) == len(b), "matrix dimensions")
    cols = transpose(b)
    rows = [[(i, x) for i, x in enumerate(r) if x] for r in a]
    return [[sum(x * c[i] for i, x in r) for c in cols] for r in rows]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def flatten(a):
    return [x for row in a for x in row]


def integers(a):
    d = lcm(*(x.denominator for r in a for x in r))
    return [[x.numerator * (d // x.denominator) for x in r] for r in a], d


def ldl(a):
    """Positive definite LDL^T with unit lower L, verified by multiplication."""
    require(a == transpose(a), "LDL symmetry")
    n = len(a)
    L = eye(n)
    d = []
    for i in range(n):
        for j in range(i+1):
            v = Q(a[i][j]) - sum(L[i][k] * d[k] * L[j][k] for k in range(j))
            if i == j:
                require(v > 0, "nonpositive pivot")
                d.append(v)
            else:
                L[i][j] = v / d[j]
    require(mul([[x*y for x, y in zip(r, d)] for r in L], transpose(L)) == a,
            "LDL reconstruction")
    return L, d


def gram(rows):
    return mul(transpose(rows), rows)


def choi(ks):
    return gram([flatten(transpose(k)) for k in ks])


def check_ipt(c, n, m):
    require(len(c) == n*m and c == transpose(c), "Choi shape or symmetry")
    for i in range(n):
        for j in range(n):
            for a in range(m):
                for b in range(m):
                    require(c[i*m+a][j*m+b] == c[i*m+b][j*m+a], "output PT")
                    require(c[i*m+a][j*m+b] == c[j*m+a][i*m+b], "input PT")


def marginal(c, n, m):
    return [[sum(c[i*m+a][j*m+a] for a in range(m))
             for j in range(n)] for i in range(n)]


def pair():
    def wedge(r, s, a, b, i, j):
        return M[i][r][a]*M[j][s][b] - M[i][r][b]*M[j][s][a]

    def entry(r, s, a, b, i, j):
        return wedge(r, s, a, b, i, j) + (wedge(r, s, a, b, j, i) if i != j else 0)

    def parity(p):
        if len(set(p)) < 4:
            return 0
        return (-1)**sum(a > b for a, b in combinations(p, 2))

    hodge = [[parity(x+y) for y in ALT] for x in ALT]
    f = [[[entry(r, s, a, b, i, j) for i, j in SYM] for a, b in ALT]
         for r, s in combinations(range(6), 2)]
    g = [mul(transpose(k), hodge) for k in f]
    require(all(k[i][j] == 0 for k in f for i in range(3) for j in range(3)),
            "3 by 3 zero block")
    check_ipt(choi(f), 10, 6)
    check_ipt(choi(g), 6, 10)
    z = choi([mul(b, a) for b in g for a in f])
    check_ipt(z, 10, 10)
    require(sum(z[i][i] for i in range(100)) == 28942, "trace of reference")
    return f, g, z


def all_positive_principal(a, size):
    """Certify PD on every size-subset by sharing Schur steps across prefixes.

    An entry at a node is a bordered minor with the selected prefix on its
    leading rows and columns. The next diagonal is the next leading minor.
    The update is the fraction-free Schur complement (Bareiss identity).
    """
    require(a == transpose(a), "subset symmetry")

    def walk(b, previous, left):
        count = 0
        for i in range(len(b)-left+1):
            p = b[i][i]
            require(p > 0, "failed uniform lower bound")
            if left == 1:
                count += 1
                continue
            child = []
            for r in b[i+1:]:
                row = []
                for x, y in zip(r[i+1:], b[i][i+1:]):
                    q, rem = divmod(p*x - r[i]*y, previous)
                    require(rem == 0, "inexact Schur update")
                    row.append(q)
                child.append(row)
            count += walk(child, p, left-1)
        return count

    count = walk(a, 1, size)
    require(count == comb(len(a), size), "missing principal minors")
    return count


def product_bound(vectors):
    """Rows z_j have denominator 2^160. Prove a 2^-120 product gap."""
    require(len(vectors) == 16 and all(len(r) == 10 for r in vectors), "rows")
    require(max(dot(r, r) for r in vectors) <= 4 << 320, "row norm at most 2")
    # Use 40-bit dyadics only for the conditioning test. Truncation in each
    # entry costs < 2^-40, so the operator error on any square is < 10*2^-40.
    counts = []
    for m in (10, 7):
        a = [[x >> 120 for x in r[-m:]] for r in vectors]
        b = mul(a, transpose(a))
        for i in range(16):
            b[i][i] -= 1 << (2*(40-25))
        counts.append(all_positive_principal(b, m))
    sigma = Q(1, 2**26)
    big = Q(1, 2**28)
    small = Q(1, 2**30)
    require(Q(1, 2**25) - 10*Q(1, 2**40) >= sigma, "truncation bound")
    require(10*big**2 < sigma**2, "ten-row lower bound")
    require(7*big**2 < sigma**2 * (1-small**2), "seven-row lower bound")
    # If both first-three norms are >= small the entire 3 by 3 block helps.
    # Otherwise one factor has at most six bad projected rows. The other
    # has at most nine bad full rows, leaving at least one common good row.
    require(6+9 < len(vectors) and big > 2*small, "pigeonhole or cancellation")
    require(min(small**4, (big*(big-2*small))**2) >= Q(1, 2**120), "product gap")
    print("PASS  Uniform spectral bounds on", counts, "subsets. Product gap >= 2^-120.")


def witness_core():
    """Integer numerator of W0 = 2^120 (P x P + sum |z,z><z,z|) - I."""
    vectors = [[x[i]*x[j] for i, j in SYM] for x in POINTS]
    product_bound(vectors)
    w = gram([[u*v for u in r for v in r] for r in vectors])
    den = 1 << (640-120)
    for i in range(100):
        if i // 10 < 3 and i % 10 < 3:
            w[i][i] += 1 << 640
        w[i][i] -= den
    return w, den


def pairing(w, c):
    return dot(flatten(w), flatten(transpose(c)))


def scale(a, k):
    return [[x*k for x in r] for r in a]


def add(a, b):
    return [[x+y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]


def kron(a, b):
    return [[x*y for x in r for y in s] for r in a for s in b]


def inverse(a):
    rows = [r+s for r, s in zip(a, eye(len(a)))]
    for j in range(len(rows)):
        k = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[k] = rows[k], rows[j]
        rows[j] = [Q(x, rows[j][j]) for x in rows[j]]
        for i in range(len(rows)):
            if i != j and rows[i][j]:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    x = [r[len(a):] for r in rows]
    require(mul(a, x) == eye(len(a)) == mul(x, a), "bad inverse")
    return x


# The new 10-dimensional construction. Row index = output for each K.
T = 1 << 256
DEN = T**9
PAIRS = list(combinations_with_replacement(range(10), 2))
S = [1]*3 + [isqrt(T)]*7
OUT = [1]*6 + [4]*4
EXP = [[1, 0, 0], [1, 1, 1], [4, 3, 2]]
WGT = [[EXP[min(i//3, 2)][min(j//3, 2)] for j in range(10)] for i in range(10)]


def matched_matrices(f, g):
    """Align the two 3 by 3 blocks in all fifteen matrices simultaneously."""
    P = [[4,0,-4], [2,4,2], [-10,-8,-10], [-1,0,1], [-4,0,4], [-2,0,-2], [-1,0,1]]
    R = [[1,0,1], [1,0,-1], [1,-2,1]]
    X = transpose([r+[0]*7 for r in transpose(R)] +
                  [[0]*3+r for r in transpose(P)] + eye(10)[6:])
    Y = [[0]*3+r for r in transpose(P)] + [r+[0]*7 for r in transpose(R)] + eye(10)[6:]
    # J has columns e03,e13,e23,e12,-e02,e01 in ALT coordinates.
    j = transpose(eye(6)[:3] + [eye(6)[5], [-v for v in eye(6)[4]], eye(6)[3]])
    require(mul(transpose(j), j) == eye(6), "middle basis")
    matrices = []
    for a, b in zip(f, g, strict=True):
        first = mul(transpose(j), mul(a, X))
        second = mul(Y, mul(b, j))
        m = eye(10, 0)
        for i in range(10):
            for k in range(10):
                if i < 6 and (i >= 3 or k >= 3):
                    m[i][k] = first[i][k]
                elif k < 6:
                    m[i][k] = second[i][k]
        # Check the matching and the two polynomial constant terms in RESULT.md.
        require(all(m[3+i][k] == m[3+k][i] and m[i][3+k] == m[k][3+i]
                    for i in range(3) for k in range(3)), "symmetric blocks")
        mid = [0]*3 + [1]*3 + [2]*4
        for i in range(10):
            for k in range(10):
                p = WGT[i][k] - mid[i]
                q = WGT[i][k] + mid[k] - OUT[i]
                require(min(p, q) >= 0, "negative polynomial exponent")
                require((first[i][k] if i < 6 else 0) == (m[i][k] if p == 0 else 0),
                        "first strip")
                require((second[i][k] if k < 6 else 0) == (m[i][k] if q == 0 else 0),
                        "second strip")
        matrices.append(m)
    return matrices, inverse(X), inverse(Y)


def seed(matrices):
    """Exact Choi numerator. Enforce PT symmetry orbit by orbit."""
    gram0 = choi(matrices)
    weights = flatten(transpose(WGT))
    c = eye(100, 0)
    for u in range(100):
        i, a = divmod(u, 10)
        for v in range(100):
            j, b = divmod(v, 10)
            other_u, other_v = i*10+b, j*10+a
            p = weights[u]+weights[v]
            q = weights[other_u]+weights[other_v]
            if p == q:
                require(gram0[u][v] == gram0[other_u][other_v], "tied PT entries")
            value = gram0[u][v] if p >= q else gram0[other_u][other_v]
            c[u][v] = value * T**(9-max(p, q))
        c[u][u] += (1 << 24) * T**(8-2*weights[u])
    check_ipt(c, 10, 10)
    # Conjugating c by diag(T^w) yields DEN*gram0 plus a strictly
    # diagonally dominant positive matrix. Integer Gershgorin certificate.
    for u in range(100):
        diff = [x*T**(weights[u]+weights[v])-DEN*gram0[u][v] for v, x in enumerate(c[u])]
        require(diff[u] == (1 << 24)*T**8 and 2*diff[u] > sum(map(abs, diff)),
                "seed positivity")
    print("PASS  Matched all 15 pairs. Both PTs fixed. Gram plus positive correction.")
    return c


def adjoint(c, h):
    return [[sum(c[10*i+a][10*j+b]*h[a][b] for a in range(10) for b in range(10))
             for j in range(10)] for i in range(10)]


def trace_completion(c):
    """Find a metric by an integer iteration and certify it by exact LDL.

    Output L, B, kappa, eta. The channel is Ad_B o map(L) o Ad_(B^-1)
    divided by kappa. The witness and the cube use L/eta as local coordinates.
    No convergence claim or spectral approximation is needed.
    """
    def balance_factor(u, v):
        i, a = divmod(u, 10)
        j, b = divmod(v, 10)
        q, rem = divmod(T*S[a]*S[b], S[i]*S[j])
        require(rem == 0, "integer diagonal scaling")
        return q

    balanced = [[x*balance_factor(u, v) for v, x in enumerate(r)] for u, r in enumerate(c)]
    op = [[balanced[10*i+a][10*j+b]*(1 if a == b else 2) for a, b in PAIRS]
          for i, j in PAIRS]
    unit = 1 << 1024

    def normalize(a):
        top = max(abs(x) for r in a for x in r)
        return [[(x*unit)//top for x in r] for r in a]

    power = normalize(add(op, eye(55, 128*DEN)))
    for _ in range(14):
        power = normalize(mul(power, power))
    h0 = eye(10, 0)
    for (i, j), r in zip(PAIRS, power):
        h0[i][j] = h0[j][i] = sum(x for x, (a, b) in zip(r, PAIRS) if a == b)
    v = eye(10, 0)
    for i in range(10):
        for j in range(i, 10):
            x = h0[i][j]*unit - sum(v[k][i]*v[k][j] for k in range(i))
            v[i][j] = isqrt(x) if i == j else x//v[i][i]
        require(v[i][i] > 0, "invertible upper triangular factor")
    h = gram(v)
    y = adjoint(balanced, h)
    lam = y[0][0]//h[0][0] + DEN//(1 << 800)
    defect = add(scale(h, lam), scale(y, -1))
    require(lam > 0, "normalization constant")
    ldl(defect)
    # L = T^2 h_33 c + (S defect S) tensor |3><3|.
    # Both terms are positive by the seed and LDL checks.
    l = scale(c, T*T*h[3][3])
    for i in range(10):
        for j in range(10):
            l[i*10+3][j*10+3] += defect[i][j]*S[i]*S[j]
    b = [[x*S[j] for j, x in enumerate(r)] for r in v]
    kappa = T*h[3][3]*lam
    eta = T*T*h[3][3]*DEN
    check_ipt(l, 10, 10)
    metric = gram(b)
    require(kappa > 0 and eta > 0 and adjoint(l, metric) == scale(metric, kappa),
            "TP after the similarity")
    print("PASS  d = 10. Exact CP by Gram, Gershgorin and LDL. Both PTs fixed.")
    print("PASS  Tr_out J(Phi) = I by congruence with the invertible factor B.")
    return l, b, kappa, eta


def compose(outer, inner):
    """Contract both middle indices. PT invariance permits symmetric pairs."""
    check_ipt(outer, 10, 10)
    check_ipt(inner, 10, 10)
    left = [[inner[10*i+p][10*j+q]*(1 if p == q else 2) for p, q in PAIRS]
            for i, j in PAIRS]
    right = [[outer[10*p+a][10*q+b] for a, b in PAIRS] for p, q in PAIRS]
    result = mul(left, right)
    idx = {(i, j): k for k, (i, j) in enumerate(PAIRS)}
    idx.update({(j, i): k for k, (i, j) in enumerate(PAIRS)})
    return [[result[idx[i, j]][idx[a, b]] for j in range(10) for b in range(10)]
            for i in range(10) for a in range(10)]


def pulled_witness(w, wd, xi, yi):
    """W1 = (X^-T tensor Y^-1 D_out)^T W0 (X^-T tensor Y^-1 D_out)."""
    out = [[x*T**e for e, x in zip(OUT, r)] for r in yi]
    f, fd = integers(kron(transpose(xi), out))
    u = mul(transpose(f), mul(w, f))
    check_ipt(u, 10, 10)
    return u, wd*fd*fd


def verify_square(square, eta, u, ud):
    """Compute the exact raw value and normalize W by its negative reciprocal."""
    num = pairing(u, square)
    den = ud*eta**2
    value = Q(num, den)
    require(-28942 < value < -28942 + Q(1, 1 << 16), "square violation")
    require(num*value.denominator == den*value.numerator and value < 0, "normalization")
    print("PASS  -28942 < raw pairing < -28942 + 2^-16.")
    print("PASS  Tr(W J(Phi^2)) = -1 over both fields.")
    return value


def dense_check(l, b, kappa, eta, square, cube, u, ud, score):
    """Optional independent contractions without symmetric-pair reduction.

    All matrices below are integers. FLINT is an optional speedup, especially
    for the tens of thousands of bits per entry of the physical matrices.
    """
    try:
        from flint import fmpz_mat
    except ImportError:
        mm = mul
        print("Using Python integers for the large dense products. This can take several minutes.")
    else:
        def mm(x, y):
            return [[int(z) for z in r] for r in (fmpz_mat(x)*fmpz_mat(y)).tolist()]
        print("Using FLINT integer matrices for the large dense products.")

    def superoperator(c):
        return [[c[10*i+a][10*j+d] for i in range(10) for j in range(10)]
                for a in range(10) for d in range(10)]

    def congruence(m, c):
        return mm(mm(m, c), transpose(m))

    s = superoperator(l)
    s2 = mm(s, s)
    require(s2 == superoperator(square), "dense square")
    require(mm(s2, s) == superoperator(cube), "dense cube")
    inv, d = integers(inverse(b))
    f = kron(transpose(inv), b)
    g = kron(b, transpose(inv))
    # J(Phi) = physical / (d^2 kappa).
    physical = congruence(f, l)
    check_ipt(physical, 10, 10)
    require(marginal(physical, 10, 10) == eye(10, d*d*kappa), "literal TP")
    # J(Phi^2) = physical2 / (d^2 kappa^2).
    physical2 = congruence(f, square)
    direct = superoperator(physical)
    require(mm(direct, direct) == scale(superoperator(physical2), d*d), "physical square")
    # W = witness * kappa^2 / ((-score) eta^2 ud d^2).
    witness = congruence(g, u)
    exact = Q(pairing(witness, physical2), d**4 * ud * eta**2)
    require(exact == score and exact/(-score) == -1, "full witness evaluation")
    print("PASS  Dense powers, literal TP and IPT, physical square and full witness.")


# Certificate that the very same channel is EB at the third use.
# Reorder physical output rows to (0,1,2,6,7,8,9 | 3,4,5).
TOP = (0, 1, 2, 6, 7, 8, 9)
BOT = (3, 4, 5)
LEFT = (0, 1, 2)
RIGHT = (3, 4, 5, 6, 7, 8, 9)
# Per-cell powers have a row part, a column part and one exceptional block.
CUBE_EXP = [OUT[a] + int(i in LEFT) + int(a in BOT and i in RIGHT)
            for i in range(10) for a in range(10)]
FRACTION = 1 << 44


def rank_one_or_zero(a):
    for r in a:
        for j, p in enumerate(r):
            if p:
                return all(p*x == s[j]*y for s in a for x, y in zip(s, r))
    return True


def submatrix(m, rows, cols):
    return [[m[i][j] for j in cols] for i in rows]


def masked_triples(matrices):
    """Provide small integer matrices as data for a separable decomposition.

    Keep minimal exponent paths, even when a particular coefficient vanishes.
    The final residual test compares against the true cube, with no truncation.
    """
    def paths(r):
        powers = [[min(WGT[i][j]+r[j][k] for j in range(10))
                   for k in range(10)] for i in range(10)]
        indices = [[[j for j in range(10) if WGT[i][j]+r[j][k] == powers[i][k]]
                    for k in range(10)] for i in range(10)]
        return powers, indices

    def contract(a, b, indices):
        return [[sum(a[i][j]*b[j][k] for j in indices[i][k])
                 for k in range(10)] for i in range(10)]

    p2, indices2 = paths(WGT)
    p3, indices3 = paths(p2)
    require(flatten(transpose(p3)) == CUBE_EXP, "cube weights")
    rows = {}
    for i, a in enumerate(matrices):
        for j, b in enumerate(matrices):
            m = contract(b, a, indices2)
            for k, c in enumerate(matrices):
                rows[i, j, k] = contract(c, m, indices3)
    require(len(rows) == 3375, "all triples")
    return rows


def block_pivot(a, rows, cols):
    return next(((i, j, a[i][j]) for i in rows for j in cols if a[i][j]), None)


def sectors(a):
    return (block_pivot(a, TOP, LEFT), block_pivot(a, TOP, RIGHT),
            block_pivot(a, BOT, LEFT), block_pivot(a, BOT, RIGHT))


def product_test(a):
    """Restore the only nonlocal weight before testing product structure."""
    restored = [[x if i in BOT and j in RIGHT else T*x for j, x in enumerate(r)]
                for i, r in enumerate(a)]
    require(rank_one_or_zero(restored), "rank-one completion")


def complete_product(m, pivots, h, secondary):
    """Make an integer product term in scaled cell coordinates, denominator h."""
    p, b, c, s = pivots
    require(not (b and c), "two off-diagonal blocks")
    q = FRACTION
    z = eye(10, 0)
    for i in TOP:
        for j in LEFT:
            z[i][j] = h*m[i][j]
    for i in BOT:
        for j in RIGHT:
            z[i][j] = (-h if secondary else h)*m[i][j]
    if not secondary and b:
        u, v, x = b
        for i in TOP:
            for j in RIGHT:
                z[i][j] = (h//q)*(q-1)*m[i][j]
        for i in BOT:
            for j in LEFT:
                z[i][j] = (h//(T*(q-1)*x))*q*m[i][v]*m[u][j]
    elif not secondary and c:
        u, v, x = c
        for i in BOT:
            for j in LEFT:
                z[i][j] = (h//q)*(q-1)*m[i][j]
        for i in TOP:
            for j in RIGHT:
                z[i][j] = (h//(T*(q-1)*x))*q*m[i][v]*m[u][j]
    elif p and s:
        i0, j0, x = p
        i1, j1, y = s
        for i in TOP:
            for j in RIGHT:
                z[i][j] = (h//(isqrt(T)*y))*m[i][j0]*m[i1][j]
        for i in BOT:
            for j in LEFT:
                z[i][j] = (h//(isqrt(T)*x))*m[i][j1]*m[i0][j]*(-1 if secondary else 1)
    product_test(z)
    return z


def add_projector(a, m):
    """Accumulate the input-first outer product using sparsity and symmetry."""
    v = [(i, x) for i, x in enumerate(flatten(transpose(m))) if x]
    for k, (i, x) in enumerate(v):
        a[i][i] += x*x
        for j, y in v[:k]:
            b = x*y
            a[i][j] += b
            a[j][i] += b


def check_reserves(pure, anchors):
    """Certify the four diagonal amounts subtracted from the product sums."""
    axes = (0, 1, 5)
    other = (3, 4, 7, 8, 10, 11, 12, 13, 14)
    # First and last index identify disjoint groups of pure terms.
    for left in (True, False):
        seen = set()
        for a in axes:
            vectors = []
            for j in range(15):
                for b in other:
                    m = pure[a, j, b] if left else transpose(pure[b, j, a])
                    vectors.append(flatten(transpose(m)))
            w = gram(vectors)
            rows = TOP if left else RIGHT
            active = [k for k in (LEFT if left else BOT) if any(w[k*10+i][k*10+i] for i in rows)]
            require(len(active) == 1, "pure axis")
            k = active[0]
            seen.add(k)
            indices = [k*10+i for i in rows]
            require(all(w[i][i] == 0 for i in range(100) if i not in indices), "axis support")
            ldl(add(submatrix(w, indices, indices), eye(7, -1)))
        require(seen == set(LEFT if left else BOT), "three axes")

    # The lower-left group includes a strictly positive diagonal in 3 by 3.
    c = choi([submatrix(anchors[i, j, k], BOT, LEFT)
              for i in axes for j in other for k in axes])
    require(all(c[i][j] == 0 if i != j else c[i][j] >= 1
                for i in range(9) for j in range(9)), "3 by 3 diagonal")
    # The upper-right group includes a full product of two 7 by 7 matrices.
    b = choi([submatrix(anchors[i, 0, k], TOP, RIGHT) for i in other for k in other])
    x = marginal(b, 7, 7)
    y = [[sum(b[7*i+a][7*i+d] for i in range(7)) for d in range(7)] for a in range(7)]
    tr = sum(x[i][i] for i in range(7))
    require(0 < tr <= 256*300**2 and kron(x, y) == scale(b, tr), "7 by 7 product")
    for h in (x, y):
        ldl(add(h, eye(7, -300)))


def cube_certificate(matrices, cube, eta):
    """Construct an exact separable sum and bound the residual entrywise."""
    check_ipt(cube, 10, 10)
    rows = masked_triples(matrices)
    q = FRACTION
    h = T*q*(q-1)*lcm(*(abs(p[2]) for m in rows.values() for p in sectors(m) if p))
    pure, anchors = {}, {}
    a0, a1, a2, a3 = [eye(100, 0) for _ in range(4)]
    for key, m in rows.items():
        pivots = sectors(m)
        p, b, c, s = pivots
        if not b and not c and not (p and s):
            pure[key] = m
            anchors[key] = eye(10, 0)
            product_test(m)
            add_projector(a0, m)
            continue
        r = [[x if (i in TOP) == (j in RIGHT) else 0
              for j, x in enumerate(row)] for i, row in enumerate(m)]
        product_test(r)
        anchors[key] = r
        add_projector(a1, r)
        add_projector(a2, complete_product(m, pivots, h, False))
        add_projector(a3, complete_product(m, pivots, h, True))

    check_reserves(pure, anchors)
    # In scaled coordinates the separable sum before reserving diagonal
    # entries is a0 + a1/q + (q*a2+a3)/((q-1)*h^2).
    den = q*(q-1)*h*h
    total = add(add(scale(a0, den), scale(a1, den//q)), scale(add(scale(a2, q), a3), q))
    # Square roots of the reserved diagonal entries in cell coordinates
    # are 1 on the two pure blocks and 2^-26 on the other two.
    require(256*q == (1 << 26)**2, "reserve factors")
    factors = [1 if (a in TOP) == (i in LEFT) else 1 << 26
               for i in range(10) for a in range(10)]
    real_den = eta**3
    common = den*real_den
    shifts = [T**i for i in range(11)]
    for i in range(100):
        for j in range(100):
            err = cube[i][j]*shifts[CUBE_EXP[i]+CUBE_EXP[j]]*den - total[i][j]*real_den
            require(100*abs(err)*factors[i]*factors[j] < common, "cube residual")
    print("PASS  Cube. Exact product completions, four diagonal reserves and 10000 bounds.")
    print("PASS  Entanglement-breaking index exactly 3 over R and C.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", action="store_true", help="print the raw exact pairing")
    parser.add_argument("--dense", action="store_true", help="also expand the physical matrices")
    args = parser.parse_args()
    f, g, ref = pair()
    w, wd = witness_core()
    require(0 <= Q(pairing(w, ref), wd)+28942 < Q(1, 2**16), "reference check")
    matrices, xi, yi = matched_matrices(f, g)
    l, b, kappa, eta = trace_completion(seed(matrices))
    square = compose(l, l)
    metric = gram(b)
    require(adjoint(square, metric) == scale(metric, kappa**2), "TP of square")
    u, ud = pulled_witness(w, wd, xi, yi)
    score = verify_square(square, eta, u, ud)
    cube = compose(l, square)
    require(adjoint(cube, metric) == scale(metric, kappa**3), "TP of cube")
    cube_certificate(matrices, cube, eta)
    if args.dense:
        dense_check(l, b, kappa, eta, square, cube, u, ud, score)
    if args.raw:
        print("Exact raw square pairing")
        print(score)


if __name__ == "__main__":
    main()
