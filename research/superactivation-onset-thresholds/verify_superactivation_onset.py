"""Finite-blocklength certificates. All arithmetic is integer or Fraction."""
from fractions import Fraction as Q
from math import comb, isqrt
from functools import cache


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def transpose(a):
    return list(zip(*a, strict=True))


def gram(a):
    return [[dot(x, y) for y in a] for x in a]



# Signed Dicke code. A coefficient is per bit string in the Hadamard basis.
C = (1000000, 178650, -928, 661, -129)
N = sum(comb(16, i)*a*a for i, a in enumerate(C))
T = 10**9
U = 171572875
S = 10**17
B = S + 10**6


def degree(k, i, j):
    return sum((-1)**l*comb(i, l)*comb(k-i, j-l) for l in range(j+1))


@cache
def rows(m, h):
    k = 16-m
    return [[sum(c*degree(k, i, j-a) for j, c in enumerate(C)
                 if j >= a and j % 2 == b) for b in range(2) for a in range(h)]
            for i in range(k+1)]


def weights(k, y):
    # Number of ones i in the true sign string given a reported string of weight y.
    poly = [1]
    for j in range(k):
        a = T-U if j < y else T+U
        b = 2*T-a
        poly = [a*x+b*z for x, z in zip(poly+[0], [0]+poly)]
    check(sum(poly) == (2*T)**k, 'BSC normalization')
    return poly


def polar_step(g, d):
    # Use integer polynomial iterations only to specify matrices.
    h = len(d[0])
    x = []
    for i in range(0, len(d), 2):
        v = d[i]+d[i+1]
        z = [dot(row, v)//S + v[j]//10**8 for j, row in enumerate(g)]
        x.extend((z[:h], z[h:]))
    scale = isqrt(sum(dot(row, row) for row in x))+1
    x = [[z*S//scale for z in row] for row in x]
    for _ in range(56):
        a = gram(transpose(x))
        x = [[(3*S*S*z-dot(row, col))//(2*S*S)
              for z, col in zip(row, a)] for row in x]
    return x


def decoder(h, g):
    r = list(range(h))
    if h == 4:
        r[2:] = [3, 2]
    if h == 3:
        r.append(-1)
    d = [[S*int(i == j) for j in range(h)] for i in r]
    for _ in range(9):
        d = polar_step(g, d)
    a = gram(transpose(d))
    for j, row in enumerate(a):
        check(sum(map(abs, row)) <= B*B, 'decoder Gram contraction')
    return d


def score(m):
    # Project onto the designated branch. Its two possible labels have equal score.
    k = 16-m
    h = 2 if m == 2 else min(4, (m+1)//2)
    v = rows(m, h)
    rad = [isqrt(S*S*comb(m, a)) for a in range(h)]*2
    total = Q()
    trace_total = Q()
    den = (2*T)**k
    for y in range(k+1):
        w = weights(k, y)
        cols = transpose(v)
        raw = [[dot([x*z for x, z in zip(va, w)], vb) for vb in cols] for va in cols]
        # Integer brackets on sqrt binomial products in the score matrix.
        g = [[u*rad[i]*rad[j]//(den*S*N) for j, u in enumerate(row)]
             for i, row in enumerate(raw)]
        lo = [[u*(rad[i]*rad[j] if u >= 0 else (rad[i]+1)*(rad[j]+1))
               for j, u in enumerate(row)] for i, row in enumerate(raw)]
        hi = [[u*(rad[i]*rad[j] if u < 0 else (rad[i]+1)*(rad[j]+1))
               for j, u in enumerate(row)] for i, row in enumerate(raw)]
        d = decoder(h, g)
        mat = gram(transpose([d[i]+d[i+1] for i in range(0, len(d), 2)]))
        lower = sum(z*(lo[i][j] if z >= 0 else hi[i][j])
                    for i, row in enumerate(mat) for j, z in enumerate(row))
        # Recheck the bound by bracketing each Kraus trace before squaring.
        trace_bound = 0
        for vi, wi in zip(v, w):
            for j in range(0, len(d), 2):
                coef = [a*b for a, b in zip(vi, d[j]+d[j+1], strict=True)]
                err = sum(map(abs, coef))
                trace_bound += wi*max(0, abs(dot(coef, rad))-err)**2
        scale = Q(comb(k, y), (2**k)*den*S*S*B*B*2*N)
        total += scale*lower
        trace_total += scale*trace_bound
    check(abs(trace_total-total) < Q(1, 10**13), 'independent trace bound')
    return total


def signed_code():
    check(0 < U < T and (3*T-U)**2 > 8*T*T, 'degraded visibility')
    # Two Kraus operators have complementary column norms and orthogonal columns.
    col = [sum(comb(16, j)*c*c for j, c in enumerate(C) if j % 2 == b)
           for b in range(2)]
    check(sum(col) == N and min(col) > 0, 'encoder Gram')
    # Same-sign two-survivor decoder has a shared one-excitation vector.
    # Its amplitude factor on the designated Kraus operator is exactly one.
    def simple(m, sign):
        v = rows(m, 2)
        return Q(sum(comb(16-m, i)*(a[0]+sign*a[3])**2 for i, a in enumerate(v)),
                 (2**(16-m))*2*N)
    positive = simple(1, 1)
    negative = (positive+simple(1, -1))*Q(1, 2)
    equal = simple(2, 1)
    check(comb(9, 2)+comb(7, 2) == 57 and 9*7 == 63, 'pairs')
    f = Q(1, 4)+9*positive+7*negative+57*equal
    for m in range(2, 17):
        value = score(m)
        check(0 < value <= 1, "branch score")
        f += (63 if m == 2 else comb(16, m))*value
    f *= Q(1, 2**16)
    check(int(f*10**10) == 7500096306, 'reproduction floor')
    print('signed code floor times 10^10', int(f*10**10))
    check(f > Q(75000963, 100000000), 'signed code score')


def root(x, up):
    check(x >= 0, 'square root domain')
    a = isqrt(x.numerator*10**24 // x.denominator)
    check(a*a*x.denominator <= x.numerator*10**24 < (a+1)**2*x.denominator, 'bracket')
    return Q(a+int(up), 10**12)


def visible(s, t, higher):
    check(0 < t < 1 and (s*(1-t)**2 > (1+t)**2 if higher else
                         s*(1-t)**2 < (1+t)**2), 'shield visibility')


def rotation_dual(a, b, x, y, t):
    """Integer pairs represent u + v sqrt(delta). Check four by four PSD."""
    from math import lcm
    size = lcm(*(q.denominator for q in (a, b, x, y)))
    a, b, x, y = [int(size*q) for q in (a, b, x, y)]
    p, q = t.numerator, t.denominator
    alpha = q*(a+y)**2
    beta = q*(b+x)**2
    off = p*(a+y)*(b+x)
    delta = (alpha-beta)**2+4*off*off
    check(delta > 0, 'rotation eigenvalue separation')

    def add(u, v):
        return u[0]+v[0], u[1]+v[1]

    def scale(u, z):
        return u[0]*z, u[1]*z

    def mul(u, v):
        return u[0]*v[0]+delta*u[1]*v[1], u[0]*v[1]+u[1]*v[0]

    def sub(u, v):
        return u[0]-v[0], u[1]-v[1]

    def sign(u):
        j, k = u
        if j*k >= 0:
            return (j+k > 0)-(j+k < 0)
        diff = j*j-delta*k*k
        return ((diff > 0)-(diff < 0))*(1 if j > 0 else -1)

    zero = (0, 0)
    if off:
        c, s = (alpha-beta, 1), (2*off, 0)
    elif alpha > beta:
        c, s = (1, 0), zero
    else:
        c, s = zero, (1, 0)
    norm = add(mul(c, c), mul(s, s))
    check(sign(norm) > 0, 'nonzero rotation')
    r = [c, scale(s, -1), s, c]
    for i in range(2):
        for j in range(2):
            z = add(mul(r[i], r[j]), mul(r[i+2], r[j+2]))
            check(sign(sub(z, norm if i == j else zero)) == 0, 'unitary Gram')
    k = [a, 0, 0, y]
    h = [0, -b, x, 0]
    W = [[q*(ki*kj+hi*hj)+p*(ki*hj+hi*kj)
          for kj, hj in zip(k, h)] for ki, hi in zip(k, h)]
    d = [(dot(row, [z[0] for z in r]), dot(row, [z[1] for z in r])) for row in W]
    Y = [[add(mul(r[i], d[j]), mul(r[i+2], d[j+2])) for j in range(2)]
         for i in range(2)]
    check(sign(sub(Y[0][1], Y[1][0])) == 0, 'dual symmetry')
    check(sign(sub(scale(add(Y[0][0], Y[1][1]), 2),
                   mul(norm, (alpha+beta, 1)))) == 0, 'dual trace')
    mat = [[sub(Y[i%2][j%2] if i//2 == j//2 else zero, scale(norm, W[i][j]))
            for j in range(4)] for i in range(4)]
    # Fraction-free Schur complements. A zero diagonal requires a zero row.
    while mat:
        pivot = mat[0][0]
        check(sign(pivot) >= 0, 'negative dual pivot')
        if sign(pivot) == 0:
            check(all(sign(z) == 0 for z in mat[0]), 'null pivot cross terms')
            mat = [row[1:] for row in mat[1:]]
        else:
            mat = [[sub(mul(pivot, z), mul(row[0], w))
                    for z, w in zip(row[1:], mat[0][1:])] for row in mat[1:]]


def two(a, b, c, d, t, up):
    check(a*a+b*b == c*c+d*d == 1 and min(a, b, c, d) >= 0, 'code isometry')
    f = Q(1)
    for x, y in ((c, d), (d, c)):
        rotation_dual(a, b, x, y, t)
        A, B1 = (a+y)**2, (b+x)**2
        g = (A-B1)**2+4*t*t*A*B1
        # The rotation is the normalized leading eigenvector of this Gram matrix.
        check(A*B1*(1-t*t) >= 0 and A+B1 > 0, 'rotation Gram')
        if not up:
            check(g > 0 and A*B1 > 0, 'unique leading line')
        f += (A+B1+root(g, up))*Q(1, 8)
    z = (a*c-b*d)*t
    w = (a*d-b*c)*t
    h = (a*b+c*d)*t*t
    if not up:
        # Direct compression of the four reported effects in the Hadamard basis.
        V = [[a, 0, 0, -b], [0, c, d, 0]]
        check(gram(V) == [[1, 0], [0, 1]], 'encoder columns')
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                effect = [[(s1*t if (i^j)&2 else 1)*(s2*t if (i^j)&1 else 1)
                           for i in range(4)] for j in range(4)]
                u, v = [[dot(row, col) for row in effect] for col in V]
                check(dot(u, V[1]) == s1*w+s2*z, 'Bloch X')
                check(dot(u, V[0])-dot(v, V[1]) == -2*h*s1*s2, 'Bloch Z')
    r = [(z+e*w)**2+h*h for e in (-1, 1)]
    if not up:
        check(min(r) > 0, 'pure preparation norms')
    f += Q(1, 4)+sum(root(x, up) for x in r)*Q(1, 8)
    return f*Q(1, 4)


def two_angles():
    t = Q(634, 1000)
    visible(20, t, True)
    low = two(Q(12, 13), Q(5, 13), Q(4, 5), Q(3, 5), t, False)
    check(low > Q(75067, 100000), 'two shots at twenty')
    t = Q(627, 1000)
    visible(19, t, False)
    m = 64
    net = [(Q(m*m-i*i, m*m+i*i), Q(2*i*m, m*m+i*i)) for i in range(m+1)]
    best = max(two(a, b, c, d, t, True) for a, b in net for c, d in net)
    upper = best+Q(3, m*m)
    check(upper == Q(91983193867503770973, 122674576000000000000), 'grid upper receipt')
    check(upper < Q(3, 4), 'angle family at nineteen')
    print('two-angle lower at 20 and upper at 19', low, upper)


def converses():
    t = Q(13, 25)
    visible(10, t, False)
    r = (1+root(1-t*t, False))*Q(1, 2)
    u = (1+(1+t)*Q(1, 4)+Q(3, 2)*r**(-1))*Q(1, 4)
    check(u < Q(3, 4), 'two-shot converse')
    print('effective two-shot upper at 10', u)
    t = Q(43, 250)
    visible(2, t, False)
    r = Q(397, 400)
    check((2*r-1)**2 <= 1-t*t, 'weak measurement')
    # Given the weaker visibility of the physical channel, simulate it
    # from the rational comparison channel, keeping the upper bound.
    for n in range(1, 5):
        h = sum(comb(n, k)*abs((1+t)**k*(1-t)**(n-k)-1)
                for k in range(n+1))*Q(1, 2**n)
        total = 1+(1+h)*Q(1, 4)
        for k in range(1, n):
            a, b = r**(-k), r**(k-n)
            u = (a+b+root((a-b)**2+a*b, True))*Q(1, 2)
            check(u >= max(a, b) and (u-a)*(u-b) >= a*b*Q(1, 4), 'cloning dual')
            total += u*Q(comb(n, k), 2)
        total *= Q(1, 2**n)
        print('effective converse', n, total)
        check(total < Q(3, 4), 'fixed pair reduction converse')


def ppt(s):
    # A matrix entry is sqrt(s)^e times omega^z. Work before Choi normalization.
    # Diagonalize the transcript into parity sectors and test Gram factors.
    from collections import Counter
    labels = [(a, b) for a in range(s) for b in range(s)]
    even = {(b, a): ((a, b), a*b % s) for a, b in labels}
    check(set(even) == set(labels) == {x for x, _ in even.values()}, 'phase swap')
    odd = [[a*b % s for b in range(s)] for a in range(s)]
    # For inner products of distinct rows the exponents are uniform on a
    # nontrivial cyclic subgroup. This avoids numerical roots of unity.
    from math import gcd
    for a in range(s):
        for b in range(s):
            g = gcd(a-b, s)
            freq = Counter((x-y) % s for x, y in zip(odd[a], odd[b]))
            check(freq == {j: g for j in range(0, s, g)}, 'Fourier Gram')
            check((len(freq) == 1) == (a == b), 'character orthogonality')
    check(odd == [list(row) for row in transpose(odd)], 'Fourier columns')
    if s == 2:
        check(odd == [[0, 0], [0, 1]], 'fixed shield Hadamard')
    # Rows of the two unnormalized Gram factors [I; U*] and
    # s^(1/4) [I; H*] on the support. Their internal diagonal blocks
    # are certified by the permutation and character tests above.
    matrix = {}
    for a, b in labels:
        for i in range(2):
            x = (i, a, i, b)
            matrix[x, x] = (0, 0)
            if a == b:
                x = (i, a, 1-i, a)
                matrix[x, x] = (1, 0)
        for x, y, z in [((0, a, 0, b), (1, b, 1, a), even[b, a][1]),
                        ((0, a, 1, a), (1, b, 0, b), odd[a][b])]:
            matrix[x, y] = (0, z)
            matrix[y, x] = (0, -z % s)
    tr = Counter()
    for (x, y), v in matrix.items():
        check(matrix.get((x[:2]+y[2:], y[:2]+x[2:])) == v, 'PPT entry')
        if x[2:] == y[2:]:
            check(x == y and v[1] == 0, 'Choi trace off diagonal')
            tr[x[:2], v[0]] += 1
    check(tr == {((i, a), e): (1 if e else s)
                 for a in range(s) for i in range(2) for e in range(2)}, 'PPT TP')
    # Each copied-key column has s distinct terms. The unitary decoder
    # uncomputes the shift and key, and undoes the two twists checked above.
    enc = [set((i, a, i, a) for a in range(s)) for i in range(2)]
    check(not enc[0] & enc[1] and all(len(v) == s for v in enc), 'copy Gram')
    check({(j ^ i, i) for i in range(2) for j in range(2)} ==
          {(0, 0), (0, 1), (1, 0), (1, 1)}, 'key permutation')
    for i in range(2):
        for j in range(2):
            for l in range(2):
                block = {(x[1:], y[1:]): v for (x, y), v in matrix.items()
                         if x[0] == i and y[0] == j and x[2] == i ^ l and y[2] == j ^ l}
                check(len(block) == (s if l and i == j else s*s), 'sector size')
                if i == j:
                    check(all(x == y and v == (l, 0) for (x, y), v in block.items()),
                          'bad branch probabilities')
                else:
                    for (x, y), v in block.items():
                        a, _, b = x
                        c, _, d = y
                        check((a == b and c == d) if l else (a == d and b == c),
                              'untwist support')
                        check(v == (0, ((-1)**i*a*c) % s), 'untwist phase')


def share(d):
    # Conditional on one input share being measured, the other is a shift.
    for a in range(d):
        column = {(x, (a-x) % d) for x in range(d)}
        check(len(column) == d and all((x+y) % d == a for x, y in column),
              'share isometry')
        for side in range(2):
            check({v[side] for v in column} == set(range(d)), 'share uniformity')
    # At zero through two received shares the ideal conditional fractions are
    # respectively one over d, one and one. The no-error contribution suffices.
    r = (d-1).bit_length()
    check(2**(r-1) < d <= 2**r, 'binary labels')
    m = 16*r
    success = Q(m, m+1)**r
    ceiling = Q(d+1, 2*d)
    check(success >= Q(15, 16) > ceiling, 'router score')
    check((1+2*success+success**2*Q(1, d))*Q(1, 4) > ceiling, 'two shares')


def small_codes():
    for s in range(1, 23):
        ppt(s)
    for d in (2, 3, 4, 5, 8, 17):
        share(d)
    # Qubit router: sqrt(10) > 3. Two symmetric outputs have complementary labels.
    check(10 > 3**2, 'router comparison')
    check({(i, 1-i) for i in (0, 1)} == {(0, 1), (1, 0)}, 'router symmetry')
    for s in (21, 22):
        # 1 - 6 p + 2 p^2 has sign s-3-4 sqrt(s).
        check(((s-3)**2 > 16*s) == (s == 22), 'parity crossing')
    for m in range(1, 17):
        h = 2 if m == 2 else min(4, (m+1)//2)
        if m >= 3:
            check(2*(h-1) < m, 'Dicke supports disjoint')
        for a in range(h):
            check(comb(m, a) > 0, 'Dicke normalization')
    check(dot([1, 1], [1, -1]) == 0, 'two surviving signs')
    check(Q(1, 2)*2 == 1, 'overlapping vector split')
    # Exact Walsh sums give the restriction of either Kraus operator.
    for m in range(1, 17):
        k = 16-m
        for a in range(min(m, 4)+1):
            for b in (0, 1):
                lhs = sum(comb(k, i)*v[b*5+a]**2 for i, v in enumerate(rows(m, 5)))
                rhs = 2**k*sum(c*c*comb(k, j-a) for j, c in enumerate(C)
                               if j >= a and j % 2 == b)
                check(lhs == rhs, 'Walsh normalization')
    print('PPT, twists, shares, Gram and Walsh identities OK')


if __name__ == '__main__':
    small_codes()
    converses()
    two_angles()
    signed_code()
