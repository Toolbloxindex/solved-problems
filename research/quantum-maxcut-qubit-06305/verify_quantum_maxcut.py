"""Reproduce the rational certificates in QUANTUM_MAXCUT_RESULTS.md."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, isqrt

checks = 0


def require(condition, detail):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(detail)


def atan_bounds(d):
    # Alternating series at 1/d. The first 20 terms stop on a negative term.
    lo = sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(20))
    return lo, lo + Q(1, 41*d**41)


def pi_bounds():
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    lo, hi = 16*a-4*d, 16*b-4*c
    require(3 < lo < hi < Q(22, 7) and hi-lo < Q(1, 10**26), "Machin")
    degree_bound = (1+Q(28, 33)*Q(17, 50))/Q(101, 50)
    require(degree_bound == Q(2126, 3333) > Q(1263, 2000), "degree 100")
    return lo, hi


def half(n):
    return Q(factorial(2*n), 4**n * factorial(n))


def raw_theta(n):
    # Coefficient in T(t)/(pi^2 (1-t^2)^(3/2)).
    ans = Q(0)
    radial = 2**(n+1)*half(n+1)
    for i in range(n+1):
        j = n-i
        angular = half(i+1)*half(j)/(2*factorial(n+1))
        even = Q(comb(2*i, i), 4**i*factorial(2*i)*factorial(2*j))
        odd = Q(0)
        if j:
            odd = Q(comb(2*i+2, i+1),
                    4**(i+1)*factorial(2*i+1)*factorial(2*j-1))
        ans += (radial*angular)**2 * (even+odd)
    return ans


def poch(a, n):
    p = Q(1)
    for k in range(n):
        p *= a+k
    return p


def kampe(n, a, b, c, d):
    # Independent expansion of the special function in (14).
    if n < 0:
        return Q(0)
    return (poch(a, n)/poch(b, n))**2 * sum(
        poch(Q(3, 2), i)**2 * poch(d, n-i) /
        (poch(c, i)*factorial(i)*factorial(n-i)) for i in range(n+1))


def verify_kernels(n, raw):
    for k in range(n+1):
        e = kampe(k, Q(3, 2), 2, 1, Q(1, 2))
        o = kampe(k-1, Q(5, 2), 3, 2, Q(3, 2))
        require(16*raw[k] == e+Q(9, 32)*o, "meridional closed form")
        for d in (2, 3):
            # Before and after the Euler transformation, divided by C_d.
            raw_f = [poch(Q(d+1, 2), i)**2 /
                     (poch(Q(d+2, 2), i)*factorial(i)) for i in range(k+1)]
            actual = sum(poch(Q(-d, 2), j)*raw_f[k-j]/factorial(j)
                         for j in range(k+1))
            expected = poch(Q(1, 2), k)**2/(poch(Q(d+2, 2), k)*factorial(k))
            require(actual == expected, "spherical kernel transformation")


# In the continuum proof, an integer z represents z/S, including at box ends.
S = 10**12


def floor_scaled(q):
    return q.numerator*S//q.denominator


def mul(x, y):
    return x*y//S


def up(x, y):
    return -((-x*y)//S)


def root(x):
    return isqrt(x*S)


def root_up(x):
    r = isqrt(x*S)
    return r + (r*r != x*S)


def coefficients(n):
    lo, hi = pi_bounds()
    f, p, t, t_upper = [], [], [], []
    raw = [raw_theta(i) for i in range(n+1)]
    verify_kernels(n, raw)
    binom = [Q(1)]
    a, b = 8/(3*hi), lo/4
    for i in range(n+1):
        if i:
            binom.append(binom[-1]*Q(2*i-5, 2*i))
        c = sum(raw[i-j]*binom[j] for j in range(i+1))
        if i < 3:
            require(c == (Q(1, 16), Q(21, 1024), Q(429, 65536))[i], "T coefficient")
        f.append(floor_scaled(a))
        p.append(floor_scaled(b))
        t.append(floor_scaled(c*lo*lo))
        t_upper.append(-floor_scaled(-c*hi*hi))
        a *= Q((2*i+1)**2, (2*i+5)*(2*i+2))
        b *= Q((2*i+1)**2, (2*i+4)*(2*i+2))
    for row in (f, p, t, t_upper):
        require(min(row) > 0 and sum(row) < S, "kernel coefficients")
    require(all(a <= b for a, b in zip(t, t_upper)), "T enclosure")
    return f, p, t, t_upper


F3, F2, TH, TH_UP = coefficients(12)


def poly_lower(row, t):
    z = row[-1]
    for i in range(len(row)-2, -1, -1):
        z = row[i] + mul(z, t)
    return z


@lru_cache(maxsize=4096)
def kernels(x, high):
    lo = (S+2*x)//3
    hi = (S+2*high+2)//3
    q = mul(lo, lo)
    qhi = up(hi, hi)
    # Round early coefficients up, then put the residual at the next power.
    tmax = S-sum(TH_UP)
    for a in reversed(TH_UP):
        tmax = a+up(qhi, tmax)
    return (mul(lo, poly_lower(F3, q)), mul(lo, poly_lower(F2, q)),
            poly_lower(TH, q), tmax)


@lru_cache(maxsize=4096)
def decay(b):
    # e^(-b/2) is bounded below by the odd partial sum.
    den = 2*S
    num = sum((-b)**i * den**(7-i) * (5040//factorial(i)) for i in range(8))
    return num*S//(5040*den**7)


def exp_gain(q):
    # e^q - 1, nonnegative terms only
    a = 0
    for i in range(9, 0, -1):
        a = q*(S+a)//(S*i)
    return a


def charge(x, b, full, K, B):
    # Lower bound on the squared proposal at the bottleneck end.
    if full and (S+x)*(K-B) >= S*K:
        return mul(B, x)
    c = root_up(S-b*S//K)
    d = max(0, root(S+x)-c)
    return mul(K, mul(d, d))


# name, K, B, requested ratio, stronger bound certified for the ideal rounding
CASES = (
    ("general", 273*S//100, 17*S//100, Q(6305, 10000), Q(63052, 100000)),
    ("triangle-free", 3*S, 168*S//1000, Q(6315, 10000), Q(63152, 100000)),
    ("bipartite", 4*S, 6931*S//10000, Q(8535, 10000), Q(85352, 100000)),
)


def bound_case(name, K, B, ratio, ideal):
    general = name == "general"
    bip = name == "bipartite"
    goal = floor_scaled(ideal)
    require(Q(goal, S) == ideal and ideal-ratio >= Q(1, 50000), "margin")
    require((ideal-ratio)/4 > 5*Q(1, 10**8), "finite precision")
    require(0 < B < S <= K and 2*B < K, "angle constants")
    for x in (-S, -S//2):
        lower = S if bip else S+(S+2*x)//3-B
        require(lower >= up(2*goal, S+x), "negative t")
    # Each type lists its b-interval, saturation flag and sin^2(psi).
    if general:
        mid = 11*S//100
        types = [(0, mid, False, 30*S//100), (mid, B, False, 42*S//100),
                 (B, B, True, 42*S//100)]
    else:
        types = [(0, B, False, S//2), (B, B, True, S//2)]
    partners = sorted(set((r, s) for _, r, _, s in types))
    leaves, deepest = 0, 0
    for low, high, full, s in types:
        for cap, r in partners:
            A = decay(cap)
            cc = root(mul(S-s, S-r))
            ss = root_up(up(s, r))
            sc, cs = root(mul(s, S-r)), root(mul(S-s, r))
            boxes = [(-S//2, S, low, high, 0)]
            while boxes:
                x, X, b, H, depth = boxes.pop()
                a = decay(H)
                v2 = exp_gain(charge(x, b, full, K, B))
                v = root(v2)
                prod = mul(mul(a, A), S+v2)
                if bip:
                    lower = S+prod+mul(a+A, v)
                else:
                    f, p, t, tmax = kernels(x, X)
                    g = mul(sc, t)+mul(cs, p)
                    h = mul(cs, t)+mul(sc, p)
                    lower = S+mul(f, prod)+mul(mul(a, g)+mul(A, h), v)
                    if general and x*K <= 2*B*S:
                        loss = max(0, up(ss, tmax)-mul(cc, p))
                        lower -= up(loss, root_up(up(H, cap)))
                need = up(2*goal, S+X)
                if lower >= need:
                    require(lower >= need and 0 <= v2 <= 10*S, "box bound")
                    leaves += 1
                    deepest = max(depth, deepest)
                    continue
                require(depth < 70, (name, x, X, b, H, cap, s, r, full, lower, need))
                if X-x >= H-b:
                    z = (x+X)//2
                    require(x < z < X, "x subdivision")
                    boxes.extend(((x, z, b, H, depth+1), (z, X, b, H, depth+1)))
                else:
                    z = (b+H)//2
                    require(b < z < H, "b subdivision")
                    boxes.extend(((x, X, b, z, depth+1), (x, X, z, H, depth+1)))
    print(name, "ratio", ratio, "ideal", ideal, "boxes", leaves, "depth", deepest, flush=True)


# Real integer matrices. L_ij is twice the singlet projector.
def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def linear(*terms):
    n = len(terms[0][1])
    return [[sum(c*A[i][j] for c, A in terms) for j in range(n)] for i in range(n)]


def mm(A, B):
    n = len(A)
    out = [[0]*n for _ in range(n)]
    for i, row in enumerate(A):
        for k, a in enumerate(row):
            if a:
                for j, b in enumerate(B[k]):
                    out[i][j] += a*b
    return out


def psd(A):
    # Rational Schur elimination, including the singular case.
    D = [list(map(Q, row)) for row in A]
    n = len(D)
    require(all(D[i][j] == D[j][i] for i in range(n) for j in range(i)), "symmetry")
    for i in range(n):
        p = D[i][i]
        require(p >= 0, "negative pivot")
        if not p:
            require(not any(D[i][i:]), "nonzero row at zero pivot")
            continue
        indices = [j for j in range(i+1, n) if D[i][j]]
        for j in indices:
            m = D[i][j]/p
            for k in indices:
                if k >= j:
                    D[j][k] -= m*D[i][k]


def sign(z, i):
    return 1-2*((z & i).bit_count() % 2)


def pauli(label, e):
    # i^k X^x Z^z, with Y = i XZ.
    x = z = k = 0
    for op, i in zip(label, e):
        if op in "XY":
            x |= 1 << i
        if op in "YZ":
            z |= 1 << i
        k += int(op == "Y")
    return x, z, k


def twice_projector(n, e):
    N = 1 << n
    A = eye(N)
    i, j = e
    for b in range(N):
        different = ((b >> i) ^ (b >> j)) & 1
        to = b ^ (different << i) ^ (different << j)
        A[to][b] -= 1
    P = eye(N)
    for op in ("XX", "YY", "ZZ"):
        x, z, k = pauli(op, e)
        for b in range(N):
            P[b ^ x][b] -= (-1)**(k//2)*sign(z, b)
    require(P == linear((2, A)) == mm(A, A), "Pauli and projector identities")
    return A


def three_sites():
    A, B, C = [twice_projector(3, e) for e in combinations(range(3), 2)]
    D = linear((1, C), (-1, A), (-1, B))
    T = linear((1, A), (1, B), (1, C))
    require(mm(T, T) == linear((3, T)), "triangle SOS")
    psd(linear((3, eye(8)), (-1, T)))
    require(linear((1, mm(A, B)), (1, mm(B, A))) == linear((-1, D)), "Jordan product")
    # Polynomial array indexed by exponent of b in a^2 A + ab D + b^2 B.
    W = [A, D, B]
    for k in range(5):
        pairs = [(i, k-i) for i in range(3) if 0 <= k-i <= 2]
        lhs = linear(*[(1, mm(W[i], W[j])) for i, j in pairs])
        rhs = linear(*[(2*(1, -1, 1)[i], W[j]) for i, j in pairs])
        require(lhs == rhs, ("pencil coefficient", k))


def four_sites(H):
    # Squares of collective Pauli operators, including the sign from i^2.
    squares = []
    for op in "XYZ":
        A = [[0]*16 for _ in range(16)]
        for i in range(4):
            x, z, k = pauli(op, (i,))
            for b in range(16):
                A[b ^ x][b] += sign(z, b)
        R = linear(((-1)**k, mm(A, A)))
        psd(R)
        squares.append((1, R))
    require(linear(*squares) == linear((24, eye(16)), (-8, H)), "K4 SOS")


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def exact_moments(n, state, edges):
    # Rephase the Hermitian Pauli basis to X^x Z^z for an entirely real Gram.
    N = 1 << n
    labels = [(x, z) for x in range(N) for z in range(N) if (x | z).bit_count() <= 2]
    columns = [[sign(z, b ^ x)*state[b ^ x] for b in range(N)] for x, z in labels]
    norm = dot(state, state)

    @lru_cache(None)
    def moment(x, z):
        return sum(sign(z, b)*state[b ^ x]*state[b] for b in range(N))

    G = []
    for (x, z), v in zip(labels, columns):
        row = []
        for (u, w), t in zip(labels, columns):
            a = sign(z, x ^ u)*moment(x ^ u, z ^ w)
            require(a == dot(v, t), "moment Gram factorization")
            row.append(a)
        G.append(row)
    psd(G)
    corr = []
    for i in range(n):
        row = []
        for j in range(n):
            mask = (1 << i) ^ (1 << j)
            row.append(moment(mask, 0)+moment(0, mask)+(-1 if i != j else 1)*moment(mask, mask))
        corr.append(row)
    psd(corr)
    p = {}
    for i, j in combinations(range(n), 2):
        a = Q(norm-corr[i][j], 4*norm)
        require(0 <= a <= 1, "projector range")
        p[i, j] = p[j, i] = a
    for i, j, k in combinations(range(n), 3):
        data = (p[i, j], p[i, k], p[j, k])
        require(sum(data) <= Q(3, 2), "triangle")
        for a, b, d in (data, data[1:]+data[:1], data[2:]+data[:2]):
            require((a+b-d)**2 <= 4*a*b, "two projectors")
    for i in range(n):
        incident = [p[i, j] for j in range(n) if (min(i, j), max(i, j)) in edges]
        require(sum(max(0, 2*a-1) for a in incident) <= 1, "linear star")
        # On these examples sqrt(2p) has a common radical denominator.
        for D in range(1, 101):
            y = sorted([isqrt(int(2*a*D)) for a in incident], reverse=True)
            if [k*k for k in y] == sorted([2*a*D for a in incident], reverse=True):
                break
        else:
            raise ArithmeticError("missing common radical")
        candidates = [Q(sum(y[:k]), k+1) for k in range(len(y)+1)]
        require(min(c*c+sum(max(0, v-c)**2 for v in y) for c in candidates) <= D,
                "feasible star budget")
        for d in range(1, len(y)+1):
            require((d+1)*dot(y[:d], y[:d])-sum(y[:d])**2 <= (d+1)*D,
                    "star subset")
    moment.cache_clear()
    return p


def local_apply(state, i, q):
    # Unnormalized w I - i(x X + y Y + z Z). Store real and imaginary parts.
    R, J = state
    w, x, y, z = q
    a, b = [0]*len(R), [0]*len(R)
    for v in range(len(R)):
        u = v ^ (1 << i)
        s = sign(1 << i, v)
        a[v] = w*R[v]+s*z*J[v]-s*y*R[u]+x*J[u]
        b[v] = w*J[v]-s*z*R[v]-s*y*J[u]-x*R[u]
    return a, b


def axes(q):
    w, x, y, z = q
    d = dot(q, q)
    m = [[d-2*(y*y+z*z), 2*(x*y+w*z), 2*(x*z-w*y)],
         [2*(x*y-w*z), d-2*(x*x+z*z), 2*(y*z+w*x)],
         [2*(x*z+w*y), 2*(y*z-w*x), d-2*(x*x+y*y)]]
    require(all(dot(a, b) == (d*d if i == j else 0)
                for i, a in enumerate(m) for j, b in enumerate(m)), "frame Gram")
    return [[Q(k, d) for k in row] for row in m]


def expect(state, e, label, norm):
    R, J = state
    x, z, k = pauli(label, e)
    re = im = 0
    for b in range(len(R)):
        a = b ^ x
        re += sign(z, b)*(R[a]*R[b]+J[a]*J[b])
        im += sign(z, b)*(R[a]*J[b]-J[a]*R[b])
    for _ in range(k):
        re, im = -im, re
    require(im == 0, "Hermitian Pauli")
    return Q(re, norm)


def law(n, e, factors):
    i, j = e
    A = B = minus = plus = 1
    for k in range(n):
        if k not in e:
            c, s = factors.get((i, k), (1, 0))
            d, t = factors.get((j, k), (1, 0))
            A *= c
            B *= d
            minus *= c*d+s*t
            plus *= c*d-s*t
    zz, yy = Q(minus+plus, 2), Q(minus-plus, 2)
    require(1 >= zz >= A*B and yy >= 0, "triangle signs")
    require(yy*yy <= (1-A*A)*(1-B*B), "sine covariance")
    t = factors[e][1]
    return {"ZZ": zz, "YY": yy, "YX": t*A, "XY": t*B}


def circuit(n, edges, matrices, mode, colors):
    size = 1 << n
    R, J = [1]+[0]*(size-1), [0]*size
    factors = {}
    norm = 1
    triples = ((12, 5, 13), (4, 3, 5), (24, 7, 25), (40, 9, 41))
    for h, e in enumerate(edges):
        i, j = e
        a, b, d = triples[h % len(triples)] if mode else (1, 0, 1)
        require(a*a+b*b == d*d and a >= b >= 0, "gate normalization")
        factors[e] = factors[j, i] = Q(a*a-b*b, d*d), Q(2*a*b, d*d)
        x = (1 << i) | (1 << j)
        R, J = ([a*R[k]-b*J[k ^ x] for k in range(size)],
                [a*J[k]+b*R[k ^ x] for k in range(size)])
        norm *= d*d
    require(dot(R, R)+dot(J, J) == norm, "circuit norm")
    quats = [(i+2, 1-i, 2+i % 3, 3-2*i) for i in range(n)]
    if mode == 2:
        quats = [(0, 1, -1, 0) if c else (1, 0, 0, 0) for c in colors]
    frames = [axes(q) for q in quats]
    lab = (R, J)
    mass = norm
    for i, q in enumerate(quats):
        lab = local_apply(lab, i, q)
        mass *= dot(q, q)
    require(sum(dot(v, v) for v in lab) == mass, "laboratory norm")
    for e in edges:
        i, j = e
        values = law(n, e, factors)
        energy = Q(1, 4)
        for a, b in product(range(3), repeat=2):
            label = "XYZ"[a]+"XYZ"[b]
            z = values.get(label, 0)
            require(expect((R, J), e, label, norm) == z, ("local tensor", label))
            energy -= z*dot(frames[i][a], frames[j][b])/4
        direct = Q(sum(dot(v, [dot(row, v) for row in matrices[e]]) for v in lab), 2*mass)
        require(energy == direct, "laboratory energy")
        if mode == 2:
            require(colors[i] != colors[j] and values["YY"] == 0, "bipartition")
            require(4*direct == 1+sum(values.values()), "cut frame")
        if mode == 0:
            require(4*direct == 1-dot(frames[i][2], frames[j][2]), "product state")


def small_graphs():
    three_sites()
    for name in ("K2", "K3", "K4", "P3", "C4", "star3", "star4", "star5", "weighted"):
        n = {"K2": 2, "K3": 3, "K4": 4, "P3": 3, "C4": 4,
             "star3": 4, "star4": 5, "star5": 6, "weighted": 4}[name]
        N = 1 << n
        state = [0]*N
        weights = None
        colors = None
        if name.startswith("K"):
            edges = list(combinations(range(n), 2))
            opt = Q(n*(n+2)-3*(n % 2), 8)
            state[1], state[2] = 1, -1
            if n == 4:
                state = [0]*N
                state[5], state[6], state[9], state[10] = 1, -1, -1, 1
            if n == 2:
                colors = (0, 1)
        elif name == "C4":
            edges = [(0, 1), (1, 2), (2, 3), (0, 3)]
            colors = (0, 1, 0, 1)
            opt = Q(3)
            for k in range(N):
                if k.bit_count() == 2:
                    state[k] = 2 if k in (5, 10) else -1
        else:
            edges = [(0, j) for j in range(1, n)]
            colors = [0]+[1]*(n-1)
            r = [1, 2, 3] if name == "weighted" else [1]*(n-1)
            state[1] = sum(r)
            for j, a in enumerate(r, 1):
                state[1 << j] = -a
            opt = Q(n, 2)
            if name == "weighted":
                weights = [Q(2*a, sum(r)+a) for a in r]
                opt = Q(1)
        if weights is None:
            weights = [Q(1)]*len(edges)
        matrices = {e: twice_projector(n, e) for e in edges}
        H = linear(*[(w/2, matrices[e]) for w, e in zip(weights, edges)])
        if name == "K4":
            four_sites(H)
        gap = linear((opt, eye(N)), (-1, H))
        psd(gap)
        require(dot(state, state) and all(dot(row, state) == 0 for row in gap), "top eigenvector")
        p = exact_moments(n, state, edges)
        require(sum(w*p[e] for w, e in zip(weights, edges)) == opt, "SDP energy")
        for mode in range(3 if colors else 2):
            circuit(n, edges, matrices, mode, colors)
        print(name, "optimum", opt)


if __name__ == "__main__":
    for case, prior, gain in zip(
        CASES,
        (Q(15539, 25000), Q(7821, 12500), Q(839511, 10**6)),
        (Q(447, 50000), Q(291, 50000), Q(13989, 10**6)),
    ):
        require(case[3]-prior == gain > 0, "difference from cited ratio")
    small_graphs()
    for case in CASES:
        bound_case(*case)
    print("checks", checks, "failures", 0, "peak RSS (KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
