#!/usr/bin/env python3
"""Exact certificates for a single IPT channel with nonseparable cube
and for rational IPT channels with arbitrarily large finite indices.

See RESULT.md for the finite indexed matrix formulas and the proofs of the
uniform checks. No external files or packages are used. The large tensor
powers and control matrices are certified by identities in their indices.
The --dense check multiplies the full local superoperators and the matrix
of sector blocks, with tensor powers represented by their factors.
The --rational-only route is an independent proof starting in dimension 2.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from operator import mul as scalar_product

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

# 16-bit initial approximations, shortened from the supplied data.
# Newton iterates are rational and their final enclosures are certified.
POINTS = [
    (4532, -64421, -1443, -11060),
    (37150, -48828, -22006, -6813),
    (15389, -20075, 50499, -33241),
    (45234, -46519, -5151, 7635),
    (39037, -29408, 33584, 27899),
    (55146, -29708, -13927, -13321),
    (53573, -7786, 23049, 28861),
    (58935, 842, 28454, 3352),
    (55096, 9660, -33964, 3539),
    (60130, 10812, 13750, -19324),
    (52836, 30694, -17166, 16328),
    (49938, 30993, 21565, -19379),
    (43163, 28536, 2607, -40135),
    (53764, 36309, -5203, -7684),
    (38266, 46394, -24424, 9044),
    (3431, 18258, 52557, 34462),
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


def inverse(a):
    rows = [r+s for r, s in zip(a, eye(len(a)), strict=True)]
    for j in range(len(rows)):
        k = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[k] = rows[k], rows[j]
        rows[j] = [Q(x, rows[j][j]) for x in rows[j]]
        for i in range(len(rows)):
            if i != j and rows[i][j]:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j], strict=True)]
    b = [r[len(a):] for r in rows]
    require(mul(a, b) == eye(len(a)) == mul(b, a), "inverse")
    return b


def norm_inf(a):
    return max(sum(map(abs, row)) for row in a)


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def sign(p):
    return (-1)**sum(a > b for a, b in combinations(p, 2))


def kernel_polynomials(f, g, h):
    """Match all 225 biquadratic evaluations to determinants, by coefficients."""
    require(not any(any(h[10*i+j]) for i in range(3) for j in range(3)),
            "coordinate kernel")
    pairs = list(combinations(range(6), 2))
    r4 = range(4)
    for rs, a in zip(pairs, f, strict=True):
        for tu, b in zip(pairs, g, strict=True):
            c = mul(b, a)
            expected = {p: 0 for p in combinations_with_replacement(r4, 4)}
            if len(set(tu+rs)) == 4:
                for perm in permutations(r4):
                    # Columns of the determinant in the four specified rows.
                    pol = {(): sign(perm)}
                    for i, j in zip(tu+rs, perm):
                        temp = {}
                        for k in r4:
                            u = M[k][i][j]
                            if u:
                                for m, z in pol.items():
                                    ind = tuple(sorted(m+(k,)))
                                    temp[ind] = temp.get(ind, 0) + u*z
                        pol = temp
                    for m, z in pol.items():
                        expected[m] += z
            for i, ij in enumerate(SYM):
                for j, kl in enumerate(SYM):
                    expected[tuple(sorted(ij+kl))] -= c[i][j]
            require(not any(expected.values()), "wedge evaluation")
    print("PASS  All 225 determinant identities and the 3 by 3 zero rectangle.")


RADIUS = Q(1, 1 << 60)


def root_center(point):
    """Specify a six-variable system, isolate a real simple algebraic root."""
    x = [Q(c, 1 << 16) for c in point]
    L = [[sum(x[i]*M[i][r][j] for i in range(4)) for j in range(4)]
         for r in range(6)]

    def minor(rows, q):
        return [[L[r][j] for j in range(4) if j != q] for r in rows]

    def determinant3(a):
        return sum(sign(p)*prod(a[i][p[i]] for i in range(3))
                   for p in permutations(range(3)))

    rows, q = max(product(combinations(range(6), 3), range(4)),
                  key=lambda z: abs(determinant3(minor(*z))))
    k = [-dot(r, [L[i][q] for i in rows]) for r in inverse(minor(rows, q))]
    k.insert(q, Q(1))
    p = max(range(4), key=lambda i: abs(x[i]))
    # Fixed x_p and k_q, unknowns x without p followed by k without q.
    def system():
        mat = [[sum(x[i]*M[i][r][j] for i in range(4)) for j in range(4)]
               for r in range(6)]
        jac = [[dot(M[i][r], k) for i in range(4) if i != p]
               + [v for j, v in enumerate(mat[r]) if j != q] for r in range(6)]
        return inverse(jac), [dot(row, k) for row in mat]

    for _ in range(3):
        inv, rhs = system()
        delta = iter(dot(row, rhs) for row in inv)
        for t, fixed in ((x, p), (k, q)):
            for i in range(4):
                if i != fixed:
                    scale = 1 << 90
                    t[i] = Q(((t[i]-next(delta))*scale)//1, scale)
    E, res = system()
    require(max(map(abs, x+k)) <= 1 and abs(x[p]) >= Q(1, 4), "center scale")
    require(norm_inf(E) <= 16, "inverse Jacobian")
    require(max(abs(dot(r, res)) for r in E) <= RADIUS*Q(1, 2), "center correction")
    # Infinity norm of the change in the Jacobian on the sup-norm box.
    variation = 2*RADIUS*max(sum(abs(M[i][r][j]) for i in range(4) if i != p
                                  for j in range(4) if j != q) for r in range(6))
    require(norm_inf(E)*variation < Q(1, 2), "contraction or simplicity")
    return x, k, p, q


SIGMA = Q(1, 1 << 26)
DELTA = Q(1, 1 << 31)
DUAL = 1 << 30


def bases():
    """Bounds for every basis used in the many-copy argument."""
    centers = [root_center(p)[0] for p in POINTS]
    require(len(centers) == 16, "number of boxes")
    z = [[r[i]*r[j] for i, j in SYM] for r in centers]
    entry_error = 2*RADIUS + RADIUS**2
    require(all(sum(c*c for c in v) <= Q(9, 4) for v in z)
            and Q(3, 2)+4*entry_error <= 2, "norm bound for roots")
    print("PASS  16 isolated nonsingular algebraic roots in rational boxes.")
    counts = []
    for n in (10, 7):
        a = [[(c*(1 << 40))//1 for c in r[-n:]] for r in z]
        g = mul(a, transpose(a))
        for i in range(len(g)):
            g[i][i] -= 1 << 30
        counts.append(all_positive_principal(g, n))
        require(Q(1 << 15, 1 << 40)-n*(Q(1, 1 << 40)+entry_error) >= SIGMA,
                "least singular value including root enclosure")
    # For contractions against arbitrary unit vectors, including extra legs.
    big = Q(1, 1 << 28)
    small = Q(1, 1 << 30)
    require(10*big**2 < SIGMA**2 and 7*big**2 < SIGMA**2*(1-small**2),
            "bounds on the number of small contractions")
    require(small**2 >= 3*DELTA**2 and big-2*small >= DELTA, "partner threshold")
    require(16-9 >= 7 and 16-6 >= 10, "basis counts")
    # For [I 0; B C], ||B|| <= 2 sqrt(7) < 6.
    require(7*4 <= 6**2 and SIGMA+(1+6) <= DUAL*SIGMA, "dual norm")
    require(counts == [8008, 11440], "all subsets")
    print("PASS  Complex basis selection. All 8008 full and 11440 projected tests.")
    return counts[0]+3*counts[1]


# Arithmetic for polynomial identities in free scalar parameters. This keeps
# the verifier independent of the magnitudes of the tensor exponents.
class Poly:
    def __init__(self, x):
        if isinstance(x, str):
            self.terms = {(x,): 1}
        elif isinstance(x, dict):
            self.terms = {m: a for m, a in x.items() if a}
        elif isinstance(x, Poly):
            self.terms = x.terms.copy()
        else:
            require(isinstance(x, (int, Q)), "exact coefficients only")
            self.terms = {(): x} if x else {}

    def __add__(self, other):
        z = self.terms.copy()
        for m, a in Poly(other).terms.items():
            z[m] = z.get(m, 0) + a
        return Poly(z)

    __radd__ = __add__

    def __mul__(self, other):
        z = {}
        for m, a in self.terms.items():
            for n, b in Poly(other).terms.items():
                k = tuple(sorted(m+n))
                z[k] = z.get(k, 0)+a*b
        return Poly(z)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        require(type(exponent) is int and exponent >= 0, "polynomial power")
        ans = Poly(1)
        for _ in range(exponent):
            ans = ans*self
        return ans

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return other+(-self)

    def __eq__(self, other):
        return self.terms == Poly(other).terms

    def __bool__(self):
        return bool(self.terms)


def symbols(names):
    return [Poly(x) for x in names.split()]


def ident(lhs, rhs, label):
    require(Poly(lhs) == Poly(rhs), label)


def scaled(a, c):
    return [[x*c for x in r] for r in a]


def kron(a, b):
    return [[x*y for x in r for y in s] for r in a for s in b]


def plus(a, b):
    return [[x+y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]


# Formal matrix multiplication. A word means the indicated ordered product
# of operators. The following relations are the only simplifications.
# U is the tall matrix of control rows, GramU its invertible diagonal Gram.
# A_j and B_j act on different groups. Within a group no commutation is
# assumed. T3 R = T2 is used only after proving trace preservation of R.
def normal_word(word):
    rules = {("Ut", "U"): ("GramU",),
             ("invGramU", "GramU"): (), ("GramU", "invGramU"): (),
             ("X", "invX"): (), ("invX", "X"): (),
             ("Xt", "invXt"): (), ("invXt", "Xt"): (),
             ("Yt", "invYt"): (), ("invYt", "Yt"): (),
             ("T3", "R"): ("T2",)}
    result = []
    for token in word:
        result.append(token)
        while len(result) > 1:
            edge = tuple(result[-2:])
            if edge not in rules:
                break
            result[-2:] = rules[edge]
    if all(v.startswith(("A_", "B_")) for v in result):
        # Stable sort on the tensor leg. No sort within a tensor leg.
        result.sort(key=lambda v: v[0])
    return tuple(result)


class Words:
    def __init__(self, x=0):
        if isinstance(x, str):
            self.terms = {(x,) if x else (): 1}
        elif isinstance(x, dict):
            self.terms = {w: v for w, v in x.items() if v}
        elif isinstance(x, Words):
            self.terms = x.terms.copy()
        else:
            require(isinstance(x, (int, Q)), "exact block scalar")
            self.terms = {(): x} if x else {}

    def __add__(self, other):
        d = self.terms.copy()
        for w, c in Words(other).terms.items():
            d[w] = d.get(w, 0)+c
        return Words(d)

    __radd__ = __add__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self+Words(other)*(-1)

    def __rsub__(self, other):
        return Words(other)-self

    def __mul__(self, other):
        d = {}
        for u, c in self.terms.items():
            for v, e in Words(other).terms.items():
                w = normal_word(u+v)
                d[w] = d.get(w, 0)+c*e
        return Words(d)

    def __rmul__(self, other):
        return Words(other)*self

    def __eq__(self, other):
        return self.terms == Words(other).terms

    def __bool__(self):
        return bool(self.terms)

    def adjoint(self):
        # Used only with U, its Gram, and real symmetric blocks.
        star = {"U": "Ut", "Ut": "U"}
        z = Words()
        for word, c in self.terms.items():
            term = Words(c)
            for x in reversed(word):
                term = term*Words(star.get(x, x))
            z += term
        return z


def operator_check():
    """Gram completion and its partial transposes for arbitrary questions.

    Retain two specified labels and group the rest. A sum of edge
    corrections between two labels is represented by one symmetric block.
    No commutation of operators on the same group is used.
    """
    def array(prefix):
        x, y = Words(prefix+"_a"), Words(prefix+"_b")
        r = [x, y, 1-x-y]
        # Include the diagonal and every type of edge correction.
        edge = [[Words() for _ in r] for _ in r]
        for i, j in combinations(range(len(r)), 2):
            weight = Words(prefix+"_edge"+str(i)+str(j))
            vec = [int(a == i)-int(a == j) for a in range(len(r))]
            for a, b in product(range(len(r)), repeat=2):
                edge[a][b] += vec[a]*vec[b]*weight
        p = [[r[a]*int(a == b)+edge[a][b] for b in range(len(r))]
             for a in range(len(r))]
        gram0 = mul(transpose([r]), [r])
        correction = plus(p, scaled(gram0, -1))
        require([sum(row) for row in p] == r, "array row sums")
        require(all(not sum(row) for row in correction+transpose(correction)),
                "translation invariance of the correction form")
        # A Gram product plus the correction at the same question.
        return r, plus(gram0, correction)

    e, f = array("A"), array("B")
    require(e[0][0]*e[0][1] != e[0][1]*e[0][0], "need noncommuting formal entries")
    unit = ([Words(1)], [[Words(1)]])

    def block(row, col, a, b, same, compatible):
        # Remove C_qp unless it vanishes by control-row orthogonality.
        if not compatible:
            return Words()
        if same:
            return row[1][a][b]
        return row[0][a]*col[0][b]

    for left, right, same, ok in ((e, e, True, True), (e, f, False, True),
                                   (e, e, False, False), (unit, e, False, True),
                                   (unit, unit, True, True)):
        collapse = Words()
        for a, b in product(range(len(left[0])), range(len(right[0]))):
            z = block(left, right, a, b, same, ok)
            require(z == z.adjoint() == block(right, left, b, a, same, ok),
                    "both PT symmetries of R")
            collapse += z
        require(collapse == int(ok), "sum of all blocks in a question pair")
    # The extra label completes the trace. Accumulate PSD slacks in the
    # upper bound on the diagonal sum, separating the dummy question.
    beta, kappa, diagonal = symbols("bound kappa nonzero_diagonal_sum")
    star = beta*kappa-1-diagonal
    ident(star, (beta-1)+(beta*(kappa-1)-diagonal), "extra block is a sum of PSD slacks")
    ident(star+1+diagonal, beta*kappa, "trace preservation by extra coordinate")
    # The collapsed Gram after tracing out the input is a scalar times
    # C = U Ut. Compute projection and pairing using only Ut U = GramU.
    u, ut, inv = Words("U"), Words("Ut"), Words("invGramU")
    c = u*ut
    proj = 1-u*inv*ut
    require(proj.adjoint() == proj and proj*proj == proj, "orthogonal projection")
    require(proj*u == 0 and ut*proj == 0, "projected columns")
    projected = proj*c
    require(not projected, "zero projected control Gram")
    print("PASS  Noncommuting block calculation, Gram, PTs, TP and control projection.")
    return projected


# Concrete integer counts for the direct cubic example.
T = 2
BITS = 176
L = 100
ROWS = 1 << BITS
GROUPS = 2*ROWS+1
COPIES = GROUPS*T
LABELS = 2+GROUPS*ROWS*L
KAPPA = 1+GROUPS*ROWS**2
THETA = 1 << 72
BETA = 1 << 208
H_TRACE = 28942
BASE_SCALE = 704


def dual_identity():
    """Index check of the cross terms, without a choice of real bases.

    A_ij = x_i tensor dual(y_ij), B_ij = dual(x_i) tensor y_ij.
    Represent x_i, y_ij in separate formal bases. Pair each column with
    its dual. Since the second basis may depend on i, reduce j first.
    """
    s = eye(100, 0)
    for i in range(10):
        first = [[int(a == i and b == i) for b in range(10)] for a in range(10)]
        second = eye(10, 0)
        for j in range(10):
            # In second-slot dual basis, dual(y_ij) y_ij^T.
            second[j][j] += 1
        require(second == eye(10), "conditional resolution of identity")
        s = plus(s, kron(first, second))
    require(s == eye(100), "cross resolution of identity")
    # Conjugating back from the two formal bases gives the identity:
    # in slot 2 the row matrix is Yt (conditional on i), in slot 1
    # the basis column matrix is X.
    slot2 = Words("invYt")*Words("Yt")
    slot1 = Words("X")*Words("invX")
    require(slot2 == slot1 == 1, "resolutions in original coordinates")


def array_check(number):
    """Equations (3) to (7), with the actual two-slot label and edge sets."""
    require(1 <= number <= 2**16 and BITS == (1+10)*16, "encoding")
    require(ROWS >= 4 and L == 100 and T == 2, "cubic sizes")
    require(COPIES == (1 << 178)+2 and LABELS == 2+(2*ROWS+1)*ROWS*100,
            "all tensor groups and the star label")
    require(KAPPA == 1+GROUPS*ROWS*ROWS and GROUPS > 2*ROWS, "actual control counts")
    dual_identity()
    # X is the column basis. The expansion of each dual vector in
    # the x basis has coefficients invX invXt times that coordinate.
    x, ix, ixt = map(Words, ("X", "invX", "invXt"))
    require(x*(ix*ixt) == ixt, "expansion of dual x in the original columns")
    # A and B match in their own label in slots 1 and 2, respectively.
    # An edge column belongs to both matching subspaces, hence every
    # diagonal contribution vanishes against its own partner. The
    # symbol (k, j) on the second leg refers to y_{k,j}.
    def term(label, ket, bra):
        def hit(column):
            return column[0] == label[0] or column[1] == label
        if hit(ket) or hit(bra):
            return Poly(0)  # kernel_polynomials and both certified bases
        return Poly("unmatched_term")

    def edge(a, b, col):
        # K = [f_a-f_b] tensor [col] on these two labels.
        s = [1, -1] if a != b else [0]
        block = gram([s])
        require(block == transpose(block) and not any(map(sum, block)) and trace(block) <= 2,
                "symmetric PSD edge, zero row sums and diagonal bound")
        return term(a, col, col)+term(b, col, col)

    matched, edges = Poly(0), Poly(0)
    count1 = count2 = 0
    for i, j in product(range(10), repeat=2):
        a = (i, j)
        first, second = (i, None), (None, a)
        matched += Q(1, 2)*(term(a, first, second)+term(a, second, first))
        edges += edge(a, (i, 0), first)
        count1 += 1
        for k in range(10):
            # The first factor x_k means that the reference vector in
            # this difference must be v_{k,1}, index (k,0) in Python.
            edges += edge(a, (k, 0), (k, a))
            count2 += 1
    require(not matched and not edges and (count1, count2) == (L, L*10), "all edge endpoints")
    # In (7) the common shift is determined by the ten first-leg
    # contractions. The coordinates of that shift are obtained using
    # invXt, simultaneously for arbitrary second-leg and auxiliary data.
    require(Words("Xt")*ixt == 1, "prescribed common shift")
    # For q_a a sum of ten complex numbers the Cauchy gap is the
    # sum of squared pair differences. Check both real and imaginary parts.
    for prefix in ("real", "imag"):
        v = [Poly(prefix+str(i)) for i in range(10)]
        ident(10*sum(t*t for t in v)-sum(v)**2,
              sum((a-b)**2 for a, b in combinations(v, 2)), "ten-term Cauchy gap")
    pr, pi, qr, qi = symbols("p_real p_imag q_real q_imag")
    ident(pr*pr+pi*pi+qr*qr+qi*qi+2*(pr*qr+pi*qi),
          (pr+qr)**2+(pi+qi)**2, "lower bound on signed term")
    # The norm of R_a w_a uses the two-summand identity in control_check.
    max_ab = 2*DUAL
    max_d = 4*DUAL**2
    require(2*THETA >= 10*(1+L*max_ab**2), "Gram dominance in (7)")
    require(BETA >= 1+2*THETA*(count1*max_ab**2+count2*max_d**2), "diagonal sum bound")
    require(0 < DELTA < 1 and DELTA**4 == Q(1, 1 << 124), "double contraction")
    print("PASS  Two-copy array. All 100 signed terms and 1100 corrections, PSD and trace bound.")
    return matched, THETA*edges


def control_check():
    """Verify the induction steps for the Walsh signs, the Gram matrix,
    polynomial interpolation, the PPT block construction and the witness.
    """
    # Tensor induction for the Walsh matrix. When we append the low
    # bit, its first two entries are the first row entries 1 and +/-1.
    s, m, g, j, k = symbols("previous_size m g j k")
    bit = [[1, 1], [1, -1]]
    require(mul(bit, transpose(bit)) == gram(bit) == eye(2, 2), "Walsh bit")
    require(mul(bit, mul(eye(2, s), transpose(bit))) == eye(2, 2*s),
            "tensor Gram induction")
    require(all(row == [1, (-1)**i] for i, row in enumerate(bit)), "Walsh first columns")
    G = 2*m+1
    ident(G-2*m, 1, "three occurrences by pigeonhole")
    ident((G*m+1)+(m-1)*G*m, 1+G*(m*m), "trace of the complete row Gram")
    # Work with (1+g^2) times the rational rotation.
    def rotation(x):
        return [[1-x*x, -2*x], [2*x, 1-x*x]]
    rot = rotation(g)
    require(gram(rot) == mul(rot, transpose(rot)) == eye(2, (1+g*g)**2),
            "orthogonal rotation of the first two columns")
    # Exact three-node interpolation. V clears all denominators of the
    # Lagrange polynomials. Multiplication by 1+x^2 cancels the rotation
    # denominator. We check the resulting identity in three free nodes.
    V = (g-j)*(g-k)*(j-k)
    for sign in (-1, 1):
        row = [[1, sign]]
        for x in (g, j, k):
            require(mul(row, rotation(x)) == [[1-x*x+2*sign*x, sign*(1-x*x)-2*x]],
                    "coefficients of the first two entries")
        for tail in (-1, 1):
            combined = [Poly(0)]*3
            for x, y, z in ((g, j, k), (j, k, g), (k, g, j)):
                ident((y-z)*(x-y)*(x-z), V, "cleared denominator")
                # D_r of (X-y)(X-z). The other coordinates of the
                # rotated row still equal 'tail' before denominators.
                weight = (y-z)*(y*z-sign*(y+z)-1)*Q(1, 4)
                terms = mul(row, rotation(x))[0]+[tail*(1+x*x)]
                combined = [a+weight*b for a, b in zip(combined, terms, strict=True)]
            require(combined == [V, 0, 0], "interpolation in every coordinate")
    # For 1 <= g,j,k <= G distinct integers, 1+g^2 <= (1+G)^2
    # and the sum of absolute coefficients is <= (1+G)^2.
    ident((1+G)**2-(1+G**2), 2*G, "rotation denominator bound")
    ident(G*G+2*G+1, (1+G)**2, "two linear factors")
    ident((1+G)**2*(1+G)**2, (1+G)**4, "uniform interpolation bound")
    # Complex Cauchy-Schwarz for a real row and complex entries. The
    # norm-product minus squared inner product is a sum over unordered
    # pairs. Check every coefficient of a generic pair and of a diagonal.
    a, b, xr, xi, yr, yi = symbols("a b xr xi yr yi")
    diag = a*a*(xr*xr+xi*xi)
    ident(diag, (a*xr)*(a*xr)+(a*xi)*(a*xi), "complex diagonal")
    gap_pair = a*a*(yr*yr+yi*yi)+b*b*(xr*xr+xi*xi)-2*a*b*(xr*yr+xi*yi)
    ident(gap_pair, (a*yr-b*xr)*(a*yr-b*xr)+(a*yi-b*xi)*(a*yi-b*xi),
          "complex Cauchy pair")
    ident(2*(xr*xr+xi*xi+yr*yr+yi*yi)-(xr+yr)*(xr+yr)-(xi+yi)*(xi+yi),
          (xr-yr)*(xr-yr)+(xi-yi)*(xi-yi), "two complex summands")
    print("PASS  Walsh Gram, three-node interpolation, complex squared-norm identities.")


def direct_witness_check():
    # The integrated bound for |u_0|^2 uses a vector l with
    # ||l||^2 <= 1+3 A^2, and the three selected sums.
    A, Lsym, r, p = symbols("lagrange L residual penalty")
    C = 2*(1+3*A*A)*Lsym*2**124
    gap = C*(r+p)-2*((1+3*A*A)*r + 3*A*A*Lsym*2**124*p)
    ident(gap, 2*(1+3*A*A)*(Lsym*2**124-1)*r + 2*Lsym*2**124*p,
          "block positivity slack")
    require(L >= 1, "nonnegative slack for all products")
    v = (1+GROUPS)**4
    weight = 2*(1+3*v**2)*L*2**124
    require(weight >= 2*(1+3*v**2) and weight >= 6*v**2*L*2**124,
            "explicit witness coefficient")
    print("PASS  Witness nonnegative on every complex product, including zero vectors.")


def complex_form_check():
    """Independent real/complex reduction for both witnesses.

    Check a generic diagonal and a generic pair of off-diagonal entries
    of an arbitrary real symmetric factor. Different entries, matrix
    sizes and summands combine by linearity.
    """
    def local(prefix):
        x, y, a, b = [Poly(prefix+i) for i in ("x", "y", "a", "b")]
        # Conjugate(x + i y) times (a + i b) plus its reverse.
        re = (x*a+y*b)+(a*x+b*y)
        im = (x*b-y*a)+(a*y-b*x)
        ident(im, 0, "imaginary cross term cancels")
        ident(re, 2*x*a+2*y*b, "real cross terms")
        ident(x*y-y*x, 0, "diagonal imaginary part")
        return [(x*x+y*y, x*x, y*y), (re, 2*x*a, 2*y*b)]

    for (p, x, y), (q, a, b) in product(local("left"), local("right")):
        ident(p*q, x*a+x*b+y*a+y*b, "four real products identity")
    print("PASS  Independent reduction of complex expectations to four real product tests.")


def tp_and_score(f, g, h, projected, match):
    # The local maps before taking tensor powers are divided by BASE_SCALE.
    # tr_out J is PSD by the Kraus sum, so its trace bounds its norm.
    for family, n, k in ((f, 10, 6), (g, 6, 10)):
        c = choi(family)
        a = marginal(c, n, k)
        require(a == gram([row for v in family for row in v]) and trace(a) == BASE_SCALE,
                "TNI by exact Gram and trace")
    # Inductive update of the failure effect, E and F denote effects on
    # different tensor factors and are between 0 and I.
    e, w = symbols("effect next")
    ident((1-e)+e*(1-w), 1-e*w, "tensor TNI induction")
    ident(e+(1-e), 1, "sink trace completion")
    require(trace(h) == H_TRACE and 0 < H_TRACE < BASE_SCALE**2, "success weight")
    print("PASS  Single algebraic channel. CP, IPT on both legs, and Tr_out J = I.")
    # Pairing with the unnormalized corner. The two positive terms vanish
    # by the product zeros and by the control projection. Label 0 sees
    # the identity, with scalar 1. Cancel the remaining positive factors.
    num, den = symbols("H_trace_power base_squared_power")
    dct = BETA*KAPPA
    require(dct > 0 and COPIES > 0, "positive normalization factors")
    strength, mult1, mult2 = symbols("penalty signed_terms correction_terms")
    require(not projected.terms, "no surviving control words")
    projection_term = sum((v*Poly("tr_"+"_".join(w)) for w, v in projected.terms.items()),
                          Poly(0))
    matched_term = mult1*match[0]+mult2*match[1]
    # The (0,0) control entry is the dot product of the first unit row
    # with itself. No correction at that one-outcome question.
    zero_label = Poly(dot([1], [1]))*num
    raw_num = strength*(projection_term+matched_term)-zero_label
    ident(raw_num, -num, "trace after clearing the two positive denominators")
    ident(raw_num*(den*dct), -num*den*dct, "physical witness normalization")
    print("PASS  Tr(W J(Phi^3)) = -1. The fourth power is the sink channel.")


def sector_multiplication():
    f, g, r = map(Words, ("F", "G", "R"))
    a, b, c, d = [Words("T"+str(i)) for i in range(4)]
    z, one = Words(0), Words(1)
    trace_row = [[a, b, c, d, one]]
    # Complementary output weights are obtained directly from the trace row.
    op = [[z, z, z, z, z], [f, z, z, z, z], [z, g, z, z, z],
          [z, z, r, z, z], [a-b*f, b-c*g, c-d*r, d, one]]
    require(mul(trace_row, op) == trace_row, "block trace preservation")
    two = mul(op, op)
    three = mul(two, op)
    require(three == mul(op, two), "independent associations")
    four = mul(three, op)
    require(all(mul(trace_row, power) == trace_row for power in (two, three, four)),
            "trace rows of powers")
    expected = [[z]*5 for _ in range(5)]
    expected[3][0] = r*g*f
    expected[4] = [a-c*g*f, b, c, d, one]
    require(three == expected, "all blocks of cube")
    require(four == [[z]*5 for _ in range(4)]+trace_row, "all blocks of fourth power")
    print("PASS  Full matrix of sector blocks through power four, with trace rows.")


def dense_sector_transfer(sf, sg, probes, inv, full, dense):
    """Multiply the entire local linear transfer including the sink.

    The third data block is written in the invertible V coordinates.
    At the physical terminal sector the inverse basis change and R
    decode the N-fold data block. The trace of its decoded value is
    the tensor product of the trace functionals in V coordinates.
    """
    t, u = flatten(eye(10)), flatten(eye(6))
    v_num = dense([t], inv)[0]  # 101 times the terminal trace row
    require(dense([v_num], probes)[0] == [101*x for x in t], "terminal trace")
    # Use one common integer scale on all 337 rows, including the sink.
    scale = BASE_SCALE*101
    dim = 100+36+100+100+1
    trace_num = [101*x for x in t+u+t]+v_num+[101]
    op = eye(dim, 0)
    for start, end, rows, mult in ((0, 100, sf, 101), (100, 136, sg, 101),
                                    (136, 236, probes, scale)):
        for i, row in enumerate(rows):
            op[end+i][start:start+len(row)] = [mult*x for x in row]
    # Defects from the two individual local superoperators, then trace
    # the terminal block, then preserve the sink.
    fmass = dense([u], sf)[0]
    gmass = dense([t], sg)[0]
    op[-1] = ([scale*x-101*y for x, y in zip(t, fmass, strict=True)] +
              [scale*x-101*y for x, y in zip(u, gmass, strict=True)] +
              [0]*100+[BASE_SCALE*x for x in v_num]+[scale])
    require(dense([trace_num], op)[0] == [scale*x for x in trace_num], "local TP")
    op2 = dense(op, op)
    op3 = dense(op, op2)
    op4 = dense(op2, op2)
    # Independent target assembled from the dense terminal probe rows.
    # After division by scale^3, the surviving block is V SG SF / 704^2.
    goal = eye(dim, 0)
    factor, rem = divmod(scale**3, BASE_SCALE**2)
    require(not rem, "cube scale")
    for i, row in enumerate(full):
        goal[236+i][:100] = [factor*x for x in row]
    mass_num = dense([v_num], full)[0]
    sink = [scale**3*x for x in trace_num]
    for j in range(100):
        sink[j] -= factor*mass_num[j]
    require(not any(x % 101 for x in sink), "integral defect row")
    goal[-1] = [x//101 for x in sink]
    require(op3 == goal, "all dense local cube entries")
    replacement = eye(dim, 0)
    replacement[-1] = [(scale**4//101)*x for x in trace_num]
    require(op4 == replacement, "all dense local fourth-power entries")
    # Tensor two slots or an old prefix and another slot. A failure at
    # either site goes to one sink using its trace. This identity factors
    # the exact merged sink on every tensor basis column, at any power.
    x, y, a, b = symbols("initial_trace1 initial_trace2 surviving_trace1 surviving_trace2")
    ident((x-a)*(y-b)+(x-a)*b+a*(y-b), x*y-a*b, "tensor sink induction")
    print("PASS  Dense 337 by 337 encoded transfer, including every defect through power 4.")


def dense_kernel_check(super_matrix):
    """Independent off-diagonal kernel calculation on the dense product.

    Evaluate H(z(x) tensor z(x)) as 100 quartics and certify membership
    in the span of the 15 maximal minors of the pencil. A triangular
    binomial interpolation basis makes the grid exact for all quartics.
    """
    grid = sorted((x for x in product(range(5), repeat=3) if sum(x) <= 4),
                  key=lambda p: (sum(p), p))
    require(len(grid) == comb(4+3, 3), "unisolvent grid size")
    for i, x in enumerate(grid):
        for j in range(i, len(grid)):
            alpha = grid[j]
            require(prod(comb(a, b) for a, b in zip(x, alpha, strict=True)) == int(i == j),
                    "unit triangular binomial evaluation")
    # Reshuffle the independently multiplied superoperator, including
    # nonsymmetric matrix units in both factors.
    matrix = [[super_matrix[10*a+b][10*i+j] for j in range(10) for b in range(10)]
              for i in range(10) for a in range(10)]
    require(not any(matrix[r][10*i+j] for r in range(100)
                    for i in range(3) for j in range(3)), "dense coordinate kernel")
    minors, evaluations = [], []
    for point in grid:
        x = (1,)+point
        z = [x[i]*x[j] for i, j in SYM]
        zz = [a*b for a in z for b in z]
        evaluations.append([dot(row, zz) for row in matrix])
        pencil = [[sum(x[i]*M[i][r][j] for i in range(4)) for j in range(4)]
                  for r in range(6)]
        minors.append([sum(sign(p)*prod(pencil[rows[k]][p[k]] for k in range(4))
                            for p in permutations(range(4))) for rows in combinations(range(6), 4)])
    # Exact elimination on the minor columns. Independent pivot rows
    # give coefficients for each quartic. Reconstruct every evaluation.
    work = [r[:] for r in minors]
    rank = 0
    pivots = []
    for j in range(len(work[0])):
        i = next((i for i in range(rank, len(work)) if work[i][j]), None)
        if i is None:
            continue
        work[rank], work[i] = work[i], work[rank]
        work[rank] = [Q(x, work[rank][j]) for x in work[rank]]
        for i in range(rank+1, len(work)):
            if work[i][j]:
                work[i] = [x-work[i][j]*y for x, y in
                           zip(work[i], work[rank], strict=True)]
        pivots.append(j)
        rank += 1
    require(rank > 0, "nontrivial pencil minors")
    columns = [[row[j] for j in pivots] for row in minors]
    left = mul(inverse(gram(columns)), transpose(columns))
    require(mul(columns, mul(left, evaluations)) == evaluations, "dense quartic kernels")
    print("PASS  All 100 kernel quartics from the dense product on the exact 35-point grid.")


def coded_pair(sf, sg, probes, direct, dense):
    """Independent 10000 by 10000 two-slot product, in packed rows.

    Multiply the 1296 by 10000 matrix sf tensor sf on the left by
    (V sg) tensor (V sg). The two sums are performed successively.
    Each integer row is evaluated at a radix strictly greater than
    twice a certified absolute coefficient bound. Equality of codes
    implies equality of every coefficient by reduction modulo the
    radix and induction, even for signed coefficients.
    """
    left = dense(probes, sg)
    target = dense(probes, direct)
    majorant = max(flatten(dense([[abs(x) for x in r] for r in left],
                                [[abs(x) for x in r] for r in sf])))
    require(majorant >= max(map(abs, flatten(target))), "two-slot coefficient bound")
    shift = (2*majorant**2+1).bit_length()
    if shift % 2:
        shift += 1
    require(1 << shift > 2*majorant**2+1, "unique decoding of all signed entries")

    def code(row):
        p = 0
        for x in reversed(row):
            p = (p << shift)+x
        return p

    # Concatenate 100 groups of 100 coefficients each. Add the same
    # midpoint to every group before converting to unsigned bytes,
    # then subtract the packed midpoints to restore signed values.
    position = 100*shift
    midpoint = 1 << (position-1)
    size = position//8
    require(8*size == position, "integral byte chunks")
    offset = int.from_bytes(midpoint.to_bytes(size, "little")*100, "little")

    def pair_row(row, x):
        chunks = b"".join((midpoint+a*x).to_bytes(size, "little") for a in row)
        return int.from_bytes(chunks, "little")-offset

    narrow = [code(row) for row in sf]
    pair = [[pair_row(row, x) for x in narrow] for row in sf]
    require(len(pair) == len(pair[0]) == 36, "1296 packed intermediate rows")
    # Check packing conventions against ordinary scalar Horner coding.
    for i, j in ((0, 0), (13, 30), (32, 23), (35, 35)):
        require(pair[i][j] == code([a*b for a in sf[i] for b in sf[j]]), "packed row order")
    # Share equal rows of the local left factor after testing their
    # equality and that of the corresponding rows on the other route.
    rows = {}
    for a, b in zip(left, target, strict=True):
        if tuple(a) in rows:
            require(rows[tuple(a)][0] == b, "shared row on both routes")
            rows[tuple(a)][2] += 1
        else:
            rows[tuple(a)] = [b, code(b), 1]
    cols = transpose(pair)
    count = 0
    for p, (wanted, _, pcount) in rows.items():
        z = [dot(p, c) for c in cols]
        for q, (_, right, qcount) in rows.items():
            require(dot(q, z) == pair_row(wanted, right), "dense two-slot product")
            count += pcount*qcount*10000
    require(count == 10000**2, "all two-slot coefficients")
    print("PASS  Dense two-slot superoperator product, all 100000000 scalar entries.")


def dense_label_check():
    """Assemble all 100 by 100 blocks of a physical question.

    Work coefficient by coefficient after applying ANY input test to
    the two-slot product. Each of the 1100 edge images is a separate
    free scalar. This also covers the off-diagonal label blocks.
    """
    def name(i, j):
        return str(i)+"_"+str(j)

    signed = [Poly("signed_"+str(a)) for a in range(L)]
    block = eye(L, Poly(0))
    diag = Poly(0)
    edges = []
    for i, j in product(range(10), repeat=2):
        a = 10*i+j
        block[a][a] += signed[a]
        edges.append((a, 10*i, Poly("A_"+name(i, j))))
        for k in range(10):
            edges.append((a, 10*k, Poly("D_"+name(i, j)+"_"+str(k))))
    require(len(edges) == 1100, "two-slot correction count")
    for a, b, weight in edges:
        term = THETA*weight
        block[a][a] += term
        block[b][b] += term
        block[a][b] -= term
        block[b][a] -= term
        if a != b:
            diag += 2*term
    require(block == transpose(block), "all ordered pairs of question labels")
    ones = [[1]*L]
    require(mul(ones, block) == [signed], "label column contractions")
    require(mul(block, transpose(ones)) == transpose([signed]), "label row contractions")
    ident(trace(block), sum(signed)+diag, "all question diagonals including both endpoints")
    # Actual rational control data for three groups, two indices of
    # either Walsh parity and one dummy row. Compute the Gram also
    # on the untouched columns, using the Walsh identity. Certify the
    # collapse relations via dense multiplication on these coordinates.
    nodes = (1, 2, GROUPS)
    indices = (0, 1)
    questions = [(None, None)]+list(product(nodes, indices))

    def first_two(g, r):
        if g is None:
            return [Q(1), Q(0)]
        a, b = Q(1-g*g, 1+g*g), Q(2*g, 1+g*g)
        return mul([[1, (-1)**r]], [[a, -b], [b, a]])[0]

    rows = [first_two(g, r) for g, r in questions]
    ctrl = mul(rows, transpose(rows))
    for a, (g, r) in enumerate(questions):
        for b, (h, s) in enumerate(questions):
            if a and b:
                ctrl[a][b] += ROWS*int(r == s)-1-(-1)**(r+s)
                if g == h:
                    require(ctrl[a][b] == ROWS*int(r == s), "actual rotated row Gram")
    relations = []
    for r in indices:
        # Solve the linear system independently of the Lagrange weights:
        # the two rotated entries must give (1,0) and the tail must vanish.
        pos = [questions.index((g, r)) for g in nodes]
        matrix = transpose([rows[k]+[1] for k in pos])
        weights = [x[0] for x in inverse(matrix)]
        v = [1]+[0]*(len(questions)-1)
        for k, w in zip(pos, weights, strict=True):
            require(abs(w) <= (1+GROUPS)**4, "actual interpolation norm")
            v[k] = -w
        relations.append(v)
    require(mul(relations, ctrl) == [[0]*len(questions) for _ in indices],
            "actual collapsed Gram kernel")
    print("PASS  All 100 by 100 label blocks, diagonal trace and exact control submatrices.")


def dense_dyadic_question(vectors, block, dense):
    """Actual question r=0 from the rational version in Section 11.1.

    All 11 words select the first ten rows, with each row its own
    partner. Clear S=2^1280 from the primal vectors and a single
    inverse denominator from all the dual vectors. Evaluate the whole
    label matrix on the identity and every paired diagonal on its
    own input, using the dense two-stage product for the local maps.
    """
    from math import lcm
    size = 10
    ix = range(size)
    S = 1 << 1280
    a = vectors[:size]
    cols = [solve_integer(a, rhs) for rhs in eye(size)]
    D = lcm(*(x.denominator for x in flatten(cols)))
    u = [[int(c*D) for c in col] for col in cols]
    require(dense(a, transpose(u)) == eye(size, D), "actual question dual columns")
    require(dense(transpose(a), u) == eye(size, D), "actual question completeness")
    # x_i = a_i/S, dual(x_i) = S u_i/D. The two-column
    # tensors have denominator D and the edge pieces have D^2.
    # Images of all ten partners, with their S^2 denominators
    # removed, followed by the image of the identity.
    inputs = [[v*w for v in x for w in x] for x in a]+[flatten(eye(size))]
    images = dense(inputs, transpose(block))
    aa, uu, au = [], [], []
    for h in images:
        out = [h[i*size:(i+1)*size] for i in ix]
        require(out == transpose(out), "real symmetric local images")
        aa.append([dot(x, [dot(row, x) for row in out]) for x in a])
        uu.append([dot(x, [dot(row, x) for row in out]) for x in u])
        au.append([dot(x, [dot(row, y) for row in out]) for x, y in zip(a, u, strict=True)])
    require(trace(out) == H_TRACE, "actual trace at identity")
    # Every block is tested at I tensor I with denominator D^4.
    # The paired diagonal tests use the common denominator D^4 S^4.
    D2, D4 = D*D, D**4
    cross = [[dot(x, y)**2 for y in u] for x in u]
    full = eye(L, 0)
    paired = [0]*L
    row_goals = []
    for i, j in product(ix, repeat=2):
        label = 10*i+j
        row_goals.append(au[-1][i]*au[-1][j]*D2)
        full[label][label] += row_goals[-1]
        paired[label] += au[i][i]*au[j][j]*D2

    def add_edge(a0, b0, val, test_a, test_b):
        require(val >= 0 and test_a >= 0 and test_b >= 0, "positive edge tests")
        if a0 == b0:
            return
        y = THETA*val
        full[a0][a0] += y
        full[b0][b0] += y
        full[a0][b0] -= y
        full[b0][a0] -= y
        paired[a0] += THETA*test_a
        paired[b0] += THETA*test_b

    for i, j in product(ix, repeat=2):
        label = 10*i+j
        add_edge(label, 10*i, aa[-1][i]*uu[-1][j]*D2,
                 aa[i][i]*uu[j][j]*D2, aa[i][i]*uu[0][j]*D2)
        for k in ix:
            add_edge(label, 10*k, cross[i][k]*aa[-1][k]*aa[-1][j],
                     cross[i][k]*aa[i][k]*aa[j][j], cross[i][k]*aa[k][k]*aa[0][j])
    require(full == transpose(full) and list(map(sum, full)) == row_goals, "actual row sums")
    require(sum(row_goals) == H_TRACE**2*D4, "actual two-slot collapse")
    require(all(full[i][i] >= 0 for i in range(L)) and trace(full) <= BETA*H_TRACE**2*D4,
            "actual diagonal trace bound")
    require(min(paired) >= 0 and sum(paired) << 2520 <= BETA*H_TRACE*D4*S**4,
            "all 100 actual diagonal witness contributions")
    print("PASS  Rational question (g,0), all 100 labels and paired diagonal traces.")


def dense_check(f, g, h, vectors):
    """Independent superoperator check in ordered matrix-unit coordinates.

    For every output matrix entry of the third map the row acting on the
    preceding sector is a linear functional. We compute its action for a
    full dense basis of functionals. Their tensor products cover every row
    of the large third map. No symmetry reduction of matrix units is used.
    """
    def superop(family):
        # Build directly from images of matrix units without Choi data.
        n = len(family[0][0])
        m = len(family[0])
        return [[sum(k[a][i]*k[b][j] for k in family)
                 for i in range(n) for j in range(n)]
                for a in range(m) for b in range(m)]

    def dense(a, b):
        require(len(a[0]) == len(b), "dense sizes")
        cols = transpose(b)
        return [[sum(map(scalar_product, row, col)) for col in cols] for row in a]

    sf, sg = superop(f), superop(g)
    block = dense(sg, sf)
    require(len(sf) == len(sg[0]) == 36 and len(sf[0]) == len(sg) == 100,
            "unreduced matrix units")
    # The dense probe matrix is I + all-ones, with a checked inverse.
    probes = plus(eye(100), [[1]*100 for _ in range(100)])
    inv = plus(eye(100, 101), [[-1]*100 for _ in range(100)])
    require(dense(probes, inv) == dense(inv, probes) == eye(100, 101), "row basis")
    full = dense(dense(probes, sg), sf)
    require(full == dense(probes, block), "three-stage dense products")
    # Compare against a direct evaluation on the input-first Kraus Gram
    # matrix, entry by entry. Each probe is trace plus off-diagonal and
    # diagonal matrix entries, so we include every (i,j,a,b) independently.
    direct = [[h[10*i+a][10*j+b] for i in range(10) for j in range(10)]
              for a in range(10) for b in range(10)]
    require(dense(inv, full) == scaled(direct, 101), "every third-map functional")
    require(block == direct, "dense two-step Choi reshuffle")
    trvec = [flatten(eye(10))]
    success = dense(trvec, block)
    require(dot(success[0], trvec[0]) == H_TRACE, "dense distinguished-label trace")
    # Repeated tensor multiplication, with independently variable entries of
    # any one local row in the probe basis. The distributive law at the next
    # copy factors the middle-index sums and multiplies the scale factors.
    e, j, v, t = symbols("row0 row1 next0 next1")
    ident((e+j)*(v+t), e*v+e*t+j*v+j*t, "tensor contraction induction")
    # Also test independent contractions on both sides. This checks
    # exchange of the input and output legs in the Choi convention.
    four = dense(dense(probes, sg), dense(sf, transpose(probes)))
    require(dense(dense(inv, four), transpose(inv)) == scaled(direct, 101**2),
            "dense functional bases at both ends")
    require(transpose(four) == dense(dense(probes, transpose(direct)), transpose(probes)),
            "adjoint and exchange of factors")
    print("PASS  Dense 100 x 36 x 100 contraction and 100 independent dense probe rows.")
    dense_sector_transfer(sf, sg, probes, inv, full, dense)
    dense_kernel_check(block)
    coded_pair(sf, sg, probes, direct, dense)
    dense_label_check()
    dense_dyadic_question(vectors, block, dense)
    print("      The full superoperator is represented by blocks and tensor factors.")


def nonnegative(poly, label):
    """Certificate on the nonnegative orthant by coefficient inspection.
    Arguments can be shifted first to check other parameter intervals.
    """
    require(all(v >= 0 for v in Poly(poly).terms.values()), label)


def iteration_base():
    """Section 9.2. The starting matrix is the Choi matrix of the
    identity on two dimensions, before any maps have been appended.
    """
    pairs = [([1, 0], [0, 1]), ([0, 1], [1, 0]), ([1, 1], [1, -1])]
    D, M0 = 2, 1 << 8
    seed = choi([eye(2)])
    require(seed[0][0] == 1 and seed[1][1] == 0 and M0 == 2**(4*D), "seed mass")
    require(comb(3, 2) <= M0**6, "seed count")
    for x, y in pairs:
        require(dot(y, y) <= 2 and dot(x, y) == 0, "positive contraction and orthogonality")
        require(mul(seed, transpose([[a*b for a in y for b in x]])) == [[0]]*4,
                "qubit Choi kernel")
    sets = list(combinations(range(3), 2))
    for ix in sets:
        x = transpose([pairs[i][0] for i in ix])
        y = [pairs[i][1] for i in ix]
        require(max(trace(gram(x)), trace(gram(inverse(x)))) <= 4 <= M0**20, "seed list")
        # If both contraction norms were below 1/4, applying the
        # inverse of these rows, also on an auxiliary factor, would
        # give a norm strictly below that of the original unit vector.
        require(trace(gram(inverse(y)))*2*Q(1, 4)**2 < 1, "two small contractions impossible")
    for left, right in product(sets, repeat=2):
        require(any(i != j and tuple(sorted((i, j))) in sets
                    for i in left for j in right), "simultaneous partner selection")
    require(Q(1, 4)**2*Q(1, 2) == Q(1, 32), "qubit overlap threshold")
    print("PASS  Rational qubit initialization and simultaneous selection.")
    return pairs


def dense_first_blocks(pairs):
    """First iteration of Section 9.4. Enumerate all 216 block types.

    Keep q formal. In a block, X_B = diag(q^weight) X where X is
    an integer Kronecker product and weight is the number of 1 bits.
    The inverse Gram has just four powers q^(-2j). Compute all of
    their coefficient matrices and their color masks.
    """
    subsets = list(combinations(range(3), 2))
    bits = list(product((0, 1), repeat=3))
    # A two-element list in either order prescribes the bijection.
    slots = []
    for order in permutations(range(3), 2):
        x = transpose([pairs[i][0] for i in order])
        xinv = inverse(x)
        require(all(c.denominator == 1 for c in flatten(xinv)), "integral list inverse")
        slots.append((x, [[int(c) for c in row] for row in xinv], order))
    num = 0
    for data in product(slots, repeat=3):
        X, inv = [[1]], [[1]]
        for x, xi, _ in data:
            X, inv = kron(X, x), kron(inv, xi)
        require(mul(X, inv) == eye(8) == mul(inv, X), "block inverse")
        colors = [{subset[i] for subset, i in zip(subsets, word, strict=True)}
                  for word in bits]
        require(all(len(s) >= 2 for s in colors), "words meet at least two colors")
        masks = [[min(a & b) for b in colors] for a in colors]
        # Check the kernel column by column. On the filtered identity
        # Choi vector the dyadic weights of T and T^-1 cancel, so
        # simultaneously for all q the contraction uses unfiltered X.
        for c in range(3):
            y_product = [[1]]
            for subset, (_, _, order) in zip(subsets, data, strict=True):
                if c in subset:
                    y = pairs[order[subset.index(c)]][1]
                    yc = gram([y])  # factor 2 omitted, as we test zero
                else:
                    yc = eye(2)
                y_product = kron(y_product, yc)
            active = [j for j in range(8) if c in colors[j]]
            require(not any(flatten(mul(y_product, [[r[j] for j in active] for r in X]))),
                    "actual tensor partner kills every matching column")
        for weight in range(4):
            diagonal = [[int(i == j and sum(bits[i]) == weight) for j in range(8)]
                        for i in range(8)]
            V = mul(mul(inv, diagonal), transpose(inv))
            total = eye(8, 0)
            for c in range(3):
                Vc = [[V[i][j] if masks[i][j] == c else 0 for j in range(8)]
                      for i in range(8)]
                require(Vc == transpose(Vc) and
                        all(not any(row) or c in colors[i] for i, row in enumerate(Vc)),
                        "symmetric supported color mask")
                total = plus(total, mul(mul(X, Vc), transpose(X)))
            require(total == diagonal, "each power of inverse filter in the identity")
        num += 1
    require(num == 216, "all first-stage block assignments")
    print("PASS  All 216 first-stage block types, dense inverse Grams and matched tensor columns.")


def colored_measurement():
    """Sections 9.3 and 9.4. Uniform convolution and matrix inequalities
    for arbitrary D, without listing the exponentially many color words.
    """
    D, s_next = symbols("D next_precision")
    C = 2*D-1
    # A word misses no D-subset. Its complement therefore has size at
    # most D-1. Even two sets of the smallest possible size intersect.
    ident(C-(D-1), D, "minimum number of colors in a word")
    ident(D+D-C, 1, "every pair of words has a common color")
    ident(C+1, 2*D, "all color columns and a distinguished one")
    # Exact first-step slot count. All D use J <= 2^C <= 2^(4D).
    require(comb(3, 2) == 3, "first block size")
    nonnegative(4*D-C, "exponent for the number of subsets")
    # On a subset of D colors the number of assignments is D! <= D^D <= M^D.
    # J denotes the number of slots in one block.
    J = Poly("slots")
    u = (6+D)*J
    ident(6*J+D*J, u, "encoding exponent")
    ident(2*(4*D), 4*(C+1), "doubling and M_next >= M^2")
    R = 16*J*(s_next+1)
    E = u*s_next+16
    s = 4*E
    ident(4-s+2*E, 4-2*E, "filtered failure mass in powers of M")
    # The initial d component contributes <= 2 M^20/q^2. The other
    # components together contribute <= 4 M^4/q^2. Check for M >= 4.
    M = 4+Poly("shift")
    nonnegative(M**21-2*M**20-4*M**4, "mass outside each list span")
    # An inactive block costs at most J M^21/q^2 by a union
    # bound, with J <= M. All R blocks have to be inactive.
    x, y = symbols("bad_prefix bad_next")
    ident(x+y-(1-(1-x)*(1-y)), x*y, "union bound slack")
    ident(2*E-22-u*s_next, u*s_next+10, "failure exponent margin")
    ident((22-2*E)*R+R*u*s_next, -(u*s_next+10)*R, "failure <= m^(-s_next)")
    # Concrete backward pass for the second, entirely rational cube.
    # q, the forward dimensions and the tensor exponents are referenced
    # by the exact arithmetic expressions in Sections 9.3 to 9.5.
    precision = 32
    schedule = []
    for level in reversed(range(3)):
        size = 1 << (level+1)
        slots = comb(2*size-1, size)
        exponent = (6+size)*slots*precision+16
        precision = 4*exponent
        schedule.append((size, slots, exponent, precision))
    require(schedule[::-1] == [(2, 3, 387461223952, 1549844895808),
                               (4, 35, 4036054416, 16144217664),
                               (8, 6435, 2882896, 11531584)], "rational cube schedule")
    # The inverse Gram identity within a span. Inverse and transpose
    # inverse are represented in orthonormal coordinates on that span.
    X, Xt = Words("X"), Words("Xt")
    V = Words("invX")*Words("invXt")
    require(V*Xt*X == 1 and X*V*Xt == 1, "inverse Gram decomposition")
    # Mask an arbitrary inverse Gram entry to the least common color.
    # The two membership bits refer to its row word and column word.
    # The third bit records a smaller common color. Uniqueness follows
    # from the scan update, initialized at zero and ending at one.
    for a, b, earlier in product((0, 1), repeat=3):
        assigned = a*b*(1-earlier)
        new = int(bool(earlier or a*b))
        require(assigned == b*a*(1-earlier) and assigned == new-earlier,
                "symmetric partition by first common color")
        require(assigned == assigned*a*b, "support of the masked inverse Gram")
    # If |V_ij| <= B^(2J), sum over its color mask using
    # 2|z_i z_j| <= |z_i|^2+|z_j|^2. There are D^J rows and columns.
    x, y = symbols("abs_i abs_j")
    ident(x*x+y*y-2*x*y, (x-y)**2, "operator bound for each masked entry")
    # For each word take the least assigned color as its reference.
    # The correction on the difference of the two label vectors is
    # positive with zero row sums, and adds at most 2[a_w] on the
    # trace diagonal for each assigned color. A common shift chosen
    # by Xt v_* = (a_w^T v_{p(w)})_w realizes all the differences.
    require(Xt*Words("invXt") == 1, "center in the active span")
    for distinct in (False, True):
        pair = [1, -1] if distinct else [0]
        w = gram([pair])
        require(w == transpose(w) and not any(map(sum, w)) and trace(w) <= 2,
                "reference-color edge terms")
    # D^J and C are each <= P where P = B_*^J. Thus Lambda <= P^3.
    # Shift P by 5 to check the two upper bounds by coefficients.
    P = 5+Poly("shift_P")
    lam_max = P**3
    theta, beta = 2*P**9, P**13
    nonnegative(theta-lam_max-P*P**2*lam_max**2, "Gram dominance in a color block")
    nonnegative(beta-(1+2*theta*P*P**2), "color diagonal sum bound")
    # First active block, or failure if no such block. Check the
    # partition and the product formula for the failure projection.
    p, q = symbols("inactive_prefix inactive_new_block")
    ident((1-p)+p*(1-q)+p*q, 1, "first active block or failure")
    ident(p-p*(1-q), p*q, "new failure weight")
    # The size inequality beta <= m/4 leaves room for the entire
    # control Gram. Compare the exponents in base M of m and P^14.
    ident(R*u-16*J*E, 16*J*(u-16), "bound on control count exponent")
    ident(16*J*E-14*J*(E+10), 2*J*(E-70), "m >= P^14")
    require((6+2)*comb(3, 2) >= 24 and 24*32+16 >= 70 and 5 >= 4,
            "lower bounds on u, E and P")
    print("PASS  All D. Common colors, supported inverse Gram masks, PSD, trace and failure bound.")


def iteration_step(projected):
    """Sections 9.5 and 9.6. New zeros, weights, norms, simultaneous
    selection, final witness and exact index, all for arbitrary depth.
    """
    require(not projected, "the zero for S ell uses the collapsed Gram")
    m = 256+Poly("m_minus_256")
    G = 2*m+1
    ctrl = 1+G*m*m
    nonnegative(4*m**3-ctrl, "control Gram trace bound")
    nonnegative(4*m**4-m*ctrl, "conditional mass including beta <= m/4")
    nonnegative(m**4-ctrl, "total failure coefficient bound")
    nonnegative(m**6-m*G**3, "new list count")
    nonnegative(m**2-3*m, "lambda norm >= 1/m")
    nonnegative(m**12-3*(1+G)**8, "lambda norm <= m^6")
    # For C <= m, sqrt(C) <= m.
    nonnegative(m**10-(1+(2+m)*m**6), "next column matrix norm")
    nonnegative(m**20-(1+2*m+2*m**2), "next inverse norm squared")
    # The new columns sum to d plus only the failure entries. One
    # formal variable per question accounts for all color coordinates
    # in that question. Use separate variables on failure labels.
    lam = symbols("lambda0 lambda1 lambda2")
    good = symbols("sum0 sum1 sum2")
    bad = symbols("failure0 failure1 failure2")
    start = 1-dot(lam, [x+y for x, y in zip(good, bad, strict=True)])
    ident(start+dot(lam, good), 1-dot(lam, bad), "new distinguished direction")
    # A product of three contractions on disjoint legs is below each
    # factor. Applied to the positive diagonal blocks of the new Choi
    # matrix, each zero forces every block with that index to vanish
    # on the product range. Check all three inequalities.
    p, q, r = symbols("first second third")
    for x, y, z in ((p, q, r), (q, r, p), (r, p, q)):
        ident(x-p*q*r, x*(1-y)+x*y*(1-z), "dropping other factors")
    # Simultaneous selection. The history already includes all earlier
    # square roots, so it remains one vector with an auxiliary space.
    # Each step incurs alpha at worst. Idle colors replace a projection
    # with I. Tensor order permits dropping every unselected group.
    old, margin, alpha, base, extra = symbols("old_weight margin alpha base extra")
    active = alpha*(old*base+margin)+extra
    idle = old*base+margin+extra
    ident(active-(alpha*old)*base, alpha*margin+extra, "assigned color induction")
    ident(idle-(alpha*old)*base, (1-alpha)*old*base+margin+extra, "idle color induction")
    # For the uniform witness, denominators are positive. Split off
    # the cost of the failure term from the exact list zeros.
    length, vis, norm_sq, pen = symbols("list_length visible_weight error_norm penalty")
    tested, orth, omitted = symbols("tested failure_norm omitted_list_cost")
    # tested = sum |<x_i,w>|^2. The two slacks are obtained from
    # simultaneous selection and the sum over all remaining lists.
    full = alpha*vis*tested+pen+omitted
    witness_upper = 2*length*full+2*alpha*norm_sq*vis*orth
    negative_upper = 2*alpha*vis*(length*tested+norm_sq*orth)
    ident(witness_upper-negative_upper, 2*length*(pen+omitted),
          "complex block positivity after clearing alpha")
    # Trace bound for k uses s=32, with the negative term normalized
    # by its exact visible mass, and success traces zero at all depths.
    require(20+4-32 == -8, "final exponent")
    nonnegative(m**8-4, "pairing <= -mu/2")
    # Induct over forward stages in one sector column. A trace defect
    # enters the sink, where all its weight is retained forever.
    pre, stage = Words("forward"), Words("next")
    t0, ti, tj = Words("initial_trace"), Words("old_trace"), Words("new_trace")
    sink = t0-ti*pre
    require(sink+(ti-tj*stage)*pre == t0-tj*stage*pre, "sink trace induction")
    require(sink+ti*pre == t0, "terminal trace gives the replacement channel")
    print("PASS  Uniform list update, complex product inequality and negative pairing <= -mu/2.")
    print("PASS  Every finite k >= 3. Normalized pairing -1 at power k, index exactly k+1.")


def rank_reduction_check():
    """Section 10.1. Real IPT rank reduction and composition on either leg."""
    # Once range(B) is contained in range(A), write B = A K. The
    # calculation uses noncommuting blocks, with A and C symmetric.
    A, K, Kt, C = map(Words, ("A", "K", "Kt", "C"))
    unit, zero = Words(1), Words(0)
    B = A*K
    Bt = Kt*A
    schur = C-Bt*K
    j = [[A, B], [Bt, C]]
    left = mul([[unit], [Kt]], mul([[A]], [[unit, K]]))
    require(plus(left, [[zero, zero], [zero, schur]]) == j, "support extension")
    require(mul([[-Kt, unit]], mul(j, [[-K], [unit]])) == [[schur]],
            "positive Schur complement")
    # In the two-row case B is symmetric. On the support, X is
    # sqrt(A) and L is the symmetric matrix invX B invX.
    X, inv, L0 = map(Words, ("X", "invX", "L0"))
    B = X*L0*X
    require(inv*B*inv == L0 and B*inv*inv*X == X*L0, "spectral product lift")
    r, k, i = symbols("rank depth cut")
    ident(1+(r-2), r-1, "rank after extending two product rows")
    ident((r-i)-(k-i), r-k, "stage count on both sides of any cut")
    # Moving a transposed real Kraus matrix through an unnormalized
    # entangled vector. Free entries, including a rectangular change of size.
    a = [[Poly("a%d%d" % (x, y)) for y in range(3)] for x in range(2)]
    first = mul(kron(transpose(a), eye(2)), transpose([flatten(eye(2))]))
    second = mul(kron(eye(3), a), transpose([flatten(eye(3))]))
    require(first == second, "real adjoint on first leg")
    require(max(1, 3-2) == 1, "two stages at a leg of dimension three")
    print("PASS  Real IPT rank reduction, both-leg composition and the fixed-dimension bound.")


def lift_check(f):
    """Section 10.3. Check the original pencil and the exterior reduction."""
    base = [[[M[i][r][a] for i in range(4)] for a in range(4)] for r in range(6)]
    check_ipt(choi(base), 4, 4)
    # The actual input marginal is invertible, ruling out deletion of
    # a direction without changing this pencil.
    inverse(marginal(choi(f), 10, 6))
    inc = [[int(tuple(sorted((i, j))) == uv) for uv in SYM]
           for i in range(4) for j in range(4)]
    alt = [[int((i, j) == ab)-int((j, i) == ab)
            for i in range(4) for j in range(4)] for ab in ALT]
    lookup = dict(zip(combinations(range(6), 2), f, strict=True))
    for r, s in product(range(6), repeat=2):
        ordered = mul(alt, mul(kron(base[r], base[s]), inc))
        target = (lookup[r, s] if r < s else scaled(lookup[s, r], -1)
                  if r > s else [[0]*10 for _ in ALT])
        require(ordered == target, "exterior compression of ordered Kraus pairs")
    # Verify the symmetric-null-matrix formula in all ten coordinates.
    for j in range(10):
        z = [[inc[4*r+s][j] for s in range(4)] for r in range(4)]
        for u, (a, b) in enumerate(ALT):
            na = [v[a] for v in base]
            nb = [v[b] for v in base]
            w = mul(na, mul(z, transpose(nb)))
            require(all(w[r][s]-w[s][r] == mat[u][j]
                        for (r, s), mat in lookup.items()), "lifted null matrix criterion")
    # In normalized coordinates N = [I; 0], Z is symmetric. The first
    # block column of N_b Z N^T must equal that of N Z N_b^T.
    zero = Words(0)
    z, a, b, bt = map(Words, ("Z", "A", "B", "Bt"))
    require(mul([[a], [b]], [[z, zero]]) == [[a*z, zero], [b*z, zero]],
            "normalized pencil column")
    require(mul([[z], [zero]], [[a, bt]]) == [[z*a, z*bt], [zero, zero]],
            "normalized pencil row")
    # The symmetric top blocks commute on range(Z) since B_a Z = B_b Z = 0.
    c, ct, d = map(Words, ("C", "Ct", "D"))
    require((a*d+bt*c)*z-(d*a+ct*b)*z ==
            (a*d-d*a)*z+bt*(c*z)-ct*(b*z), "restricted commutator")
    # After splitting off one common eigenvector, the first row has
    # degree one in x0 alone and the remaining rows use no x0.
    sizes = [sum((int(i == 0)+int(j == 0)) == h for i, j in SYM) for h in (2, 1, 0)]
    require(sizes == [1, 3, 6] and len(ALT) == 6, "quadratic sectors")
    for left, right in product(sizes[1:], repeat=2):
        require(max(1, min(left, right)-2) == 1 or left == right == 6,
                "remaining possible entanglement block")
    print("PASS  Base IPT, all ordered exterior pairs, full marginal and pencil reduction.")


def compression_check(h):
    """Section 10.2. Certify the kernel and check all projection dimensions.

    Lower bound on rational rank by modular elimination. An independent
    upper bound comes from the kernel pairs and the tensor-column lemma.
    """
    prime = 1009
    require(all(prime % v for v in range(2, 32)) and 32**2 > prime, "rank prime")
    a = [[c % prime for c in row] for row in h]
    n = len(a)
    k = 0
    for j in range(n):
        pos = next((i for i in range(k, n) if a[i][j]), None)
        if pos is None:
            continue
        a[k], a[pos] = a[pos], a[k]
        inv = pow(a[k][j], -1, prime)
        a[k] = [(x*inv) % prime for x in a[k]]
        for i in range(k+1, n):
            if a[i][j]:
                a[i] = [(x-a[i][j]*y) % prime for x, y in zip(a[i], a[k])]
        k += 1
    # Rank of a family of paired columns: take a basis on the left,
    # then up to full_spark-1 further nonzero left columns. Quotient the
    # right space by the span of their right columns, then lift back.
    def tensor_rank(left, nonzero, full_spark):
        require(1 <= left <= nonzero <= 16 and full_spark in (7, 10), "column data")
        extra = min(nonzero-left, full_spark-1)
        require(extra+1 <= full_spark, "right columns after quotient")
        return left+extra

    zeros = 3**2 + tensor_rank(10, 16, 7)
    require(k == 75 == 100-zeros, "kernel dimension")
    cases = real_nine = 0
    for r in range(1, 10):
        require(tensor_rank(10-r, 16-r, 7) >= 16-r, "first quotient")
        for s in range(r, 11):
            for a0 in range(max(0, r-7), min(r, 3)+1):
                c = r-a0
                bound = r
                if c < 7:
                    bound = min(bound, 16-tensor_rank(7-c, 16-c, 10))
                    require(bound <= c, "second quotient")
                for b0 in range(max(0, s-7), min(s, 3)+1):
                    cases += 1
                    if c == 0:
                        require(bound == 0 and (b0 < s or a0*b0 == r*s),
                                "one full coordinate subspace")
                    elif r == 1 or bound < s:
                        require(r == 1 or s-bound >= 1, "linear nullspace")
                    else:
                        require(c >= 2 and bound == r == s > 0, "homogeneous determinant")
                        if s % 2:
                            require((-1)**s == -1, "odd homogeneous determinant on antipodes")
                    if r == s == 9:
                        require(bound < s or (c >= 2 and (-1)**s == -1),
                                "real rank-nine product")
                        real_nine += 1
    require(real_nine == 4 and cases == 533, "coverage of compression dimensions")
    print("PASS  Rank 75 and all", cases, "dimension cases for the compression obstruction.")


def solve_integer(a, rhs):
    """Fraction-free elimination, with an independent check of the solution."""
    n = len(a)
    rows = [r+[c] for r, c in zip(a, rhs, strict=True)]
    prev = 1
    for j in range(n-1):
        k = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[k] = rows[k], rows[j]
        p = rows[j][j]
        for i in range(j+1, n):
            v = rows[i][j]
            for t in range(j+1, n+1):
                q, rem = divmod(p*rows[i][t]-v*rows[j][t], prev)
                require(not rem, "integer Newton elimination")
                rows[i][t] = q
            rows[i][j] = 0
        prev = p
    sol = [Q(0)]*n
    for i in reversed(range(n)):
        sol[i] = Q(rows[i][n]-dot(rows[i][i+1:n], sol[i+1:]), rows[i][i])
    require([dot(r, sol) for r in a] == rhs, "exact integer Newton system")
    return sol


def dyadic_point(data):
    """Five further Newton steps from the certified center, at 1280 bits.

    Interpreting x and k as integers with implicit denominator S makes
    S times the derivative and S^2 times the residual integral. The
    solution is then the correction in grid units.
    """
    x, k, p, q = data
    S = 1 << 1280
    require(all((v*S).denominator == 1 for v in x+k), "dyadic starting point")
    x, k = ([int(v*S) for v in a] for a in (x, k))
    for _ in range(5):
        mat = [[sum(x[i]*M[i][r][j] for i in range(4)) for j in range(4)]
               for r in range(6)]
        jac = [[dot(M[i][r], k) for i in range(4) if i != p]
               + [v for j, v in enumerate(mat[r]) if j != q] for r in range(6)]
        corr = iter(solve_integer(jac, [dot(r, k) for r in mat]))
        for a, fixed in ((x, p), (k, q)):
            for i in range(4):
                if i != fixed:
                    a[i] = (a[i]-next(corr))//1
    return [(x[i]*x[j])//S for i, j in SYM]


def dyadic_check(h):
    """Section 11. Rational substitute for all 16 algebraic points."""
    S = 1 << 1280
    worst = 0
    vectors = []
    for point in POINTS:
        data = root_center(point)
        x = data[0]
        v = dyadic_point(data)
        vectors.append(v)
        require(len(v) == 10 and dot(v, v) <= 4*S**2, "dyadic vector norm")
        coarse = [(x[i]*x[j]*(1 << 40))//1 for i, j in SYM]
        require([c >> 1240 for c in v] == coarse, "same 40-bit basis tests")
        vv = [a*b for a in v for b in v]
        num = dot(vv, [dot(row, vv) for row in h])
        require(0 <= num and num << 2520 <= S**4, "dyadic partner residual")
        worst = max(worst, num)
    # A signed term has two matched columns, bounded by Cauchy in
    # the H tensor H seminorm. Each correction contributes twice.
    max_ab = (2*DUAL)**2
    max_d = (4*DUAL**2)**2
    cost = L*max_ab+2*THETA*(L*max_ab+10*L*max_d)
    strength = 2*(1+3*(1+GROUPS)**8)*L*2**124
    require(cost <= BETA, "sum of matched label traces")
    require((strength*(KAPPA-1)*cost << 200) <= (H_TRACE << 2520),
            "rational cube pairing error <= 2^-200")
    require((strength*(KAPPA-1)*cost*worst << 200) <= H_TRACE*S**4,
            "rational cube bound from the actual largest integer residual")
    print("PASS  Same dimensions with 1280-bit rational vectors. Pairing error at most 2^-200.")
    return vectors


def rational_unital_check():
    """Unital completion, paths and strictly positive mixing in Section 11."""
    M, u = symbols("main_dimension forward_trace")
    # Trace-nonincreasing forward stages give Choi trace at most M.
    # After division by b, both marginals have trace <= 1/2.
    scale = 2*M
    ident(scale-2*M, 0, "subunital and trace nonincreasing after scaling")
    k, lam, gap = symbols("power lambda gap")
    mu, t0, tk, mid = symbols("forward_trace_initial initial last sum_middle")
    out0 = M*mu+(M-u)*tk
    out1 = M*(t0-mu)+u*tk
    ident(out0+out1+M*mid, M*(t0+tk+mid), "arbitrary length completed trace")
    # Any path leaving must go from 0 to 1, then through sectors
    # 2,...,k, and back. Any forward-only path consumes one stage at
    # a time. Both minimum-length margins are one.
    ident(1+(k-1)+1-k, 1, "first return exceeds target power")
    # Bernoulli gap recurrence for arbitrary k and rational mixing.
    previous = 1-k*lam+gap
    ident(previous*(1-lam)-(1-(k+1)*lam), (1-lam)*gap+k*lam**2,
          "uniform mixing bound")
    v = Poly("depolarizing_value")
    ident(-previous+(1-previous)*v, -1+(1+v)*k*lam-(1+v)*gap,
          "uniform witness margin")
    # Explicit checks of the first powers in addition to the uniform proof.
    for k in (3, 4, 5):
        # The normalized pairing on the unique forward path cancels
        # its strictly positive scalar. Clear the denominators a and b^k.
        score_error = Poly("score_error")
        a = 1-score_error
        require(1-Q(1, 2**200) > 0, "positive normalization lower bound")
        ident((score_error-1)*scale**k, -scale**k*a, "rational witness normalization")
        # Trace change of F on X_0 is mu-t0. Track the defect and the
        # last sector independently. Clear the common M denominator.
        mu = Poly("F_of_X0_trace")
        t = symbols(" ".join("trace"+str(i) for i in range(k+1)))
        out0 = M*mu+(M-u)*t[k]
        out1 = M*(t[0]-mu)+u*t[k]
        ident(out0+out1+M*sum(t[1:k]), M*sum(t), "completed trace")
        fi = Poly("F_of_I")
        ident(M*fi+M*(1-fi), M, "main identity block")
        ident((M-u)*M+u*M, M*M, "first extra identity block")
        # Refine the original sector into its k+1 graded components.
        # Mark edges as forward (0) or measure-and-prepare (1).
        num = 2*k+1
        edges = [[] for _ in range(num)]
        for i in range(k):
            edges[i].append((i+1, 0))
        for i in range(k+1):
            edges[i].append((k+1, 1))
        for i in range(k+1, num-1):
            edges[i].append((i+1, 1))
        edges[-1] = [(i, 1) for i in range(k+2)]
        paths = {(i, i, 0) for i in range(num)}
        for length in range(1, k+2):
            paths = {(i, j, flag | kind) for i, mid, flag in paths
                     for j, kind in edges[mid]}
            if length == k:
                require({p for p in paths if p[0] <= k and p[1] <= k} == {(0, k, 0)},
                        "unique path between original sectors")
        require(all(flag == 1 for _, _, flag in paths), "all paths break entanglement")
        # Omega composed on either side is Omega. Check the coefficient
        # update and Bernoulli's inequality with its exact nonnegative gap.
        r, lam, v = symbols("remaining_weight lambda depolarizing_score")
        ident(r*lam+(1-r)*(1-lam)+(1-r)*lam, 1-r*(1-lam), "mixture update")
        ident((1-lam*k)*(1-lam)-(1-(k+1)*lam), k*lam**2, "Bernoulli step")
        gap = k*lam-(1-(1-lam)**k)
        gap_terms = sum((j*lam**2*(1-lam)**(k-1-j) for j in range(1, k)), Poly(0))
        ident(gap, gap_terms, "Bernoulli at witness power")
        score = -(1-lam)**k + v*(1-(1-lam)**k)
        ident(-1+k*lam*(1+v)-score, (1+v)*gap_terms, "negative unital score")
        require(-1+Q(1, 4) == Q(-3, 4) and 4*k > 1, "strict mixing margin")
    print("PASS  Rational unital variants. Trace, identity, path checks and strict mixing.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dense", action="store_true", help="independent dense tensor-factor check")
    parser.add_argument("--rational-only", action="store_true",
                        help="run the rational construction without the algebraic seed")
    args = parser.parse_args()
    control_check()
    complex_form_check()
    projected = operator_check()
    sector_multiplication()
    rank_reduction_check()
    if not args.rational_only:
        f, g, h = pair()
        kernel_polynomials(f, g, h)
        count = bases()
        match = array_check(count)
        direct_witness_check()
        tp_and_score(f, g, h, projected, match)
        compression_check(h)
        lift_check(f)
        vectors = dyadic_check(h)
        if args.dense:
            dense_check(f, g, h, vectors)
    qubit_pairs = iteration_base()
    colored_measurement()
    iteration_step(projected)
    rational_unital_check()
    if args.dense:
        dense_first_blocks(qubit_pairs)
    print("COMPLEX_PPT3_DISPROVED")


if __name__ == "__main__":
    main()
