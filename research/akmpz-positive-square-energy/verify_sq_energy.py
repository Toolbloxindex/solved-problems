#!/usr/bin/env python3
"""Offline exact checks for the square-energy paper. Python 3.10+, standard library."""
import resource

# A hard ceiling on this process's virtual address space, in bytes.
limit = 260_000_000
old, hard = resource.getrlimit(resource.RLIMIT_AS)
limit = min(v for v in (limit, old, hard) if v != resource.RLIM_INFINITY)
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt


def check(condition, context):
    if not condition:
        raise AssertionError(context)


def edge(a, b):
    return min(a, b), max(a, b)


def cycle(n, start=0):
    return [edge(start+i, start+(i+1) % n) for i in range(n)]


def adjacency(n, edges):
    nb = [[] for _ in range(n)]
    seen = set()
    for a, b in edges:
        e = edge(a, b)
        check(0 <= e[0] < e[1] < n and e not in seen, ('simple', n, e))
        seen.add(e)
        nb[a].append(b)
        nb[b].append(a)
    reached = {0}
    queue = [0]
    for v in queue:
        for u in nb[v]:
            if u not in reached:
                reached.add(u)
                queue.append(u)
    check(len(queue) == n, ('connected', n, edges))
    return nb


def charpoly(nb):
    """Newton identities. Pack the nonnegative walk counts in independent bit fields."""
    n = len(nb)
    delta = max(map(len, nb))
    bits = max(1, (delta**n).bit_length())
    mask = (1 << bits) - 1
    rows = [1 << (i*bits) for i in range(n)]
    p = [1]
    traces = []
    for k in range(1, n+1):
        rows = [sum(rows[j] for j in v) for v in nb]
        traces.append(sum((row >> (i*bits)) & mask for i, row in enumerate(rows)))
        c, rem = divmod(-sum(a*b for a, b in zip(p, reversed(traces))), k)
        check(rem == 0, 'Newton divisibility')
        p.append(c)
    check(p[1] == 0 and (n == 1 or -2*p[2] == sum(map(len, nb))), 'trace')
    return tuple(p)


def changes(p):
    seq = [x > 0 for x in p if x]
    return sum(a != b for a, b in zip(seq, seq[1:]))


def inertia(p):
    pos = changes(p)
    neg = changes([(-1)**i * c for i, c in enumerate(p)])
    z = next(i for i, c in enumerate(reversed(p)) if c)
    check(pos + neg + z == len(p)-1, 'real roots')
    return pos, z, neg


def above(p, a, b):
    """Count roots strictly above a/b by Descartes on b^n p((X+a)/b)."""
    coeff = []
    bp = 1
    for c in p:
        coeff.append(c*bp)
        bp *= b
    for j in range(len(p)-1, 0, -1):
        for i in range(1, j+1):
            coeff[i] += a*coeff[i-1]
    return changes(coeff)


def positive_bounds(p, bits):
    """Dyadic enclosures with multiplicity. Intervals are open left, closed right."""
    n = len(p)-1
    while p[-1] == 0:
        p = p[:-1]
    d = 1 << bits
    todo = [(0, n*d, changes(p), 0)]
    lo = hi = 0
    while todo:
        a, b, na, nb = todo.pop()
        if na == nb:
            continue
        if b-a == 1:
            lo += (na-nb)*a*a
            hi += (na-nb)*b*b
        else:
            c = (a+b)//2
            nc = above(p, c, d)
            check(nb <= nc <= na, 'root counts')
            todo.extend(((a,c,na,nc), (c,b,nc,nb)))
    return Q(lo,d*d), Q(hi,d*d)


def compare(p, target, sign=1):
    for bits in (6, 12, 24, 48, 96):
        lo, hi = positive_bounds(p, bits)
        if (sign == 1 and lo > target) or (sign == -1 and hi < target):
            return
        if (sign == 1 and hi <= target) or (sign == -1 and lo >= target):
            break
    raise AssertionError(('strict comparison', p, target, sign, lo, hi))


def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return tuple(out)


def line_graph(E):
    return [(i,j) for i,j in combinations(range(len(E)),2) if set(E[i]) & set(E[j])]


def det(A):
    a = [list(map(Q, row)) for row in A]
    ans = 1
    for i in range(len(a)):
        j = next((j for j in range(i,len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            ans = -ans
            a[i], a[j] = a[j], a[i]
        ans *= a[i][i]
        for j in range(i+1, len(a)):
            c = a[j][i]/a[i][i]
            if c:
                a[j] = [x-c*y for x,y in zip(a[j],a[i])]
    return ans


def inertia_checks():
    # Inverse of the internal P4 in a four-vertex subdivision.
    P = [[int(abs(i-j)==1) for i in range(4)] for j in range(4)]
    pinv = [[0,1,0,-1],[1,0,0,0],[0,0,0,1],[-1,0,1,0]]
    check(det(P)==1 and all(sum(P[i][t]*pinv[t][j] for t in range(4)) == (i==j)
                            for i in range(4) for j in range(4)), 'P4 inverse')
    u, = variables('u')
    w = 5+u
    check(-(3-w)-(w-2) == Poly.aspoly(-1), 'point contrast determinant')
    twice_det = (w-1)*((w-2)*(w-3)-4)
    check(twice_det.nonnegative() and twice_det['']>0, 'constant subspace determinant')
    for k in range(5, 10):
        pairs = list(combinations(range(k),2))
        N = len(pairs)
        E = pairs + [(i, k+j) for j, pair in enumerate(pairs) for i in pair]
        E += [(k+i,k+j) for i,j in combinations(range(N),2)
              if not set(pairs[i]) & set(pairs[j])]
        p = charpoly(adjacency(N+k, E))
        b = comb(k-2,2)
        want = (1, -(k-1+b), (k-1)*(b-2))
        for _ in range(k-1):
            want = mul(want,(1,k-2,-1))
        for _ in range(N-k):
            want = mul(want,(1,-1))
        check(p == want and inertia(p) == (N+1,0,k-1), ('Chen and Li', k))
    E = cycle(4)+cycle(5,4)+cycle(5,9)+[(0,4),(1,9)]
    nb = adjacency(14, E)
    B = [[len(nb[i])-2 if i == j else int(j in nb[i])
          for j in range(14)] for i in range(14)]
    diag_cof = [det([row[:v]+row[v+1:] for i,row in enumerate(B) if i != v])
                for v in range(14)]
    check(det(B) == -4 and diag_cof[13] == -2, ('resolvent',diag_cof))
    p = charpoly(adjacency(16, line_graph(E)))
    want = (1,)
    for f in [(1,-2),(1,-1),(1,2),(1,2),(1,1,-1),(1,1,-1),
              (1,-2,-4,1),(1,-1,-6,3,7,-2)]:
        want = mul(want,f)
    check(p == want and inertia(p) == (9,0,7), 'Francis and Uptain')
    for k in (2,3,4):
        for tree in ([(0,i) for i in range(1,k)], [(i-1,i) for i in range(1,k)]):
            F = [(u+14*i,v+14*i) for i in range(k) for u,v in E]
            F += [(13+14*i,13+14*j) for i,j in tree]
            adjacency(14*k,F)
            check(inertia(charpoly(adjacency(len(F),line_graph(F)))) ==
                  (9*k,0,8*k-1), ('joined copies',k))
    print('Known inertia counterexamples and families OK. W5 (11,0,4), line (9,0,7).')


def face_map(faces):
    left = {}
    for a,b,c in faces:
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            check((x,y) not in left, 'directed edge repeated')
            left[x,y] = z
    check(all((y,x) in left for x,y in left), 'edge has only one side')
    return left


def expand(faces, n):
    """Replace a disk of one, two or three consecutive fan triangles by a cone."""
    left = face_map(faces)
    for (a,b), c in left.items():
        path = [b,c]
        removed = set()
        for size in (1,2,3):
            if size > 1:
                nxt = left[a,path[-1]]
                if nxt in path:
                    break
                path.append(nxt)
            removed.add((a,path[-2]))
            if size == 1 and a != min(a,b,c):
                continue
            rim = [a]+path
            new = [(x,y,n) for x,y in zip(rim,rim[1:]+rim[:1])]
            yield [f for f in faces if not any(d in removed for d in zip(f,f[1:]+f[:1]))] + new


def map_key(left, nb):
    # A directed edge and an orientation prescribe the entire traversal.
    # A matching code explicitly supplies a relabeling, including faces.
    deg = [len(v) for v in nb]
    key = min((deg[i],deg[j]) for i,j in left)
    best = None
    for i,j in left:
        if (deg[i],deg[j]) != key:
            continue
        for reverse in (False,True):
            labels = {i:0,j:1}
            queue = [(i,j),(j,i)]
            marked = set(queue)
            code = []
            for x,y in queue:
                z = left[y,x] if reverse else left[x,y]
                code.append(labels.setdefault(z,len(labels)))
                for e in ((z,y),(x,z)):
                    if e not in marked:
                        marked.add(e)
                        queue.append(e)
            check(len(marked) == len(left) and len(labels) == len(nb), 'traversal')
            code = bytes(code)
            if best is None or code < best:
                best = code
    return best


def polygon(i,j):
    if j == i+1:
        yield [(i,j)]
        return
    for mid in range(i+1,j):
        for a in polygon(i,mid):
            for b in polygon(mid,j):
                yield a+b+[(i,j)]


def planar_checks():
    # Uniform bounds at the smallest allowed parameters in Section 4.3.
    a = Q(9,10)
    b = Q(11,8)
    check(4*17 > (8+Q(6,25))**2, 'two nonadjacent poles')
    check(b*b+2*b*4 > 11, 'two adjacent poles')
    check(2*a*a+2*a*3 > 7, 'fan compression')
    print('Planar subclass bounds OK.')
    maps = [[(0,1,2),(0,2,1)]]
    for n in range(3,12):
        if n > 3:
            next_maps = {}
            for faces in maps:
                for F in expand(faces,n-1):
                    left = face_map(F)
                    nb = adjacency(n, [(a,b) for a,b in left if a < b])
                    next_maps.setdefault(map_key(left,nb),F)
            maps = list(next_maps.values())
        for F in maps:
            left = face_map(F)
            E = [(a,b) for a,b in left if a < b]
            check(len(E) == 3*n-6 and len(F) == 2*n-4, 'triangulation')
            compare(charpoly(adjacency(n,E)), 3*n if n >= 10 else 3*n-6)
        check(len(maps)==[1,1,1,2,5,14,50,233,1249][n-3], ('maps', n, len(maps)))
        print('Sphere n =',n,'maps =',len(maps))
    for n in (8,9,10,11):
        cache = set()
        count = 0
        for E in polygon(0,n-1):
            check(len(E)==2*n-3, 'polygon')
            p = charpoly(adjacency(n,E))
            if p not in cache:
                compare(p,2*n)
                cache.add(p)
            count += 1
        check(count == comb(2*n-4,n-2)//(n-1), 'Catalan number')
        print('Polygon n =',n,'triangulations =',count)
    for n in (8,9,10):
        E = cycle(n-2)+[(i,j) for i in range(n-2) for j in (n-1,n-2)]
        p = charpoly(adjacency(n,E))
        compare(p,3*n,1 if n>=10 else -1)
        print('Bipyramid',n,positive_bounds(p,24))
    for n in (7,8):
        E = [(0,i) for i in range(1,n)] + [(i,i+1) for i in range(1,n-1)]
        p = charpoly(adjacency(n,E))
        compare(p,2*n,1 if n>=8 else -1)
        print('Fan',n,positive_bounds(p,24))


# Multivariate polynomials over the rationals. A monomial is a sorted string.
class Poly(dict):
    @staticmethod
    def aspoly(x):
        if isinstance(x, Poly):
            return x
        return Poly({'': Q(x)}) if x else Poly()

    def __add__(self, value):
        out = Poly(self)
        for k, v in self.aspoly(value).items():
            out[k] = out.get(k, 0) + v
            if not out[k]:
                del out[k]
        return out

    __radd__ = __add__

    def __neg__(self):
        return Poly({k:-v for k,v in self.items()})

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, value):
        out = defaultdict(int)
        for k,v in self.items():
            for j,u in self.aspoly(value).items():
                out[''.join(sorted(k+j))] += v*u
        return Poly({k:v for k,v in out.items() if v})

    __rmul__ = __mul__

    def __pow__(self, n):
        out = self.aspoly(1)
        for _ in range(n):
            out = out*self
        return out

    def nonnegative(self):
        return all(v >= 0 for v in self.values())


def variables(names):
    return [Poly({s:Q(1)}) for s in names]


def sqrt_lower(x):
    y = isqrt(x*10**12//1)
    check(y*y <= x*10**12 < (y+1)**2, 'sqrt enclosure')
    return Q(y, 10**6)


def phase_checks():
    d,x,t,a,b,f,h,g,r,u,v,c = variables('dxtabfhgruvc')
    # Integration by parts after differentiating atan(x/t)-x/t.
    check(-x*t**2+x*(t**2+x**2) == x**3, 'phase derivative')
    check((1-Q(1,2)*Q(1,3)) > 0 and
          (Q(1,2)+Q(1,3))/(1-Q(1,2)*Q(1,3)) == 1, 'angle addition')
    # d/dx (atan(x) - x + x^3/3), denominator 1+x^2
    check(1+(x**2-1)*(1+x**2)==x**4, 'atan lower bound')
    check(4*sum(z-z**3/3 for z in (Q(1,2),Q(1,3))) > Q(31,10), 'pi')
    check(5 < Q(56,25)**2, 'unicyclic deficit')
    check(charpoly(adjacency(5, cycle(5))) ==
          mul((1,-2),mul((1,1,-1),(1,1,-1))), 'pentagon')
    # The slack in r(g-f) >= f^3 is a sum of three nonnegative terms.
    check(r*(g-f)-f**3 ==
          r*(g-f*(1+h))+f*(r*h-g*g)+f*(g-f)*(g+f), 'resolvent slack')
    check(x*(t**2+x**2)-x*(t**2+Q(3,4)*d**2) ==
          x**3-Q(3,4)*d**2*x, 'tilt')
    check(d**3-4*x**3+3*d*d*x == (d-x)*(2*x+d)**2, 'cubic')
    check(((2+u)**2-2*(2+u)).nonnegative(), 'outer interval d >= 2')
    check(Q(3,4)*Q(1,4) < Q(1,4)*Q(8,9), 'inner interval')
    check(9*(t*t+d+x*x)-8*(t*t+Q(9,8)*d) == t*t+9*x*x, 'ratio')
    # Partial fraction identities for the two integrals.
    check((t*t+b*b)-(t*t+a*a)==(b-a)*(b+a), 'two poles')
    check(d**4 == Q(4,3)*d*d*((t*t+Q(3,4)*d*d)-t*t), 'tail poles')
    bounds = [96,156,228,308,398,497,603]
    for deg, bound in enumerate(bounds,3):
        la = sqrt_lower(Q(9*deg,8))
        lb = sqrt_lower(Q(3*deg*deg,4))
        upper = deg**4/(4*la*lb*(la+lb))
        check(upper < Q(bound,100) <= deg-Q(51,25), ('degree',deg,upper))
    check(Q(7,4)**2 > 3 and Q(4,9)-Q(4,9)/Q(7,4) == Q(4,21), 'tail')
    check((Q(17,21)*(10+u)-Q(51,25)-Q(3,5)*(10+u)).nonnegative(), 'large d')
    check((x-a)**2*(x+2*a) == x**3-a**3-3*a**2*(x-a), 'cube convexity')
    check(2*(Q(3,10)*d)**3 == d*(Q(1,2)*d)**2*Q(3,5)**3, 'Jensen scale')
    check(Q(31,10)**2 * Q(3,5)**3 > Q(51,25), 'strict saving')
    # Excess over c_i-1 for an H_i, and deficits relative to C_i for a branch.
    check(max(1, Q(6,25), 0) == 1, 'one small branch')
    for rank in (0,1):
        for Ci, cap in ((1,Q(6,25)),(2+u,Q(24,25)+u)):
            gap = Poly.aspoly(Ci-Q(13,25)-rank*Q(6,25)-cap)
            check(gap.nonnegative(), ('two small branches',rank,Ci))
    check((c-1)+r == c+r-1 and 2*Q(13,25) == Q(51,25)-1, 'branch sums')
    print('Phase proof OK. Cubic, resolvent slack, degrees 3 to 9, tail, induction.')


def determinant_checks():
    """For test cores, check the bound before atan, for every positive t."""
    t, = variables('t')

    def split(p):
        # det(tI+iA)=i^(-n) p(it). Keep real and imaginary parts separately.
        n = len(p)-1
        return tuple(sum(((-1)**((j+1)//2)*p[j]*t**(n-j)
                          for j in range(i,n+1,2)), Poly()) for i in (0,1))

    for d in range(3,14):
        # d internally disjoint paths of lengths 2 and 3. Vertex 0 is
        # a maximum-degree vertex in the core but not in the full graph.
        edges = []
        n = 2
        for j in range(d):
            path = [0]+list(range(n,n+1+j%2))+[1]
            n += 1+j%2
            edges.extend(zip(path,path[1:]))
        edges.extend((2,j) for j in range(n,n+2*d))
        n += 2*d
        edges.extend([(0,n),(n,n+1)])
        A = adjacency(n+2,edges)
        H = [[x-1 for x in row if x] for row in A[1:]]
        a,b = split(charpoly(A))
        c,e = split(charpoly(H))
        # R+iI is the pivot times the squared modulus of the minor.
        R,I = a*c+b*e, b*c-a*e
        slack = d**4*R-4*t*(t**2+Q(3*d*d,4))*(t**2+Q(9*d,8))*I
        check(all(z and z.nonnegative() for z in (R,I,slack)),
              ('all t determinant check',d))
    print('Exact determinant bound before atan for every t > 0 on 11 test graphs.')


def sampling_checks():
    x,y,b,c,a,z,k,h,r = variables('xybcazkhr')
    check((1-b+b*c)*(1-c+b*c)-b*c == (1-b)*(1-c)*(1+b*c),
          'opposite entries')
    check(a*(a*x*x+b*y*y-2*x*y) == (a*x-y)**2+(a*b-1)*y*y,
          'reciprocal sums')
    check((x*x+y*y)*(a*a+b*b)-(x*a+y*b)**2 == (x*b-y*a)**2,
          'Cauchy pair')
    # For the uniform h-fold duplication argument, convexity of z^h
    # follows from its second derivative h(h-1) z^(h-2), h >= 2.
    check(((h+2)*(h+1)).nonnegative(), 'convexity')
    # Relative normalization for sampling without replacement.
    # The slack from replacing n(n-1)k/(k-1) by n^2 k/(k-1).
    check(x*x*k-x*(x-1)*k == x*k, 'pair scaling')
    # If e has prefix hit probability b, its conditional probability
    # a of D_e given no hit differs from the marginal by b(a-c).
    check(a-((1-b)*a+b*c) == b*(a-c), 'conditioned prefix')
    # Sum of row bounds versus mass on a partial partition.
    check(r*(x*x+y*y)-(x+y)**2 ==
          (r-2)*(x*x+y*y)+(x-y)**2, 'two vectors in the Gram estimate')
    # With X=s+/n^2 and the notation in (14), X^2 <= U(VX+W).
    # If X >= UV + delta then X(X-UV) >= delta^2.
    X = a*b+z
    check(X**2-a*b*X-z**2 == a*b*z, 'quadratic estimate')
    print('Sampling proof OK. Opposite entries, harmonic and quadratic identities.')


def pivot_checks():
    from itertools import permutations
    n = 5
    pairs = list(combinations(range(n),2))
    orders = list(permutations(range(n)))
    for mask in range(1 << len(pairs)):
        edges = [e for j,e in enumerate(pairs) if (mask >> j) & 1]
        nb = [set() for _ in range(n)]
        for a,b in edges:
            nb[a].add(b)
            nb[b].add(a)
        pivots = [0]*n
        sep = Counter()
        for order in orders:
            blocks = [-1]*n
            present = set(order)
            for x in order:
                if x in present:
                    pivots[x] += 1
                    for y in present - nb[x]:
                        blocks[y] = x
                    present.intersection_update(nb[x])
            for a,b in edges:
                if blocks[a] != blocks[b]:
                    sep[a,b] += 1
        for v in range(n):
            value = Q(len(orders),pivots[v]) + sum(Q(len(orders),sep[edge(v,u)])
                                                  for u in nb[v])
            check(value <= n, ('harmonic',mask,v))
    print('Harmonic inequality OK on all 1024 labeled graphs of order 5.')


def exact_search():
    counts = Counter()
    seen = set()

    def test(name,n,E,cut=None,sign=1):
        p = charpoly(adjacency(n,E))
        counts[name] += 1
        if cut is None:  # tested only for bipartite constructions
            check(not any(p[1::2]), ('paired spectrum', name, E))
            return
        if len(E) >= n+1 and cut == n:
            cut = n+Q(1,25)
            nb = adjacency(n,E)
            if not any(set(nb[i]).intersection(nb[j]) for i,j in E):
                neg = tuple((-1)**i*x for i,x in enumerate(p))
                if (neg,cut,1) not in seen:
                    compare(neg,cut)
                    seen.add((neg,cut,1))
                counts['negative triangle-free checks'] += 1
        key = (p,cut,sign)
        if key not in seen:
            try:
                compare(p,cut,sign)
            except AssertionError:
                print(name,n,E)
                raise
            seen.add(key)

    for n in range(2,22):
        for arms in range(1,n):
            test('subdivided stars',n,[(i,max(0,i-arms)) for i in range(1,n)])
    for k in range(3,12):
        for extra in range(7):
            n = k+extra
            for style in range(4):
                E = cycle(k)
                for i in range(k,n):
                    root = [0, (i-k) % k, i-1, 0 if (i-k)%2==0 else i-1][style]
                    E.append((i,root))
                test('unicyclic',n,E,n if k%2 else None,1 if k%4==3 else -1)
                for j in range(2,k//2+1):
                    test('bicyclic',n,E+[(0,j)],n)
    for sizes in product(range(1,6),repeat=5):
        sets = []
        n = 0
        for size in sizes:
            sets.append(range(n,n+size))
            n += size
        E = [(a,b) for i,j in cycle(5) for a in sets[i] for b in sets[j]]
        if len(E)>n:
            test('C5 blowups',n,E,n)
    for n in (11,14,18,22):
        for seed in range(12):
            E = cycle(3)
            faces = [(0,1,2),(0,2,1)]
            for j in range(3,n):
                a,b,c = faces.pop(((j+seed)*seed) % len(faces))
                E.extend([(j,a),(j,b),(j,c)])
                faces.extend([(j,a,b),(j,b,c),(j,c,a)])
            test('stacked',n,E,3*n)
    for h,k in product(range(3,9),repeat=2):
        for length in (1,2,4):
            E = cycle(h)+cycle(k,h)
            path = [0]+list(range(h+k,h+k+length-1))+[h]
            E += list(zip(path,path[1:]))
            n = h+k+length-1
            test('two cycles joined by a path',n,E,n)
    bad = 0
    for l,h,k in product(range(3,11),repeat=3):
        for j in range(1,l//2+1):
            E = cycle(l)+cycle(h,l)+cycle(k,l+h)+[(0,l),(j,l+h)]
            adjacency(l+h+k,E)
            p = charpoly(adjacency(len(E),line_graph(E)))
            pos,zero,neg = inertia(p)
            counts['line graphs'] += 1
            expected = h%4==1 and k%4==1 and {j%4, (l-j)%4}=={1,3}
            check((pos>neg+1) == expected, ('line graph criterion',l,h,k,j))
            bad += int(pos>neg+1)
    check(bad==12 and counts['line graphs']==1536,'line graph search')
    print('Exact search counts (with repetitions)',dict(counts))
    print('Line-graph violations in the search',bad)


def test_root_counter():
    # Calibrate with repeated roots, including exact subdivision points.
    for roots in [(-2,-1,-1,0,0,0,1,1,2), (-4,0,1,1,1,1), (-1,0,0,1)]:
        p = (1,)
        for z in roots:
            p = mul(p,(1,-z))
        for a in range(-18,19):
            check(above(p,a,4)==sum(4*z>a for z in roots), ('root counter',a))
        lo,hi = positive_bounds(p,12)
        check(lo < sum(z*z for z in roots if z>0) <= hi, 'enclosure test')


def main():
    test_root_counter()
    phase_checks()
    determinant_checks()
    sampling_checks()
    pivot_checks()
    inertia_checks()
    planar_checks()
    exact_search()
    print('Peak RSS (KiB on Linux)', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print('PASS, 0 failures')


if __name__ == '__main__':
    main()
