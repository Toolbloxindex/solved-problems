#!/usr/bin/env python3
"""Exact finite witnesses for zero-error codes and fractional rank. Python 3.10+ on Linux."""
import resource

# Impose a hard limit on virtual address space, including shared libraries.
MAX_AS = 220 * 1024 * 1024
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
limit = min([MAX_AS] + [v for v in (soft, hard) if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm, prod

checks = 0


def check(ok, label):
    global checks
    checks += 1
    if not ok:
        raise ArithmeticError(label)


def rank2(rows):
    pivots = {}
    for value in rows:
        while value:
            k = value.bit_length()
            if k not in pivots:
                pivots[k] = value
                break
            value ^= pivots[k]
    return len(pivots)


def psd(A):
    """Integer congruence elimination. A zero diagonal forces its row to vanish."""
    n = len(A)
    scale = lcm(*(x.denominator for row in A for x in row))
    B = [[int(x * scale) for x in row] for row in A]
    if any(B[i][j] != B[j][i] for i in range(n) for j in range(i)):
        return False
    for i, row in enumerate(B):
        pivot = row[i]
        if pivot < 0:
            return False
        if not pivot:
            if any(row[i:]):
                return False
            continue
        div = 0
        for j in range(i + 1, n):
            for k in range(i + 1, j + 1):
                val = pivot * B[j][k] - B[j][i] * row[k]
                B[j][k] = B[k][j] = val
                div = gcd(div, val)
        if div > 1:
            for j in range(i + 1, n):
                for k in range(i + 1, n):
                    B[j][k] //= div
    return True


def distance(v, w):
    return sum(i != j for i, j in zip(v, w))


def parity_code(alph):
    k = len(alph)
    rows = [(0,) * (k + 1), ((1 - k) % 2,) + (1,) * k]
    for i, m in enumerate(alph):
        for a in range(2, m):
            rows.append((i % 2,) + (1,) * i + (a,) + (0,) * (k - i - 1))
    return rows


def check_codes():
    for alph in [(2, 4), (4, 4), (4, 6), (4, 4, 4), (4, 6, 8), (6, 6), (4, 4, 4, 6)]:
        code = parity_code(alph)
        size = 2 + sum(m - 2 for m in alph)
        check(len(code) == size and all(distance(u, v) % 2 for u, v in combinations(code, 2)),
              ("parity code", alph))
        words = list(product(range(2), *map(range, alph)))
        rows = (sum((1 - distance(u, v) % 2) << j for j, v in enumerate(words))
                for u in words)
        check(rank2(rows) == size, ("binary rank", alph))
        square = list(product(code, repeat=2))
        check(all(any(distance(a, b) % 2 for a, b in zip(u, v))
                  for u, v in combinations(square, 2)), "square code")

    vertices = list(product(range(2), range(4), range(4)))
    code = parity_code([4, 4])
    def edge(i, j):
        return i != j and distance(vertices[i], vertices[j]) % 2 == 0
    check(all(edge(vertices.index((0, i, i)), vertices.index((0, j, j)))
              for i, j in combinations(range(4), 2)), "clique")
    pairs = [(i, i) for i in range(32)] + [(vertices.index(v), j)
                                        for v in code for j in (32, 33)]
    def edge_d(i, j):
        return max(i, j) < 32 and i != j and not edge(i, j)
    check(len(pairs) == 44 and all(
        (i != k and not edge(i, k)) or (j != l and not edge_d(j, l))
        for (i, j), (k, l) in combinations(pairs, 2)), "44-word product")
    # Explicit isomorphism to the binary odd-weight graph via the six code vertices.
    masks = [sum((1 - distance(w, c) % 2) << j for j, c in enumerate(code))
             for w in vertices]
    check(set(masks) == {i for i in range(64) if i.bit_count() % 2 == 1}
          and all(((masks[i] & masks[j]).bit_count() % 2) == edge(i, j)
                  for i, j in combinations(range(32), 2)), "odd-weight identification")


def form(i, j, s):
    return sum(((i >> (2*k)) & 1) * ((j >> (2*k+1)) & 1)
               + ((j >> (2*k)) & 1) * ((i >> (2*k+1)) & 1)
               for k in range(s)) % 2


def check_lift(labels, sign, u, target, nonnegative):
    # Reconstruct the full primal on both bit lifts and test it independently.
    base = [(a, bit) for a in labels for bit in (0, 1)]
    matrix = []
    for a, i in base:
        row = []
        for b, j in base:
            adj_or_equal = sign(a, b) == (-1)**(i ^ j)
            val = int(a == b) if adj_or_equal else u(a, b) - int(a == b)
            row.append(val)
        matrix.append(row)
    check(all(sum(row) == target for row in matrix), ("row sums", target))
    check(not nonnegative or min(map(min, matrix)) >= 0, "Schrijver entry signs")
    check(psd(matrix), ("full PSD", target))


def check_theta():
    for h, m in product((2, 4, 8, 16, 32, 64), range(4, 38, 2)):
        b = m-1
        D = 3*m-4
        z = F(m, D*(h+1))
        neg = m + F(m*m*(h-1), D)
        theta1 = F(2*h*(3*m-4), m)
        theta2 = F(m*(m-4+h*m), 2*(m-2))
        check(neg < max(theta1, theta2) and neg >= m+2*(h.bit_length()-1),
              ("separations", h, m))
        def objective(x, y, z, w):
            return x + b*y + h*h*(z+b*w)
        def slacks(x, y, z, w):
            return (x-y+h*h*(z-w), 2-x+b*y+h*(z-b*w), 2-x-y-h*(z+w), x+z-1)
        coeff = (b*(m-4), m*(h-1), m*b*(h+1), m*m*h)
        for i in range(5):
            arg = tuple(int(j == i) for j in range(4))
            check(sum(a*v for a, v in zip(coeff, slacks(*arg))) ==
                  D*(neg-objective(*arg)), "dual coefficient identity")
        # Unrestricted theta dual: take a convex combination of two
        # affine upper bounds to eliminate the remaining scalar u.
        alpha, beta = F(m-2, m), F(2*b, m)
        slope = alpha*(h+1)*F(m-2, 2)-beta*(h-1)
        delta = F(m*(h-1), 2)
        mix = F(1) if slope <= 0 else delta/(delta+slope)
        weights = (mix*alpha, mix*alpha*(h+1)*F(m, 2),
                   mix*beta+(1-mix)*F(m, 2), (1-mix)*F(m-2, 2),
                   max(-slope, 0)*F(2, m), max(-slope, 0)*alpha)
        check(min(weights) >= 0 and 0 <= mix <= 1, 'dual signs')
        # Affine identities are determined at zero and the four unit vectors.
        for i in range(5):
            x, y, z0, w = (int(j == i) for j in range(4))
            gaps = (h*(2-x+b*y+h*(z0-b*w)), x-y,
                    h*(2-x-y-h*(z0+w)), x-y+h*h*(z0-w),
                    x+b*y, x-y)
            check(sum(a*v for a, v in zip(weights, gaps)) ==
                  max(theta1, theta2)-objective(x, y, z0, w),
                  ('unrestricted theta dual', h, m, i))
        a, t = F(m-4, 2*(m-2)), F(m, 2*h*(m-2))
        candidates = [
            (1-z, 1-(2*h+1)*z, z, (1+F(2, h))*z, neg, True),
            (0, 0, F(2*(m-2), m*h), F(4, m*h), theta1, False),
            (a, a, t, t, theta2, False)]
        for x, y, z, w, val, nn in candidates:
            check(objective(x,y,z,w) == val and min(
                x-y, x+b*y, x-y+h*h*(z-w), val,
                2-x+b*y-h*abs(z-b*w), 2-x-y-h*abs(z+w)) >= 0, "theta eigenspaces")
            if nn:
                check(min(z,w,y+w,x+z-1) >= 0, "lift entries")
            if h == 2 and m <= 8:
                def sign(i, j):
                    return (-1)**(form(i[0],j[0],1) + (i[1] != j[1]))
                def u(i, j):
                    return ((x if i[1] == j[1] else y) if i[0] == j[0] else 0) + (
                        z if i[1] == j[1] else w)
                check_lift(list(product(range(4),range(m))), sign,u,val,nn)
    for ell in (4, 8, 16, 32):
        n = ell*ell-1
        e = F(ell-3, ell-2)
        f = (2-e)/ell
        for a,b,c,val,nn in [(e,f,f/(ell-1),ell+2,True),
                              (0,F(2,ell),0,F(2*n,ell),False)]:
            check(a+n*b-c == val and min(a-ell*abs(c),2-a-ell*abs(b),2-a+b-n*c) >= 0,
                  "punctured eigenspaces")
            if ell == 4:
                def sign(i,j):
                    return (-1)**form(i,j,2)
                check_lift(list(range(1,16)),sign,
                           lambda i,j: a*(i==j)+b+c*sign(i,j),val,nn)
    # Puncture the unused base point (2,2) after the switching and a translation.
    base = [(i,b) for i in range(1,16) for b in (0,1)]
    def fits(u,v):
        return int(form(u[0],v[0],2) == (u[1]^v[1]))
    rows = [sum(fits(u,v)<<j for j,v in enumerate(base)) for u in base]
    check(rank2(rows) == 6, "30-vertex rank")
    code = []
    for bit,x,y in parity_code([4,4]):
        i = x+4*y
        code.append((i^10, bit ^ (x!=0) ^ (y!=0) ^ form(i,10,2)))
    check(all(v in base for v in code) and
          not any(fits(v,w) for v,w in combinations(code,2)), "30-vertex code")


# F_(2^18), polynomial basis in the element z of order 27.
MODULUS = (1 << 18) | (1 << 9) | 1


def multiply(x, y):
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x >> 18:
            x ^= MODULUS
        y >>= 1
    return out


def power(x, exponent):
    a = 1
    while exponent:
        if exponent & 1:
            a = multiply(a, x)
        x = multiply(x, x)
        exponent >>= 1
    return a


def relative_trace(x):
    value = 0
    for _ in range(9):
        value ^= x
        x = multiply(x,x)
        x = multiply(x,x)
    return value


def cosine_minorants(n):
    den = 7*n
    divisor = den**14 * factorial(14)
    coeff = [(-1)**j * den**(14-2*j) * (factorial(14)//factorial(2*j))
             for j in range(8)]
    table = []
    for i in range(n//2+1):
        sq = (44*i)**2
        value = 0
        for c in reversed(coeff):
            value = value*sq+c
        table.append(value*100000//divisor - 1300)
    return table + table[:0:-1]


def check_circulants():
    order = 2**18 - 1
    check(order == 27*7*19*73 and power(11, order) == 1
          and all(power(11, order//p) != 1 for p in (3,7,19,73)), "generator")
    check(all(relative_trace(1 << i) == ((1 << i) & 513) for i in range(18)),
          "linear trace on a basis")
    check(power(2,27) == 1 and power(2,9) != 1, "order 27")
    for n, degree, minimum, b in [(12483,638,-7522268,76), (87381,5426,-27749866,278)]:
        gen = power(11,87381//n)
        x = 1
        trace = []
        for i in range(n):
            trace.append(x & 513)
            x = multiply(x,gen)
        check(x in (1,512,513), "period up to K*")
        D = {i for i in range(n) if trace[i] == trace[-i] == 0}
        check(0 not in D and len(D) == degree and
              D == {2*i % n for i in D} == {-i % n for i in D}, "distance orbits")
        code = range(0,n,n//9)
        check(all((i-j) % n in D for i,j in combinations(code,2)), "cyclic code")
        # A K-linear rank certificate for the inverse representatives, expanded over F2.
        inv = power(gen, order-1)
        def binary_columns():
            xx = 1
            for _ in range(n):
                yield xx
                yield multiply(xx,512)
                xx = multiply(xx,inv)
        check(rank2(binary_columns()) == 18, "rank nine over K")
        table = cosine_minorants(n)
        seen = set()
        low = 0
        residues = sorted(D)
        for u in range(1,n):
            if u in seen:
                continue
            t = u
            while t not in seen:
                seen.update((t,n-t))
                t = 2*t % n
            low = min(low, sum(table[u*d % n] for d in residues))
        check(len(seen) == n-1 and low == minimum and low >= -100000*b
              and degree > 8*b, ("Fourier certificate", n,low))
        print(f"  cyclic order {n}, degree {degree}, integer minimum {low}, capacity 9")
    check(2**27 > (60*27)**2, "large-r base inequality")
    # Explicit fourth-moment counting in F4 using z^9 in the larger field.
    pairs = {}
    for x,y in product((1,512,513),repeat=2):
        key = (x ^ y, multiply(x,x) ^ multiply(y,y))
        pairs[key] = pairs.get(key,0)+1
    check(sum(v*v for v in pairs.values()) <= 3*3**2, "moment collision count")


def solve(rows):
    a = [[F(x) for x in row] for row in rows]
    n = len(a)
    for i in range(n):
        pos = next((j for j in range(i,n) if a[j][i]), None)
        if pos is None:
            raise ArithmeticError("singular linear system")
        a[i],a[pos] = a[pos],a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]


def hamming_solution(k,q,D):
    # Coefficients of P computed directly from the binomial theorem.
    z = F(-1,q-1)
    def poly(t,d):
        return sum(comb(t,d-j)*comb(k-t,j)*z**j for j in range(d+1))
    a = solve([[poly(i-1,d) for d in D]+[-1] for i in D])
    check(min(a)>0, "positive coefficients")
    values = [1+sum(x*poly(t,d) for x,d in zip(a,D)) for t in range(k+1)]
    check(all(v == 0 if i+1 in D else v > 0 for i,v in enumerate(values)),
          ("spectral zeros and signs",k,D))
    h = len(D)
    check(values[-1] <= 2*(h+1)**(k+1)*(q-1)**h, "multinomial bound")
    return values[-1]


def check_hamming():
    for k in range(2,10):
        q = 64*k**4+1
        for mask in range(1,1<<k):
            if mask & (mask << 1):
                continue
            D = [i+1 for i in range(k) if mask >> i & 1]
            dual = [k+1-i for i in reversed(D)]
            check(hamming_solution(k,q,D) == hamming_solution(k,q,dual),
                  ("reciprocal theta values",k,D))
    for p, characteristic in [(p, p) for p in (2,3,5,7,11,13,17,19)] + [
            (4,2), (8,2), (16,2), (9,3), (27,3), (25,5)]:
        k = p*p-1
        check(all(comb(k-d,p-1)%characteristic == int(d%p == 0) for d in range(k+1)),
              ("full agreement polynomial",p,characteristic))
    for p in (3,5):
        k = p*p-1
        q = 64*k**4+1
        dists = list(range(p,k+1,p))
        S = hamming_solution(k,q,dists)
        check(q**k > S*comb(k,p-1)*q**(p-1), "partial word separation")
    # A finite squarefree CRT instance. Its vertex set need never be stored.
    k = 8
    q0 = 64*k**4+1
    primes = []
    for number in range(q0,q0+1000,2):
        if all(number % b for b in range(3,1+isqrt(number),2)):
            primes.append(number)
            if len(primes) == k:
                break
    check(primes == [262147,262151,262153,262187,262193,262217,262231,262237],
          "CRT example primes")
    q = primes[0]
    R = sum(x*y for x,y in combinations(primes,2))
    check(R == 1924813344800 and q**k > R*2*3**(k+1)*(q-1)**2, "CRT Schrijver gap")
    print(f"  CRT alphabets {primes}, rank bound {R}")
    # Unit column extension and adjacency on a toy p=3 partial-word system.
    parts = [(i,j,a,b) for i,j in combinations(range(8),2) for a,b in product(range(2),repeat=2)]
    vectors = [sum(1<<l for l,(i,j,a,b) in enumerate(parts) if v[i]==a and v[j]==b)
               for v in product(range(2),repeat=8)]
    check(all(v.bit_count() == 28 and v.bit_count()%3==1 for v in vectors)
          and all((v&w).bit_count()%3 == int((i^j).bit_count()%3 == 0)
                  for i,v in enumerate(vectors) for j,w in enumerate(vectors)),
          "partial specifications on binary words")
    check(len(parts)==112 and all(any(v>>j&1 for v in vectors) for j in range(len(parts))),
          "partial neighbors")


def circ(a, b, p):
    return min((a-b) % p, (b-a) % p)


def interval_masks(p,q,d):
    count = (p*d+q-1)//q
    copies = [a for a in range(p) for _ in range((a+1)*count//p-a*count//p)]
    sets = []
    for i in range(p):
        selected = [j for j,a in enumerate(copies) if (i-a)%p<q][:d]
        sets.append(sum(1<<j for j in selected))
    return sets


def check_circular_products():
    for p in range(5,33):
        for q in range(2,(p+1)//2):
            if gcd(p,q)!=1:
                continue
            for d in range(1,2*q+1):
                masks = interval_masks(p,q,d)
                check(all(x.bit_count() == d for x in masks) and
                      all(not masks[i]&masks[j] for i,j in combinations(range(p),2)
                          if circ(i,j,p)>=q), ("fold cover",p,q,d))
                check(rank2(1<<j for x in masks for j in range((p*d+q-1)//q) if (x>>j)&1)
                      == (p*d+q-1)//q, "cover uses all colors")
            base = interval_masks(p,q,q)
            all_bits = (1<<p)-1
            for i in range(p):
                bad = 0
                for j in range(p):
                    if circ(i,j,p)>=q:
                        bad |= base[j]
                check(bad == all_bits ^ base[i], "incompatible slice kernel")
            check(solve([[int((i-j)%p < q) for j in range(p)] + [1]
                         for i in range(p)]) == [F(1,q)]*p, "incidence inverse")
    for p in range(5,32,2):
        k = p//2
        check(all((circ(i,j,p)==1)==(circ(k*i,k*j,p)==k)
                  for i,j in combinations(range(p),2)), "complement relabeling")
        check(22**2 * (k+1) < 2*(7*p)**2, "odd cycle rank barrier")
    code = [(i,2*i%5) for i in range(5)]
    check(all(any(circ(a,b,5)==2 for a,b in zip(u,v)) for u,v in combinations(code,2)),
          "pentagon")
    for factors in [((5,2),(11,5)), ((7,3),(7,3)), ((7,2),(7,3)), ((5,2),)*3]:
        P = prod(p for p,q in factors)
        Q = prod(q for p,q in factors)
        vertices = list(product(*(range(p) for p,q in factors)))
        masks = []
        for v in vertices:
            mask = sum(1<<i for i,a in enumerate(vertices)
                       if all((x-y)%p<q for x,y,(p,q) in zip(v,a,factors)))
            masks.append(mask)
        check(all(m.bit_count()==Q for m in masks), "box block size")
        check(rank2(1<<j for m in masks for j in range(P) if m>>j&1) == P, "box fit rank")
        for i,v in enumerate(vertices):
            for j,w in enumerate(vertices):
                predicted = prod(max(0,q-circ(x,y,p)) for x,y,(p,q) in zip(v,w,factors))
                check((masks[i]&masks[j]).bit_count()==predicted,
                      "intersection and forced rank")
        check(solve([[int(mask>>j&1) for j in range(P)]+[1] for mask in masks])
              == [F(1,Q)]*P, "product incidence system")


def main():
    check(resource.getrlimit(resource.RLIMIT_AS) == (limit,limit)
          and limit < 300_000_000, "address space limit")
    failures = 0
    for test in (check_codes, check_theta, check_circulants, check_hamming,
                 check_circular_products):
        start = checks
        try:
            test()
        except Exception as exc:
            failures += 1
            print(f"FAIL {test.__name__} {exc!r}")
        else:
            print(f"PASS {test.__name__} ({checks-start} checks)")
    print(f"{checks} checks, {failures} failures. Address space limit {limit} bytes.")
    print("Peak RSS (Linux, KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())

