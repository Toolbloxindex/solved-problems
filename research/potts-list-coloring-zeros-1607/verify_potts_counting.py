#!/usr/bin/env python3
"""Exact scalar certificates and graph tests for POTTS_COUNTING_RESULTS.md."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product

checks = 0


def require(ok, label):
    global checks
    checks += 1
    if not ok:
        raise ArithmeticError(str(label))


ONE = F(1)
T = F(54, 100)
B = F(176, 1000)
H0 = F(21, 50)
GAP = F(1, 500)
GENERAL = (4, 6, 7, 9, 11, 12)
TRIANGLE = (4, 6, 7, 9, 10, 11)


def exp_sum(x, n):
    """Taylor polynomial for exp(-x)."""
    t = ONE
    for j in range(n, 0, -1):
        t = 1 - F(t*x, j)
    return t


def lower(x):
    return exp_sum(x, 11)


def upper(x):
    return exp_sum(x, 10)


def width(gap, degree):
    return F(gap**2, 4000**2 * degree)


def general_envelope():
    # r*(F0 + 2*(1-r)*D), 0 <= r <= 1, 0 <= a <= 1/2.
    third = F(1, 3)
    require(third*lower(third) + 2*third*lower(2*third)
            > 2*(upper(third)-lower(2*third)), 'right interval')
    target = lower(F(1, 2))
    for j in range(100):
        a, b = F(j, 300), F(j+1, 300)
        f = b*upper(b)+(1-b)*upper(1-b)
        c = 2*(upper(a)-lower(1-a))
        require(c > 0, 'concave quadratic')
        r = min(ONE, F(f+c, 2*c))
        require(r*(f+(1-r)*c) < target, ('left interval', j))
    print('general q > Delta + (Delta-1)/sqrt(e), gap = 1 - (Delta-1)/((q-Delta)*sqrt(e)), delta = gap^2/(16000000*Delta)')
    for h, gap in [(F(607, 1000), F(1, 2000)),
                   (F(606531, 1000000), F(1, 2000000))]:
        require(upper(F(1, 2)) <= h*(1-gap), 'rational slope')
        print('general q >= Delta +', h, '*(Delta-1), delta =',
              width(gap, 1), '/ Delta')
    require(upper(1-T-F(1, 8)) < T+B, 'entropy tangent')
    require(lower(ONE)*(1+T) > T, '1/(e-1) > T')


def split(interval):
    a, b = interval
    mid = F(a+b, 2)
    return (a, mid), (mid, b)


def numerator_bound(x, m):
    """Concave numerator on [0,x/2]. Use a supporting line at a dyadic point."""
    lo, hi = F(0), F(x, 2)
    # Search only chooses the point. No decisions here enter the proof.
    for _ in range(7):
        a = F(lo+hi, 2)
        if (1-a-m)*exp_sum(a, 4) > (1-x+a+m)*exp_sum(x-a, 4):
            lo = a
        else:
            hi = a
    a = F(lo+hi, 2)
    b = x-a
    l, u = lower(a), upper(a)
    v, w = lower(b), upper(b)
    value = (a+m)*u+(b-m)*(w if b >= m else v)
    low_der = (1-a-m)*(l if 1 >= a+m else u) - (1-b+m)*w
    top_der = (1-a-m)*(u if 1 >= a+m else l) - (1-b+m)*v
    return value + max(-low_der*a, top_der*(F(x, 2)-a))


def triangle_envelope():
    # x = k/d, r = 1/d. d >= 8. h is the lower bound on H/d.
    stack = [((F(0), ONE), (F(0), F(1, 8)), 0)]
    leaves = 0
    while stack:
        xi, ri, depth = stack.pop()
        xl, xu = xi
        rl, ru = ri
        h = H0+(1+H0)*rl
        c = 1+F(ru, 2*H0*(1+ru))
        z = max(h, (h+xl)*lower(F(c*xl, h+xl)))
        m = T-F(T*h-B*xu, z)
        require(z > ru and 0 <= m <= T, 'triangle domain')
        if numerator_bound(xu, m) <= (1-GAP)*(z-ru):
            leaves += 1
            continue
        require(depth < 36, ('triangle refinement', xi, ri))
        if xu-xl > 2*(ru-rl):
            stack.extend((j, ri, depth+1) for j in split(xi))
        else:
            stack.extend((xi, j, depth+1) for j in split(ri))
    require(leaves > 0, 'triangle cover')
    print('triangle-free q >= 71*Delta/50, Delta >= 9, delta =',
          width(GAP, 1), '/ Delta, boxes', leaves)


def z_floor(H, k):
    """Lower bound on max(H, (H+k)*(1-1/H)^(H*k/(H+k)))."""
    n = H+k
    scale = 100000
    lo, hi = 0, n*scale
    rhs = F(n*scale)**n * F(H-1, H)**(H*k)
    while hi-lo > 1:
        j = (lo+hi)//2
        if j**n <= rhs:
            lo = j
        else:
            hi = j
    require(lo**n <= rhs, 'triangle denominator')
    return max(F(H), F(lo, scale))


@lru_cache(maxsize=8192)
def availability(a, d):
    return (1-F(a, d))**d


def fixed(d, q, triangle):
    H = q-d
    require(H >= 2 and 5*H >= 2*d, 'local slack')
    leaves = 0
    for k in (range(1, d+1) if triangle else (d,)):
        x = F(k, d)
        floor = z_floor(H, k) if triangle else F(H)
        unit = (F(0), ONE)
        stack = [(unit, unit, unit, 0)]
        while stack:
            ai, bi, ri, depth = stack.pop()
            al, au = ai
            bl, bu = bi
            if al > bu:
                continue
            bl = max(al, bl)
            au = min(au, bu)
            rl, ru = F(ri[0], floor), F(ri[1], floor)
            m = 2*(1-H*rl)
            if triangle:
                require(T*H >= B*k, 'tangent slope')
                m = min(m, T-(T*H-B*k)*rl)
            s = min(x, au+m)
            c = min(x, au+bu)
            p, t = ru*availability(al, d), ru*availability(bl, d)
            require(0 <= t <= p <= F(1, 2) and s >= 0, 'fixed domain')
            val = d*(s*F(p, 1-p)+max(0, c-s)*F(t, 1-t))
            if val <= 1-GAP:
                leaves += 1
                continue
            require(depth < 45, ('fixed refinement', d, q, ai, bi, ri))
            dims = [ai, bi, ri]
            j = max(range(3), key=lambda i: dims[i][1]-dims[i][0])
            for half in split(dims[j]):
                sub = dims.copy()
                sub[j] = half
                stack.append((*sub, depth+1))
    require(leaves > 0, 'fixed cover')
    print('triangle-free' if triangle else 'general', 'Delta =', d+1,
          'q >=', q, 'delta =', width(GAP, d+1), 'boxes', leaves)


def certificates():
    general_envelope()
    triangle_envelope()
    for delta, q in enumerate(GENERAL, 3):
        fixed(delta-1, q, False)
        tq = TRIANGLE[delta-3]
        if tq < q:
            fixed(delta-1, tq, True)
        require(tq <= (71*delta+49)//50, 'triangle small degrees')
        require(q <= (1607*delta+999)//1000, 'general small degrees')


def fk_polynomial(n, edges, q):
    """Expand over all edge sets in powers of (w-1), then shift to w."""
    m = len(edges)
    coeff = [0]*(m+1)
    for mask in range(1 << m):
        comp = list(range(n))
        for j, (u, v) in enumerate(edges):
            if (mask >> j) & 1:
                a, b = comp[u], comp[v]
                if a != b:
                    comp = [a if c == b else c for c in comp]
        coeff[mask.bit_count()] += q**len(set(comp))
    out = [coeff[-1]]
    for a in reversed(coeff[:-1]):
        out = [a-out[0]] + [x-y for x, y in zip(out, out[1:])] + [out[-1]]
    return out


def by_partitions(n, edges, q):
    """Enumerate equality patterns, weighting by the falling factorial."""
    prior = [[] for _ in range(n)]
    for u, v in edges:
        prior[max(u, v)].append(min(u, v))
    coeff = [0]*(len(edges)+1)
    colors = [0]*n

    def visit(i, used, mono, ways):
        if i == n:
            coeff[mono] += ways
            return
        for c in range(min(q, used+1)):
            colors[i] = c
            visit(i+1, max(used, c+1), mono+sum(colors[j] == c for j in prior[i]),
                  ways*(q-used) if c == used else ways)
    visit(0, 0, 0, 1)
    return coeff


def evaluate(coeff, value):
    out = 0
    for a in reversed(coeff):
        out = out*value+a
    return out


def recursion_test(n, edges, mode, lists=False):
    """Exact common denominator enumeration, with vertex 0 deleted."""
    den = 5
    colors = [tuple(range(4)) for i in range(n)]
    pins = []
    if lists:
        colors = [(0, 1, 2, 3+i % 3) for i in range(n)]
        pins = [(0, 1, mode), (2, 0, den-mode)]
    weights = [(u, v, mode if mode <= den else (3*j+2) % (den+1))
               for j, (u, v) in enumerate(edges)]
    rest = [(u, v, w) for u, v, w in weights if u and v]
    nb = [(u+v, w) for u, v, w in weights if u*v == 0]
    k = len(nb)
    names = tuple(range(7))  # includes the neutral label
    root = colors[0]
    alpha = {c: ONE if c in root else F(0) for c in names}
    for v, c, w in pins:
        if v == 0:
            alpha[c] *= F(w, den)
    base = 0
    held = [0]*len(names)
    marg = [[0]*len(names) for _ in nb]
    avoided = [[0]*len(names) for _ in nb]
    switches = [[0]*len(names) for _ in nb]
    mixed = [0]*(k+1)
    a, b = 0, 1
    for sub in product(*colors[1:]):
        sig = (-1,)+sub
        count = 1
        for u, v, w in rest:
            count *= w if sig[u] == sig[v] else den
        for v, c, w in pins:
            if v:
                count *= w if sig[v] == c else den
        if not count:
            continue
        base += count
        avoid = [1]*len(names)
        for j, (u, w) in enumerate(nb):
            c = sig[u]
            marg[j][c] += count
            avoided[j][c] += count*avoid[c]
            avoid[c] *= w
            for other in names:
                if c != other:
                    avoid[other] *= den
        for c in names:
            held[c] += count*avoid[c]
        for j in range(k+1):
            t = count
            for i, (u, w) in enumerate(nb):
                if i != j:
                    t *= w if sig[u] == (a if i < j else b) else den
            if j < k:
                u, w = nb[j]
                switches[j][sig[u]] += t
                t *= w if sig[u] == b else den
            mixed[j] += t
    require(base > 0, 'real base')
    z = sum(alpha[c]*F(held[c], base*den**k) for c in names)
    loss = F(0)
    ratio = ONE
    for j, (u, w) in enumerate(nb):
        direct = F(0)
        for c in names:
            if marg[j][c]:
                cond = F(avoided[j][c], marg[j][c]*den**j)
                require(0 <= cond <= 1, 'conditional avoidance')
                direct += F(marg[j][c], base)*alpha[c]*cond
        loss += (1-F(w, den))*direct
        row = switches[j]
        f = [den*sum(row)-(den-w)*row[c] for c in (a, b)]
        require((mixed[j+1], mixed[j]) == tuple(f), 'single pin exchange')
        ratio *= F(*f)
    require(z == sum(alpha.values())-loss, 'first match expansion')
    require(ratio == F(held[a], held[b]), 'pair telescoping')
    require(z >= 4-k-sum(v == 0 for v, _, _ in pins), 'union lower bound')
    return z*base*den**k


def graph_checks():
    graphs = [('K4', 4, list(combinations(range(4), 2))),
              ('K3,3', 6, list(product(range(3), range(3, 6)))),
              ('Petersen', 10, [(i, (i+1) % 5) for i in range(5)]
               + [(5+i, 5+(i+2) % 5) for i in range(5)]
               + [(i, i+5) for i in range(5)])]
    for n in (4, 5):
        graphs.append(('C'+str(n), n, [(i, (i+1) % n) for i in range(n)]))
    radius = F(1, 65536)
    for name, n, edges in graphs:
        poly = fk_polynomial(n, edges, 4)
        require(poly == by_partitions(n, edges, 4), 'independent expansion')
        require(poly[0] > 0 and sum(poly) == 4**n and min(poly) >= 0, 'endpoints')
        require(evaluate(poly, 1+radius)-sum(poly) < poly[0], 'complex tube')
        modes = (2,) if name == 'Petersen' else (0, 2, 5, 6)
        for mode in modes:
            val = recursion_test(n, edges, mode)
            if mode <= 5:
                require(val == evaluate(poly, F(mode, 5))*5**len(edges),
                        'normalized partition')
        if name == 'C4':
            for mode in (0, 2, 5):
                recursion_test(n, edges, mode, True)
        print(name, 'P(4) =', poly[0], 'sample tube =', radius)


def peak_rss():
    # Linux VmHWM excludes any high water mark inherited across exec.
    try:
        with open('/proc/self/status', encoding='ascii') as status:
            for line in status:
                if line.startswith('VmHWM:'):
                    return int(line.split()[1])
    except OSError:
        pass
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss


def perturbation_checks():
    # Dimensionless upper bounds in Section 4. All divisions have a rational operand.
    s = F(1, 4000)
    require(F(1, 1-s) <= 2 and F(1, 2*(1-s)) <= 1, 'exp tails')
    require(1-2*s > 0 and 1-3*s > 0, 'normalizers')
    require(F(5+3+2*(1+3*s), 1-2*s) <= 11, 'one color')
    require(F(3+3+2*(1+3*s), 1-2*s) <= 10, 'all colors')
    require(1+14*s <= 2 and 2*s <= F(1, 2), 'pin factor')
    require(24+8 <= 40 and 40*F(5, 2) <= 100, 'log remainder')
    require(10 + 1 + 2*(1+10*s) + 2*(1+2*s)**2 <= 20 and 20+100 <= 125,
            'conditional product')
    require(3 + 2 + 125*F(5, 2) < 400, 'mean error')
    require(200+500*5 < 4000, 'induction slack')


if __name__ == '__main__':
    perturbation_checks()
    certificates()
    graph_checks()
    print('checks =', checks, ' failures = 0  peak RSS (KiB) =', peak_rss())
