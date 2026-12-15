#!/usr/bin/env python3
"""Rational certificates for short directed cycles. Standard Python 3 on Linux."""
import resource

# A hard cap on virtual memory also bounds resident memory. Respect tighter caps.
_CAP = 220_000_000
_old = resource.getrlimit(resource.RLIMIT_AS)
_CAP = min([_CAP] + [v for v in _old if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (_CAP, _CAP))

from fractions import Fraction as Q
from math import ceil, floor, lcm
import sys


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


# Numerators over 10^6 for the thresholds and over 10^3 for mixing weights.
SMALL = {
    6: (191940, (857,)),
    7: (164815, (880, 1000)),
    8: (144775, (898, 658)),
    9: (127322, (910, 671, 896)),
    10: (114941, (920, 682, 587)),
    11: (104127, (928, 689, 598, 838)),
    12: (95600, (935, 696, 606, 557)),
    13: (87729, (940, 700, 612, 565, 801)),
    14: (81567, (944, 705, 618, 572, 539)),
    15: (75901, (948, 708, 622, 577, 546, 778)),
    16: (71215, (952, 711, 625, 581, 551, 529)),
    17: (66775, (954, 714, 628, 585, 556, 534, 761)),
    18: (63108, (957, 716, 631, 588, 559, 539, 522)),
    19: (59651, (959, 718, 633, 590, 562, 543, 526, 749)),
}
PRIOR = {4: 28688, 5: 24647, 6: 21851, 7: 19732, 8: 18068}
GRID = 10**9
CUT = 64
GLOBAL = Q(5791, 5000)
TAIL = Q(1136, 1000)
BASE = Q(1122, 1000)
ROOTS = {4: (28282386330879, (-2, 8, -3, -1)),
         5: (23053863573986, (-5, 32, -53, 39, -14, 2))}


def threshold(m):
    if m in ROOTS:
        return Q(ROOTS[m][0]+1, 10**14)
    if m in SMALL:
        return Q(SMALL[m][0], 10**6)
    if m < 40:
        return Q(1149, 1000*m)
    if m < CUT:
        return Q(1130, 1000*m)
    return BASE/m


def root_certificate(m):
    left, coeff = ROOTS[m]
    lo, hi = Q(left, 10**14), threshold(m)
    a, b = (Q(282, 1000), Q(283, 1000)) if m == 4 else (Q(23, 100), Q(231, 1000))
    poly = lambda c: sum(v*c**i for i, v in enumerate(coeff))
    check(a < lo < hi < b and poly(lo) < 0 < poly(hi), (m, 'isolation'))
    check(sum(i*v*(a if v > 0 else b)**(i-1)
              for i, v in enumerate(coeff) if i) > 0, (m, 'derivative'))
    # Clear the 1/c term. Interpolation tests the degree <= m identities.
    for j in range(1, m+2):
        c = Q(j, m+2)
        q = 1-c
        if m == 4:
            gap = 2*q*(3+q-1/c) - (1-q*q)*(1/c-3)
        else:
            X = 1+q
            D = 1+2*X-1/c
            gap = q+q*q+(2+q)*(1-q*q)+q*(2+2*q+q*q)*D-X*X
        check(c*gap == poly(c), (m, 'polynomial identity', j))
    if m == 5:
        qlo, qhi = 1-b, 1-a
        check(1+2*(1+qlo)-1/a > 0 and 1+2*(1+qhi)-1/b < 1,
              'five defect range')
        check(2+2*qlo+qlo**2 > 4 and
              8*qlo-qhi*(2+qhi)-2*(1+qhi) > 0, 'five linear term')
    print(f'm={m}   {left}/10^14 < root < {left+1}/10^14')


def find_defect(a, b0, b1, g0, g1):
    """Least D in {0, 1/grid, ..., 1} with a positive quadratic on y>=0."""
    check(a > 0 and b1 > 0 and g1 > 0, 'monotonicity')
    # Clear all denominators once. B and G are affine functions of D.
    rat = (a, b0, b1/GRID, g0, g1/GRID)
    common = lcm(*(r.denominator for r in rat))
    A, B, F, G, H = (r.numerator*(common//r.denominator) for r in rat)

    def works(j):
        return 4*A*(G+H*j) > min(0, B+F*j)**2

    low, high = -1, GRID
    check(works(high), 'no feasible defect')
    while high-low > 1:
        middle = (low+high)//2
        if works(middle):
            high = middle
        else:
            low = middle
    return Q(high, GRID)


def replay(m, s, q, weight, sigma, D):
    """Rebuild the quadratic by advancing each class one radius at a time."""
    i = len(s)-1
    h, k = m//2, (m+1)//2
    x = s[i]
    a, b, f = Q(-1), -2*x, -x*x
    for d in range(i):
        mass = s[i-d]-s[i-d-1]
        # The unassigned mass is mass+y at d=0. Other masses are constant.
        intercept, slope = s[d], Q(0)
        if d == 0:
            constant, rate = D, sigma
        else:
            constant = (1-weight)*D+weight*(1-q*(x-s[i-1]))
            rate = (1-weight)*sigma-weight*q
        for j in range(d+1, k+1):
            intercept = q*intercept+constant
            slope = q*slope+rate
            copies = int(j == h)+int(j == k)
            if copies:
                f += copies*mass*intercept
                b += copies*mass*slope
                if d == 0:
                    b += copies*intercept
                    a += copies*slope
    return a, b, f


def balls(m, c, verbose, direct):
    h, k = m//2, (m+1)//2
    q = 1-c
    powers = [q**j for j in range(k+1)]
    P = [powers[h-d]+powers[k-d] for d in range(h)]
    R = [(2-p)/c for p in P]
    E = R[0]
    s = [Q(0), Q(1), 1+q]
    weights = SMALL[m][1] if m in SMALL else (0,)*(k-2)
    check(len(weights) == k-2, (m, 'weights'))
    for i in range(2, k):
        X, t = s[i], s[i-1]
        u = X-t
        w = Q(weights[i-2], 1000)
        sigma = 2 if i == k-1 and h < k else 1
        check(0 <= w <= 1 and 0 < u <= 1, (m, i, 'ranges'))
        masses = [s[i-d]-s[i-d-1] for d in range(1, i)]
        check(min(masses) > 0 and sum(masses) == t, (m, i, 'tiers'))
        C = sum(n*P[d]*s[d] for d, n in enumerate(masses, 1))
        J = sum(n*R[d] for d, n in enumerate(masses, 1))
        a = E*sigma-1
        b0 = J*((1-w)*sigma-w*q)+E*u*sigma-2*X
        g0 = C+J*w*(1-q*u)-X*X
        g1 = (1-w)*J+E*u
        D = find_defect(a, b0, E, g0, g1)
        Z = X+1-D
        check(X < Z <= X+1, (m, i, 'growth', Z))
        # Reconstruct the polynomial from the unexpanded inequality separately.
        def excess(y):
            delta = D+sigma*y
            inner = (1-w)*delta+w*(1-q*(u+y))
            return C+J*inner+(u+y)*E*delta-(X+y)**2
        g = excess(0)
        b = (excess(1)-excess(-1))/2
        check(a == excess(1)-g-b and b == b0+E*D and g == g0+g1*D,
              (m, i, 'expansion'))
        check(a > 0 and 4*a*g > min(0, b)**2, (m, i, 'half-line'))
        if direct:
            check(replay(m, s, q, w, sigma, D) == (a, b, g), (m, i, 'replay'))
        s.append(Z)
        if verbose:
            print(f'  i={i}  sigma={sigma}  w={w}  D={D}  Z={Z}')
    check(c*(s[h]+s[k]) > 1, (m, 'pair count', c*(s[h]+s[k])-1))
    if verbose or m <= 19:
        print(f'm={m:<3} c={c}   scaled excess = {c*(s[h]+s[k])-1}')
    return k-2


def main():
    stages = 0
    crossing = 73/(GLOBAL-1)
    check(crossing == Q(365000, 791) and 461 < crossing < 462, 'unrounded crossing')
    x = Q(4609, 10)
    check(ceil(GLOBAL*x) == 534 > x+73, 'rounding example')
    check((TAIL-1)*461+1 < 72 and 40 < 73, 'strict improvement for x < 461')
    for j in range(1, 462):
        # A single integer ceiling can change the comparison at either endpoint.
        for z in (Q(j), Q(j)+Q(9, 10), (j+72)/GLOBAL, (j+73)/GLOBAL):
            check((ceil(GLOBAL*z) < z+73) == (GLOBAL*z <= ceil(z)+72),
                  'real bound comparison')
            check((ceil(GLOBAL*z) < floor(z)+73) == (GLOBAL*z <= floor(z)+72),
                  'integer bound comparison')
    check(GLOBAL > 1 and 3-GLOBAL/6 > 3/GLOBAL, 'small girths')
    for m in range(4, 2*CUT):
        c = threshold(m)
        check(1 < m*c <= GLOBAL, (m, 'normalized constant'))
        if m >= 9:
            check(m*c <= Q(23, 20), (m, 'secondary bound'))
        if m >= 40:
            check(m*c <= TAIL, (m, 'large cutoff bound'))
        h = m//2
        check((1-c)**h+(1-c)**(m-h) > 1, (m, 'whole graph comparison'))
        if m in PRIOR:
            check(c < Q(PRIOR[m], 100000), (m, 'prior bound'))
        if m in ROOTS:
            root_certificate(m)
        else:
            stages += balls(m, c, '--verbose' in sys.argv, '--replay' in sys.argv)
    if '--replay' in sys.argv:
        print(f'Direct iteration matched all {stages} quadratics.')
    def fifth(x):
        return (1-x)**2+(1-x)**3-1
    check(fifth(Q(24512233, 10**8)) > 0 > fifth(Q(24512234, 10**8)),
          'comparison for five')
    for m, old, margin, share in [(4, 28688000, 405613, 109),
                                  (5, 24512233, 1458369, 323)]:
        old = Q(old, 10**8)
        change = old-threshold(m)
        check(change > Q(margin, 10**8) and
              change > Q(share, 1000)*(old-Q(1, m)), (m, 'gap closed'))
    check(1-(1-Q(191940, 10**6))**2 > Q(3465, 10000), 'six caveat')
    check(1-(1-Q(144775, 10**6))**2 < Q(28688, 100000), 'eight comparison')
    check(all(threshold(b)*b <= BASE for b in range(CUT, 2*CUT)),
          'power base')
    check(0 < TAIL <= Q(23, 20) < GLOBAL and
          TAIL*(2*CUT-1)/(2*CUT)*(1-TAIL/(4*CUT))-BASE == Q(15793, 128000000),
          'power transfer')
    print(f'Checked m=2..{2*CUT-1}, {stages} quadratic certificates, '
          f'and transfer to m>={2*CUT}.')
    check(resource.getrlimit(resource.RLIMIT_AS)[1] <= _CAP, 'address space cap')
    print('PASS, 0 failures')


if __name__ == '__main__':
    main()
