"""Integer and rational certificates. See PROOF.md for all analytic reductions."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from pathlib import Path
import ast


def check(ok, *info):
    if not ok:
        raise RuntimeError(info)


Q = 10**30


def fix(r):
    return r.numerator * Q // r.denominator


def eneg(y):
    # Input y/Q in [0,16]. Use 18 terms after scaling, then 8 squarings.
    check(0 <= y <= 16*Q, 'exp range', y)
    a = Q
    for i in range(17, 0, -1):
        a = Q - y*a//(256*i*Q)
    for i in range(8):
        a = a*a//Q
    return a


def jm(y, n):
    # Truncated series J(y) = -log(1-y)/y
    t = Q//n
    for i in range(n-1, 0, -1):
        t = Q//i + y*t//Q
    return t


def quadratic(f, a, b=None):
    v = f(a)
    A = (f(a+2)-2*f(a+1)+v)*F(1, 2)
    B = f(a+1)-v-A
    check(v >= 0, 'left', a, v)
    if b is None:
        check(A > 0, 'unbounded')
    else:
        check(f(b) >= 0, 'right', b)
    if A > 0 and B < 0 and (b is None or -B < 2*A*(b-a)):
        check(4*A*v >= B*B, 'interior', a, b)


def loads():
    G, u, h, m = map(F, ('4.57', '2.126', '1.081', '1.164'))
    lam, scale = F(9, 2), F('0.98888')
    k = h*u/G
    dl, dh, D = F('0.21990'), F('0.21991'), F('0.24052')

    def integral(rate, y, stop):
        return sum((-1)**i*(i-1)*y**i*F(1, factorial(i))/(lam*i+rate)
                   for i in range(2, stop+1))

    check(dl < scale*integral(k, lam, 33) < scale*integral(k, lam, 34) < dh)
    check(scale*integral(0, lam, 34) < D)
    check(integral(0, F(3, 2), 34) < F('0.068'))
    err = 10**10
    el = eneg(fix(lam))
    check(el+err < fix(1-scale))
    check(fix(scale)*(Q-11*(el-err)//2)//Q < fix(F('0.93')))
    check(scale*(1-(1+lam)*F(el+err, Q)) > (k+F(7, 2))*dh)
    check(F(eneg(fix(F('0.63')))+err, Q) <= 1-5*k*F('0.18'))
    t0, t1 = F('0.536'), F('1.62')
    a = G-u-G/u
    R = m*(D-dl)

    def ind(t, x):
        return (2*(a-R)*t-t*t+G*max(t-1, 0)**2
                + G*x*(2*min(t, 1)*t/u-t*t/u**2))

    # Polynomials are evaluated beyond their domain only after freezing branches.
    check(2*(a-R) >= t0)
    for x in [0, 1]:
        quadratic(lambda t: ind(t, x), t1)

    for lo, hi, X, b, loss in [
            ('0.536', '0.64', '0.06', '0.24', '0.11'),
            ('0.64', '0.84', '0.12', '0.33', '0.16'),
            ('0.84', '1.62', '0.18', '0.46', '0.22')]:
        lo, hi, X, b, loss = map(F, (lo, hi, X, b, loss))
        n = 40000
        # Uniform A and diagonal H bounds for this mass cell.
        for j in range(1, int(n*X)+1):
            left, right = (j-1)*Q//n, j*Q//n
            v = (9*eneg(9*right//2))//2 - err
            arg = v*jm(left*v//Q, 16)//Q
            top = eneg(arg)+err
            check(Q-top-err-9*right*(el+err)//(2*Q) >=
                  fix(scale*(1-b*F(j-1, n)))+1, 'A', X, j)
            y = (Q-left)*9*(eneg(9*left//2)+err)//(2*Q)
            low = Q-(Q+y)*(eneg((Q-right)*arg//Q)+err)//Q-err
            check(2*(fix(loss)-fix(F('0.068'))) >= Q-11*(el-err)//2-low,
                  'H', X, j)
        cuts = sorted({lo, hi} | {t for t in (1, h, m) if lo < t < hi})
        for l, r in zip(cuts, cuts[1:]):
            for x in (X, 1):
                def independent(t):
                    return (2*(a-R)*t-t*t+(G*(t-1)**2 if l >= 1 else 0)
                            + G*x*(2*(1 if l >= 1 else t)*t/u-t*t/u**2))
                quadratic(independent, l, r)
            # At the switch the machine takes a fresh clock but its left
            # price can still be the lower, correlated price.
            for reserve in (0, R):
                def switch(t):
                    cap = m if l >= m else t
                    z = (t-k*(1-b*X)*cap*dh+5*k*reserve)/u
                    return (2*(a-reserve)*t-t*t+(G*(t-1)**2 if l >= 1 else 0)
                            + G*X*(2*(1 if l >= 1 else t)*z-t*t/u**2))
                quadratic(switch, l, r)
            for x, side in product((0, X), (0, 1)):
                def correlated(t):
                    z = (t+k*m*dh)/u if side else t*(1-k*dh)/u
                    w = t/u if side else z
                    cap = m if l >= m else t
                    return (2*a*t-t*t+(G*(t-1)**2 if l >= 1 else 0)
                            +2*h*dl*cap-2*(0 if l >= h else h-t)*m*dh
                            +x*(G*(2*(1 if l >= 1 else t)*w-z*z)
                                -2*t*m*(loss+k*dh/2)
                                -2*h*(F('0.465')+b*dl)*cap))
                quadratic(correlated, l, r)
    check(G < F('4.69') and k*dh < 1)
    print('Squared loads <=', G)


def twice_atanh(t):
    r = t*t//Q
    s = 0
    for j in range(61, 0, -2):
        s = 2*Q//j + s*r//Q
    return s*t//Q


LOG2 = twice_atanh(Q//3)


def neglog(t):
    check(0 < t <= Q, 'log range')
    s = 0
    while 2*t < Q:
        t *= 2
        s += LOG2
    return s + twice_atanh((Q-t)*Q//(Q+t))


def polyval(c, x):
    s = 0
    for a in reversed(c):
        s = a+s*x//Q
    return s


def display():
    lam = F('4.56')
    b = F(eneg(fix(lam)), Q)
    q = 1+lam+b
    coeff = [lam*(-lam)**j/factorial(j)/(q+lam*j) for j in range(57)]
    check(lam**57/factorial(57) < F(1, 10**35))
    g = 1-1/(1+b+q*sum(coeff))
    c = [fix((1-g)*a) for a in coeff]
    c[0] += fix((b+lam*g)/q)
    rho = (1-(1-b)*g)/(1+b)
    target = F(55630187, 100000000)
    check(rho > target+F(1, 10**18) and target > F('0.5563'))
    n, m = 400, 1600
    values = [polyval(c, Q*i//m) for i in range(m+1)]
    # Allow for x interpolation, z interpolation, left strip and all roundoff.
    check(F(31250, 4*n*n)+F(1000000, 8*m*m)+F(6250, 10**6)
          + F(1, 10000) < F('0.11'))
    for i in range(n+1):
        x = i*Q//n if i else Q//10**6
        v = eneg(x*114//25)
        p = Q-v
        e = x*fix(b)//Q
        integral = 0
        power = Q
        for j, a in enumerate(c):
            power = power*v//Q
            integral += a*(Q-power)//((j+1)*Q)
        prev = 0
        total = 0
        low = 10*Q
        for j in range(m+1):
            t = v*j//m
            win = eneg(neglog(Q-p*j//m)*(Q-x)//x)
            val = (v-e)*polyval(c, t)//Q+(Q-win)*integral//Q
            res = (e+p*win//Q-values[j]+(Q-x)*val//Q)*Q*Q//(x*x)
            if j:
                low = min(low, prev, res)
                total += low
            prev = res
        check(total*100 > 11*m*Q, 'display', i)
    print('Display Ads and unit weights >=', target)


# Bernstein coefficients in units of one billionth.
TABLE = (
    (674663955, 594578392, 558139813, 523809165, 506601004, 499362373, 485652305, 475030516, 466936184),
    (725898023, 633831980, 591834467, 552556178, 532479022, 524447568, 508470104, 496358382, 487029978),
    (779829977, 673954027, 625656886, 580486855, 557398126, 548161952, 529787872, 515859388, 505131724),
    (836712610, 714966610, 659267379, 608519928, 579314810, 572458362, 547551197, 533891379, 521880602),
    (893938806, 761348084, 685376813, 639256547, 601616859, 596118626, 564223299, 551214753, 536832375),
    (954450344, 800532235, 726134343, 659287658, 627581981, 608894050, 585621495, 567506846, 551404037),
    (1040335740, 849068196, 804514827, 672554249, 672552749, 628779335, 608714779, 585236968, 565952310),
    (1149475602, 912717079, 851905284, 726838388, 691453923, 671165269, 623541165, 604327618, 578561941),
    (1281552047, 972248427, 947451865, 784362049, 734844592, 705942216, 637939952, 629963650, 592540939),
    (1441803781, 1076158096, 1012363862, 835359109, 830900745, 753217159, 664748317, 657033769, 604722262),
    (1536735329, 1134362246, 1064929291, 902119775, 863988853, 844332924, 757059074, 750860869, 716180227),
    (538171092, 534915684, 534914684, 534913684, 516926531, 502451270, 496583476, 488735889, 483300692),
    (586244546, 537197685, 537196685, 537195685, 511408580, 502598645, 487664754, 486929760, 475084288),
    (644868950, 521692686, 521691686, 521690686, 514849656, 496379307, 496378307, 482406969, 474710092),
    (641707293, 560250234, 545154703, 512515288, 498870086, 485159189, 485158189, 469732666, 462063558),
    (638093887, 616275208, 503727090, 490385194, 490384194, 479389729, 464008832, 449787079, 439383908),
    (657202925, 625419585, 554099749, 516870059, 506743956, 506742956, 485580860, 471360907, 460314881),
    (655499039, 631674644, 631673644, 505881736, 505880736, 474310901, 457860211, 444410853, 434015836),
    (658773548, 658772548, 600001475, 504374315, 504373315, 463798006, 454236736, 435945533, 428170256),
    (657026612, 651492828, 601901704, 488834040, 488833040, 457850880, 442114638, 429091364, 419024452),
    (659863433, 657630208, 530043740, 469459243, 460544515, 425503484, 425502484, 410075389, 400779791),
    (662342535, 662341535, 559151927, 484667919, 484666919, 445357060, 430422037, 418027628, 408099379),
    (900000000, 629781099, 626462088, 503349405, 503348405, 468296800, 439952585, 439951585, 415105047),
)
KNOTS = [0, 50, 100, 150, 200, 250, 320, 400, 500, 625, 750]


def root(n, k):
    lo, hi = 0, 1 << ((n.bit_length()+k-1)//k)
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**k <= n:
            lo = m
        else:
            hi = m
    return lo


def transform(c):
    power = []
    for j in range(9):
        val = c[0]*comb(8, j)
        check(max(abs(u) for u in c)*comb(8, j) <= (2, 4, 10, 24, 50, 70, 200, 200, 200)[j]*Q)
        power.append(val)
        c = [b-a for a, b in zip(c, c[1:])]
    return power


def aw_shape():
    C = [[a*(Q//10**9) for a in row] for row in TABLE]
    target = F(53164, 100000)
    check(F(sum(C[0]), 9*Q) >= target > F('0.53'))
    F0, F1, h = C[:11], C[11:22], C[22]

    def mono(t):
        check(t[-1] >= 0 and all(a >= b for a, b in zip(t, t[1:])), 'shape')

    mono(h)
    for i, (f, g) in enumerate(zip(F0, F1)):
        mono(g)
        mono([2*a-b for a, b in zip(f, g)])
        if i:
            span = KNOTS[i]-KNOTS[i-1]
            for t in (F0, F1):
                for a, b in zip(t[i-1], t[i]):
                    check(1000*(b-a) <= 2*span*min(a, b), 'load')
    check(all(a <= 2*b for a, b in zip(h, F0[-1])))
    return list(map(transform, C))


def aw_tail():
    n, m = 1000, 512
    z = [root((Q**7*i**10)//m**10, 7) for i in range(m)]
    for i in range(510):
        l, r = Q*i//n, Q*(i+1)//n
        P = sum((Q-l)**j//Q**(j-1) for j in range(1, 5))+Q
        p = Q-(Q-r)**5//Q**4
        U = sum(eneg(neglog(Q-p*t//Q)*(Q-r)//r) for t in z)+m*10**13
        # 1 - (1-r)^(3/2) is concave.
        check(P*U*r <= m*Q*Q*(Q-1-root((Q-r)**3//Q, 2)), 'tail', i)


def qsteps(n):
    return [0]+[1+root((Q**10*n**3)//i**3, 10)-Q for i in range(1, n)]


def dual(pair, step, err, tag):
    f, g = pair
    n = len(step)
    b = 0
    H = [0]*n
    for i in range(n-1, 0, -1):
        B = max(0, (b+err-min(g[i], g[i+1])+i-1)//i)
        H[i] = min(f[i], f[i+1])-err-b+i*B
        b += B
    check(min(g[:2]) >= err+b, 'second measure', tag)
    H[0] = min(f[:2])-err-b
    total = sum(H)*Q
    run = low = 0
    for i in range(1, n):
        run += i*(H[i-1]-H[i])
        if run < low:
            total += step[i]*(run-low)
            low = run
    check(total >= 0, 'cumulative', tag, total//(n*Q))


def small(C):
    n = 2048
    step = qsteps(n)
    V = [[polyval(c, Q*i//n) for i in range(n+1)] for c in C]
    # Bound z second derivatives by the triangle inequality.
    err = 1000*Q//(8*n*n)+10**17
    for j in range(11):
        for i in {j, min(10, j+1)}:
            tests = []
            for t in (0, 11):
                if j == 10:
                    slope = V[22] if not t else [0]*(n+1)
                else:
                    slope = [(b-a)*1000//(KNOTS[j+1]-KNOTS[j])
                             for a, b in zip(V[t+j], V[t+j+1])]
                base = 2*Q if t else Q+KNOTS[i]*Q//500
                tests.append([(base-3*a+d)//(2 if t else 1)
                              for a, d in zip(V[t+i], slope)])
            dual(tests, step, err, ('small', i, j))
    dual(([2*Q-3*a for a in V[-1]], [Q]*(n+1)), step, err, 'limit')


def aw_grid(C, n, x, independent=False):
    # Every mass node is an exact multiple of 1/Q.
    z = [i*Q//n for i in range(n+1)]
    if independent:
        w = [Q]*(n+1)
        def row(c):
            f = [polyval(c, t) for t in z]
            return f, [-a for a in f], f
    else:
        v = (Q-x)**5//Q**4
        if x:
            P = (Q-v)*Q//x
            d = [eneg(neglog(Q-(Q-v)*t//Q)*(Q-x)//x) for t in z]
        else:
            P = 5*Q
            d = [eneg(5*t) for t in z]
        bx = v*d[-1]//Q
        w = [bx+P*e//Q for e in d]

        def row(c):
            f = [polyval(c, t) for t in z]
            B = [polyval(c, v*t//Q) for t in z] if x else f
            A = sum(a*(Q-v**(i+1)//Q**i)//(i+1) for i, a in enumerate(c))
            U = A*Q//x if x else 5*sum(c)
            W = [(bx*t+u*U)//Q for t, u in zip(B, d)]
            if x:
                L = [((v*r//Q+A-t)*Q)//x-u for r, t, u in zip(B, f, W)]
            else:
                dc = [a*i for i, a in enumerate(c)]
                L = [U-5*(r+polyval(dc, t))-u for t, r, u in zip(z, f, W)]
            return f, L, W

    out = []
    for i, s in enumerate(KNOTS):
        f, L, W = row(C[i])
        g, R, H = row(C[11+i])
        for j in (2, 3, 4):
            t = j*Q//4
            J = Q-j*x//4
            T = J*(4-j)//4-(x//16 if j == 3 else 0)
            s0 = s*Q//1000+t
            cost0 = [(s0*a+J*b-t*c+T*d)//Q for a, b, c, d in zip(w, L, f, H)]
            cost1 = [(Q*a+J*b-t*c)//(2*Q) for a, b, c in zip(w, R, g)]
            out.append((cost0, cost1))
    f, L, W = row(C[-1])
    out.append(([a+(Q-x)*b//Q-c for a, b, c in zip(w, L, f)], [Q]*(n+1)))
    return out


def interior(p, q, r, s):
    return [[(-5*a+18*b-9*c+2*d)//6 for a, b, c, d in zip(*seq)]
            for seq in zip(p, q, r, s)]


def large(C):
    n = 1024
    step = qsteps(n)
    for x in (Q//2, Q):
        for j, pair in enumerate(aw_grid(C, n, x, True)):
            dual(pair, step, 1000*Q//(8*n*n)+10**17, ('independent', x, j))
    start = 0
    for finish, count, n in [(18, 4, 2048), (63, 6, 1024), (153, 10, 640),
                             (297, 12, 448), (507, 14, 352)]:
        span = (finish-start)*Q//1000
        check(span % (3*count) == 0)
        h = span//(3*count)
        step = qsteps(n)
        err = 15*10**6*h**4//Q**3+5000*Q//(8*n*n)+10**17
        x = start*Q//1000
        a = aw_grid(C, n, x)
        for k in range(count):
            b, c, d = (aw_grid(C, n, x+i*h) for i in (1, 2, 3))
            for j, (p, q, r, s) in enumerate(zip(a, b, c, d)):
                for idx, pair in enumerate((p, interior(p, q, r, s),
                                            interior(s, r, q, p), s)):
                    dual(pair, step, err, ('large', start, k, j, idx))
            a = d
            x += 3*h
        check(x == finish*Q//1000)
        start = finish
    print('AdWords LP >=', F(53164, 100000))


def derivative_bounds():
    # Normalized derivative bounds on [0,51/100].
    L = [0, -5]
    bounds = [0]
    for n in range(1, 6):
        d = len(L)-1
        B = [sum(L[j]*F(comb(i, j), comb(d, j)) for j in range(i+1))
             for i in range(d+1)]
        bounds.append(max(map(abs, B))*F(100, 49)**n/factorial(n))
        C = [0]*(len(L)+1)
        for j, a in enumerate(L):
            C[j] += (n-5*j)*a
            C[j+1] += 5*j*a
        L = C
    D = [F(1)]
    for j in range(1, 5):
        D.append(sum(i*(bounds[i+1]+bounds[i])*D[j-i] for i in range(1, j+1))/j)

    def mul(a, b):
        return [sum((a[i]*b[j-i] for i in range(j+1)
                     if i < len(a) and j-i < len(b)), F(0)) for j in range(6)]

    def add(a, b):
        return [i+j for i, j in zip(a, b)]

    V = [1, 5, 10, 10, 5, 1]
    dV = [0]+V[1:]
    f, A, power = [F(0)]*6, [F(0)]*6, [F(1)]
    for i, a in enumerate((2, 4, 10, 24, 50, 70)):
        f = add(f, [a*x for x in power])
        A = add(A, [a*x/(i+1) for x in power])
        power = mul(power, dV)
    S = add(mul(V, f), mul(dV, A))[1:]
    def parts(v, f):
        return mul(v, add(mul([2, 2], f), [2, 0, 0, 0, 0, 0]))
    W = mul(D, add(parts(V, f), parts(V[1:], A)))
    check(add(mul([1, 1], S), W)[4] < 15*10**6, 'fourth derivative')
    check(F(49, 100)**5 > F(1, 36) and F(1, 36)**26 > F(1, 50)**25)
    check(15*20+5*144+20+40+5*3*2*50 < 5000)


def sanity():
    # Three Bernoulli resets with binary marks on a finite grid.
    dist = {}
    for z, bits, marks in product(range(4), product(range(2), repeat=3),
                                   product(range(2), repeat=3)):
        z = 8+16*z  # state units of 1/64
        vals = []
        for bit, mark in zip(bits, marks):
            # v = 1/2, midpoint marks. Only one mark is used on either branch.
            vals.append(128-z if bit else 16+32*mark)
            z = (40+16*mark) if bit else z//2
        dist[tuple(vals)] = dist.get(tuple(vals), 0)+1
    total = sum(dist.values())
    check(total == 256)
    checks = 0
    # All upper sets on singleton axes against all principal orthants on the pair.
    for i in range(3):
        others = [j for j in range(3) if j != i]
        for a, b, c in product(*(sorted({v[j] for v in dist})
                                 for j in [i]+others)):
            left = right = both = 0
            for v, mass in dist.items():
                e = v[i] >= a
                f = v[others[0]] >= b and v[others[1]] >= c
                left += e*mass
                right += f*mass
                both += e*f*mass
            check(total*both <= left*right)
            checks += 1
    # Compare three concrete set functions to independent Bernoulli wins.
    for thresholds in product((0, 32, 64, 96, 128), repeat=3):
        wins = {}
        for v, mass in dist.items():
            w = tuple(int(u > t) for u, t in zip(v, thresholds))
            wins[w] = wins.get(w, 0)+mass
        marg = [sum(w[i]*a for w, a in wins.items()) for i in range(3)]
        gap = [0, 0, 0]
        for w in product(range(2), repeat=3):
            num = 1
            for j in range(3):
                num *= marg[j] if w[j] else total-marg[j]
            diff = wins.get(w, 0)*total**2-num
            a, b, c = w
            gap[0] += diff*max(3*a, b, 5*c)
            gap[1] += diff*min(10, 4*a+7*b+9*c)
            gap[2] += diff*(3*a+b+5*c)**2
        check(gap[0] >= 0 and gap[1] >= 0 and gap[2] <= 0)
        checks += 1
    # Exact priority covariances on a finite Bernoulli timeline.
    for mask in range(1, 16):
        for other in range(1, 16):
            if mask & other:
                continue
            u = v = uv = 0
            for bits in product(range(2), repeat=7):
                ages = []
                age = 1
                for bit in bits:
                    ages.append(age*bit)
                    age = 1 if bit else age+1
                def first(m):
                    return next((p for j, p in enumerate(ages[3:])
                                 if p and (m >> j) & 1), 0)
                a, b = first(mask), first(other)
                u += a
                v += b
                uv += a*b
            check(128*uv <= u*v)
            checks += 1
    # A two-resource race with discard, using exact ranks of iid unit clocks.
    from itertools import permutations
    for a in range(6):
        for b in range(6-a):
            counts = [0, 0, 0]
            for perm in permutations(range(5)):
                k = perm[0]
                counts[int(k >= a)+int(k >= a+b)] += 1
            check(counts == [24*a, 24*b, 24*(5-a-b)])
            checks += 1
    print('Exact finite sanity checks', checks)


def main():
    source = Path(__file__).read_text(encoding='utf-8')
    for node in ast.walk(ast.parse(source)):
        check(not isinstance(node, ast.Assert))
        if isinstance(node, ast.Constant):
            check(type(node.value) in (str, int, bool, type(None)))
    sanity()
    loads()
    display()
    derivative_bounds()
    aw_tail()
    C = aw_shape()
    small(C)
    large(C)


if __name__ == '__main__':
    main()
