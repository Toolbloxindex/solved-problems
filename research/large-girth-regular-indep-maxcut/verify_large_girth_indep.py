"""Integer certificates for local rules on regular trees. See the accompanying report."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from math import comb, isqrt
from collections import Counter
from itertools import combinations_with_replacement, product

checks = 0


def require(condition, message="certificate failed"):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(message)


# Fixed point for Gaussian integrals
Q = 10**15
PI = 3141592653589793


def root(n, d=1):
    return isqrt(n*Q*Q//d)


def expneg(x):
    """Lower bound for Q exp(-x/Q), within two units."""
    if x >= 36*Q:
        return 0
    # Use a table for the integral part and fractional digits in base 1000.
    return exp_table(x)


def slowexp(x):
    u = Q**3
    a = u - ((x*Q**2 + (1 << 60) - 1) >> 60)
    for _ in range(60):
        a = a*a//u
    return a


EXP = [[slowexp(j*10**k) for j in range(1000)] for k in (0, 3, 6, 9, 12, 15)]


def exp_table(x):
    a = EXP[0][x % 1000]
    for tab in EXP[1:]:
        x //= 1000
        a = a*tab[x % 1000]//Q**3
    return a//Q**2


def atan_pair(x, n):
    t = sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n)), F(0))
    return sorted([t, t+(-1)**n*x**(2*n+1)/(2*n+1)])


def constants():
    a, b = atan_pair(F(1, 5), 14)
    c, d = atan_pair(F(1, 239), 5)
    require(PI < Q*(16*a-4*d) < Q*(16*b-4*c) < PI+1)
    require(sum(F(36**j, 1) / factorial[j] for j in range(60)) > Q)
    require(sum(F(27, 2)**j / factorial[j] for j in range(26)) > 500000)
    require(sum(F(32**j, 1) / factorial[j] for j in range(60)) * 16 > Q)


factorial = [1]
for j in range(1, 60):
    factorial.append(j*factorial[-1])


def angle(n, d, upper=True):
    # atan(sqrt(n/d)), half angle
    r = root(n, d)
    s = root(n+d, d)
    x = F(r+1, Q+s) if upper else F(r, Q+s+1)
    return 2*atan_pair(x, 24)[int(upper)]


def sign_cut(d):
    return 1-angle((d-2)**2, 4*(d-1))*Q/PI


def cubic_paths():
    # The integrals for 1 to 9 internal bad edges, midpoint sums.
    n = 160
    size = 3*n//2
    lam = root(8)
    kap = root(24*Q, PI)
    rows = []
    for i in range(size):
        row = []
        u = (2*i+1)*lam
        for j in range(3*size):
            v = u + (2*j+3)*Q
            row.append(kap*expneg(3*v*v//(8*n*n*Q))//(n*Q))
        rows.append(row)
    boundary = [[sum(row[j:j+2*size:2]) for j in range(size)] for row in rows]
    pair = []
    for i in range(size):
        a = 2*i+1
        e = []
        for j in range(size):
            b = 2*j+1
            r = (9*Q*(a*a+b*b)+6*lam*a*b)//(8*n*n)
            e.append(3*expneg(r)*Q//(PI*n*n))
        pair.append(e)
    v = boundary
    ans = F(0)
    for k in range(1, 10):
        m = F(sum(pair[i][j]*v[i][j]*boundary[j][i]
                  for i in range(size) for j in range(size)), Q**3)
        dim = k+3
        require(m < F(1, 20))
        if k % 2:
            ans -= (m+F(1, 10**9))*(1+F(10, n*n))**((dim+1)//2)/(1-F(2*dim, 10**6))
        else:
            ans += (m-F(1, 10**9))*(1-F(22*dim, 12*n*n))
        if k == 9:
            break
        v = [[sum(x*y for x, y in zip(row[j:j+2*size:2], col))//Q
              for j in range(size)] for row, col in zip(rows, zip(*v))]
    # Initial Gaussian sign cut plus the gain before path conflicts
    ans += F(1, 1)-angle(11, 25)*Q/PI+angle(1, 8, False)*Q/(PI+1)
    return ans


def gauss_tables():
    # Monotone sums for equicorrelated normal survival probabilities.
    n = 5000
    N = 8*n
    phi = [expneg(Q*i*i//(2*n*n))*root(Q, 2*PI)//Q for i in range(N+1)]

    def integrate(low, high):
        a, b = 0, 1
        out = [(0, 1)]
        for i in range(N-1, -1, -1):
            a += max(0, low[i+1]-100)
            b += high[i]+100
            out.append((a//n, b//n+2))
        return out[::-1]

    def rescaled(tab, i, mult):
        j = i*mult//Q
        require(i*(mult+1) <= (j+1)*Q)
        if j >= N:
            return 0, 2
        return tab[j+1][0], tab[j][1]

    def more(tab, k, mult):
        lo, hi = [], []
        for j, p in enumerate(phi):
            a, b = rescaled(tab, j, mult)
            lo.append(k*p*a//Q)
            hi.append(k*p*b//Q)
        return integrate(lo, hi)

    tail = integrate(phi, phi)
    two3 = more(tail, 2, root(3))
    two4 = more(tail, 2, root(2))
    three4 = more(two3, 3, root(2))
    return n, tail, two3, two4, three4


def other_cut(d, tabs):
    grid, _, two3, two4, three4 = tabs
    n = 320
    length = 3*n//2
    lam = root(4*(d-1))
    # standardized argument (lambda x + y)*sqrt(d/(d-2)^3)
    scale = root(d, (d-2)**3)
    f, h, gain = [], [], []
    for i in range(8*grid):
        if d == 4:
            lo, hi = two3[i]
            f.append(3*hi)
            h.append(3*hi)
            gain.append(4*lo)
        else:
            lo, hi = two4[i]
            a, b = three4[i]
            f.append(6*hi-8*a)
            h.append(4*b)
            gain.append(max(0, 4*lo-2*b))
    f.append(100)
    h.append(100)
    gain.append(0)
    result = 0
    for i in range(length):
        for j in range(length):
            a = min(8*grid, grid*(lam*i+Q*j)*scale//(Q*Q*n))
            b = min(8*grid, grid*(lam*j+Q*i)*scale//(Q*Q*n))
            c = min(8*grid, grid*((lam+1)*(i+1)+Q*(j+1))*(scale+1)//(Q*Q*n)+1)
            u = d*(d*Q*(i*i+j*j)+2*lam*i*j)//(2*(d-2)**2*n*n)
            v = d*(d*Q*((i+1)**2+(j+1)**2)+2*(lam+1)*(i+1)*(j+1))//(2*(d-2)**2*n*n)+1
            result += expneg(v)*gain[c]-(expneg(u)+2)*(f[a]*f[b]+h[a]*h[b]+Q)//Q
    require(result > 0)
    return sign_cut(d) + F(d*result, (d-2)*(PI+1)*Q*n*n)


def cubic_extra(tabs):
    grid, tail = tabs[:2]
    n = 400
    l = root(8)
    s = root(3)
    a = root(6*Q, PI+1)

    def prob(t, upper):
        scale = s+upper
        idx = min(grid*8, grid*t*scale//(Q*Q*n)+upper)
        return min(Q, 2*tail[idx][1-upper])

    free = [[Q-prob(l*j+Q*i, False) for j in range(n)] for i in range(n//4)]
    e = [expneg((3*Q*(k+1)**2)//(2*n*n)+1) for k in range(n)]
    total = 0
    for i, row in enumerate(free):
        for t in range(n):
            # x in [i,i+1]/n and y = lambda*x + u + v
            # t is the sum of the two lower grid indices for u,v
            y0 = l*i+Q*t
            y1 = (l+1)*(i+1)+Q*(t+2)
            v = y1-l*(i+1)//3
            p = expneg(((i+1)**2*Q+9*v*v//Q)//(2*n*n)+2)
            z = prob(((l+1)*y1)//Q+1-Q*i, True)
            g = Q-prob(y0, False)
            if p*z*g:
                r = sum(e[abs(2*j-t)]*row[j]*row[t-j] for j in range(t+1))
                total += p*z*g*r
    return F(3*a*total, (PI+1)*Q**6*n**3)


# Independence. Populations measured in units of 1/(d*V).
U = 10**22
V = U*U
K = 9
L = 2520
B = [[comb(i, j) for j in range(i+1)] for i in range(K+1)]
STARS = {k: [] for k in range(1, 5)}
for k in STARS:
    for leaves in combinations_with_replacement(range(1, K+1) if k <= 2 else range(3, 8), k):
        if k == 3 and leaves[-1] < 4 or k == 4 and sum(leaves[2:]) < 8:
            continue
        mult = factorial[k]
        for c in Counter(leaves).values():
            mult //= factorial[c]
        STARS[k].append((leaves, mult))


def schedule(d, x, z, delta):
    threshold = delta*z
    if 20*x[1] > threshold:
        return 1, True
    if 10*x[2] > threshold:
        return 2, True
    k = next(i for i in range(K, 0, -1) if 10*x[i] > threshold)
    if d >= 4 and k <= d:
        if 10*x[3] > threshold:
            return 3, True
        if d >= 5 and 10*x[4] > threshold:
            return 4, True
    return k, False


def step(d, x, z, delta):
    S = z*z
    total = sum(i*a for i, a in enumerate(x))
    k, star = schedule(d, x, z, delta)
    target = min(x[k], delta*z*(1 if star else 3))
    e = (total-k*target+L*z-1)//(L*z)*L
    a = (total-z*e)//k
    require(0 < e < z and 0 < a <= x[k] and total <= S and total-k*a == z*e)
    active = S-z*e
    y = x[:]
    y[k] -= a
    stay = [0]*(K+1)
    one = [0]*(K+1)
    flow = [[] for _ in x]
    live = [0]*(K+1)
    for i, u in enumerate(y):
        if not u:
            continue
        # exact (downward rounded) binomial counts
        num = u*e**i
        den = z**i
        stay[i] = num//(den*L)*L
        live[i] += stay[i]
        for h in range(1, i+1):
            num = num*(z-e)*(i-h+1)//(e*h)
            m = num//den
            if not m:
                break
            if h == 1:
                one[i] = m
            elif m >= L:
                m = m//L*L
                flow[i].append((i-h, m))
                live[i-h] += m
    folds = []
    reward = 0
    if star:
        # exact probability for each leaf class before the rounding coin
        den = z**(K+1)
        leaf = [0]+[i*y[i]*e**(i-1)*z**(K-i) for i in range(1, K+1)]
        denom = den**k*L
        for js, mult in STARS[k]:
            mass = a*mult
            for i in js:
                mass *= leaf[i]
            m = mass//denom*L
            if not m:
                continue
            for i in js:
                one[i] -= m
            reward += m
            if k >= 2:
                deg = js[0]+js[1]-2
                if deg <= K:
                    live[deg] += m
            folds.append((js, m))
    for i in range(1, K+1):
        require(one[i] >= 0)
        m = one[i]//L*L
        if m:
            live[i-1] += m
            flow[i].append((i-1, m))
    reward += live[0]
    live[0] = 0
    require(sum(i*b for i, b in enumerate(live)) <= e*e)
    return live, e, reward, (k, star, a, active, stay, flow, folds)


def splitting(i, j, c):
    m = i+j-2
    count = Counter()
    for l in range(max(0, c-j+1), min(i-1, c)+1):
        w = B[i-1][l]*B[j-1][c-l]
        if l == i-1:
            left, right, center = i, c-l+1, 0
        elif c-l == j-1:
            left, right, center = l+1, j, 0
        else:
            left, right, center = l, c-l, 2
        count[i, left] += w
        count[j, right] += w
        count[2, center] += w
    require(sum(count.values()) == 3*B[m][c])
    return [(u, v, t*V//B[m][c]) for (u, v), t in count.items()]


SPLIT = {(i, j, c): splitting(i, j, c)
         for (i, j), _ in STARS[2] if i+j-2 <= K for c in range(i+j-2)}


def undo(x, hist, after, colors):
    k, star, a, active, stay, flow, folds = hist
    y = [[0]*(i+1) for i in range(K+1)]
    P = [[v*V//t if t else 0 for v in b] for t, b in zip(after, colors)]
    P[0][0] = V
    offered = 0
    for i in range(1, K+1):
        if not x[i]:
            continue
        v = y[i]
        for c, b in enumerate(P[i]):
            v[c] += b*stay[i]//V
        for j, m in flow[i]:
            for c in range(j):
                v[c] += m*P[j][c]//V
            v[i] += m*P[j][j]//V
            if not star:
                offered += (i-j)*m*sum(P[j][:j])//V
    gain = 0
    if not star:
        b = offered*V//active
        require(0 <= b <= V)
        for j in range(k+1):
            m = a*B[k][j]*b**j*(V-b)**(k-j)//V**k
            y[k][j] += m
            if j == k:
                gain = m
    else:
        y[k][0] += a-sum(m for _, m in folds)
        for js, m in folds:
            if k == 1:
                y[1][1] += m
                y[js[0]][0] += m
                continue
            i, j = js[:2]
            for l in js[2:]:
                y[l][0] += m
            deg = i+j-2
            if deg > K:
                y[i][0] += m
                y[j][0] += m
                y[k][k] += m
                continue
            u = m*P[deg][deg]//V
            y[i][i] += u
            y[j][j] += u
            y[k][0] += u
            if k != 2:
                v = m*sum(P[deg][:deg])//V
                y[i][0] += v
                y[j][0] += v
                y[k][k] += v
                continue
            for c in range(deg):
                u = m*P[deg][c]//V
                if u:
                    for l, b, t in SPLIT[i, j, c]:
                        y[l][b] += u*t//V
    require(all(sum(row) <= t for t, row in zip(x, y)))
    return y, gain


def independence(d, denom, cutoff):
    x = [0]*(K+1)
    x[d] = d*V//L*L
    z = d*U
    delta = U//denom
    reward = steps = 0
    blocks = []
    while z*cutoff > U:
        if d == 3 and steps >= 2:
            for i in (2, 3, 4):
                require(x[i] > 0)
        if steps % 384 == 0:
            blocks.append((x, z, steps))
        x, z, r, trace = step(d, x, z, delta)
        if d == 3:
            if steps == 1:
                require(trace[0] == 2 and any(js == (3, 3) for js, _ in trace[-1]))
                require(trace[4][2] and trace[4][3])
            elif steps > 1:
                require(all(trace[4][i] > 0 for i in (2, 3, 4)))
                if steps == 10:
                    require(trace[:2] == (4, False) and dict(trace[5][3])[2] > 0)
        steps += 1
        reward += r
    colors = [[v]+[0]*i for i, v in enumerate(x)]
    bonus = 0
    last = steps
    while blocks:
        x0, z0 = x, z
        x, z, start = blocks.pop()
        initial = x, z
        block = []
        for _ in range(start, last):
            nxt, e, _, hist = step(d, x, z, delta)
            block.append((x, hist, nxt))
            x, z = nxt, e
        require(x == x0 and z == z0)
        for offset, (state, hist, nxt) in enumerate(reversed(block)):
            colors, g = undo(state, hist, nxt, colors)
            if d == 3 and last-1-offset in (0, 10):
                require(g > 0)
            bonus += g
        x, z = initial
        last = start
    require(z == d*U)
    return F(reward, d*V), F(bonus, d*V), steps


def power_enclosure(x, exponent):
    require(0 < x <= 1 and 0 < exponent < 1)
    W = 10**32
    l = x.numerator*W//x.denominator
    h = l+1
    a = b = W
    for _ in range(90):
        l = isqrt(l*W)
        h = isqrt(h*W)+1
        exponent *= 2
        if exponent >= 1:
            exponent -= 1
            a = a*l//W
            b = b*h//W+1
    return F(a*l//W, W), F(b, W)


def maxcut_upper(d, data):
    z, m, p, a, b, c, e = (F(x, 100000) for x in data)
    q = [(u, 1-u-v, v) for u, v in [(a, b), (b, a), (c, e), (e, c)]]
    weights = [p, p, F(1, 2)-p, F(1, 2)-p]
    require(min(weights) > 0 and min(min(row) for row in q) >= 0)
    edge = star = F(0)
    for i, j in product(range(4), repeat=2):
        t = 1+(z-1)*(q[i][0]*q[j][0]+q[i][2]*q[j][2])
        edge += weights[i]*weights[j]*power_enclosure(t, m)[0]
    for js in combinations_with_replacement(range(4), d):
        w = F(factorial[d])
        for i, count in Counter(js).items():
            w *= weights[i]**count/factorial[count]
        t = F(0)
        for sig in product(range(3), repeat=d):
            a = z**min(sig.count(0), sig.count(2))
            for i, s in zip(js, sig):
                a *= q[i][s]
            t += a
        star += w*power_enclosure(t, m)[1]
    lo, hi = 8000000000, 10000000000
    while lo+1 < hi:
        mid = (lo+hi)//2
        if star**2 <= edge**d*power_enclosure(z, d*m*(1-F(mid, 10**10)))[0]:
            hi = mid
        else:
            lo = mid
    require(hi < 10**10)
    return hi


HARANGI = {3: (20304, 27824, 20662, 48970, 14372, 93831, 2348),
           4: (29823, 34695, 24571, 68439, 29092, 95728, 3657),
           5: (28496, 29369, 17626, 54693, 21655, 94913, 2047)}


def cubic_cut(graph, signs, rank):
    bad = [{j for j in row if signs[i] == signs[j]} for i, row in enumerate(graph)]
    active = {i for i, row in enumerate(bad) if len(row) == 2}
    flips = set()
    for i in active:
        ball = {i}
        for _ in range(12):
            more = ball.union(*(bad[j] & active for j in ball))
            if more == ball:
                break
            ball = more
        ends = {j for j in ball if len(bad[j] & active) < 2}
        if not ends:
            continue
        if len(ball) <= 10 and (len(ends) == 2 or len(ball) == 1):
            start = min(ends, key=rank.__getitem__)
            path = []
            while start is not None:
                path.append(start)
                start = next(iter((bad[start] & active)-set(path)), None)
            if path.index(i) % 2 == 0:
                flips.add(i)
        else:
            layer, seen = {i}, {i}
            for h in range(5):
                if layer & ends:
                    if h % 2 == 0:
                        flips.add(i)
                    break
                layer = (set().union(*(bad[j] for j in layer)) & active)-seen
                seen |= layer
    require(all(not (bad[i] & flips) for i in flips))
    extra = {i for i, row in enumerate(bad) if len(row) == 1 and
             not row & flips and graph[i] & flips}
    flips |= {i for i in extra if all(rank[i] < rank[j] for j in bad[i] & extra)}
    return [s ^ (i in flips) for i, s in enumerate(signs)]


def concrete_graph(n, chords):
    g = [set() for _ in range(n)]
    for i, j in chords:
        g[i].add(j)
        g[j].add(i)
    require(all(len(row) == 3 for row in g))
    return g


def spins(g, labels):
    # Exact signs of the actual finite graph filter. The diameter is below N.
    result = []
    for r in range(len(g)):
        seen, layer, h, a, b = {r}, {r}, 0, 0, 0
        while layer:
            mass = sum(labels[j] for j in layer)
            if h % 2:
                b -= mass << (len(g)-(h+1)//2)
            else:
                a += mass << (len(g)-h//2)
            layer = set().union(*(g[j] for j in layer))-seen
            seen |= layer
            h += 1
        # Sign of a + b sqrt(2)
        require(a or b)
        result.append(int(a > 0 if a*a > 2*b*b else b > 0))
    return result


def graph_trace(g, r, center, restore):
    # Non-idle rounds at 0, 1 and optionally 10. Keep each ordinary
    # transition. All valid offers pass their independent thinning coins.
    residual = {i: row-{r} for i, row in enumerate(g) if i != r}
    u, v = residual[center]
    require(len(residual[u]) == len(residual[v]) == 3 and v not in g[u])
    cluster = {center, u, v}
    merged = [j for i in (u, v) for j in residual[i]-cluster]
    require(len(merged) == len(set(merged)) == 4)
    reduced = {i: (row-cluster) | ({-1} if row & cluster else set())
               for i, row in residual.items() if i not in cluster}
    reduced[-1] = set(merged)
    if restore:
        require(all(len(reduced[i]) == 3 for i in merged))
        final = {i: row-{-1} for i, row in reduced.items() if i != -1}
    else:
        final = reduced
    require(all(2 <= len(row) <= 4 for row in final.values()))
    chosen = set()
    if restore and not reduced[-1] & chosen:
        chosen.add(-1)
    if -1 in chosen:
        chosen.remove(-1)
        chosen.update((u, v))
    else:
        chosen.add(center)
    if not g[r] & chosen:
        chosen.add(r)
    require(len(chosen) == 1+2*restore and all(not g[i] & chosen for i in chosen))


def graph_checks():
    p = concrete_graph(10, [(i, (i+1) % 5) for i in range(5)] +
                       [(i+5, (i+2) % 5+5) for i in range(5)] +
                       [(i, i+5) for i in range(5)])
    h = concrete_graph(14, [(i, 7+(i+j) % 7) for i in range(7) for j in (0, 1, 3)])
    m = concrete_graph(24, [(i, (i+1) % 24) for i in range(24)] +
                       [(i, (i+(12, 7, -7)[i % 3]) % 24) for i in range(24)])
    for g, girth in [(p, 5), (h, 6), (m, 7)]:
        n = len(g)
        paths = [(i, i, i) for i in range(n)]
        for t in range(1, girth+1):
            paths = [(a, c, j) for a, b, c in paths for j in g[c] if j != b]
            require(any(a == j for a, _, j in paths) == (t == girth))
        for r in range(n):
            for center in g[r]:
                graph_trace(g, r, center, False)
                if girth >= 6:
                    graph_trace(g, r, center, True)
            sign = spins(g, [3**((i+r) % n) for i in range(n)])
            final = cubic_cut(g, sign, list(range(n)))
            require(sum(final[i] != final[j] for i, row in enumerate(g) for j in row)
                    >= sum(sign[i] != sign[j] for i, row in enumerate(g) for j in row))
        # Radius zero independent Gaussian signs followed by the actual cut cleanup.
        count = 1 << (n if n < 20 else 10)
        before = 0
        for mask in range(count):
            s = [(mask >> (i % 14)) & 1 for i in range(n)]
            f = cubic_cut(g, s, list(range(n)))
            a = sum(s[i] != s[j] for i, row in enumerate(g) for j in row)
            b = sum(f[i] != f[j] for i, row in enumerate(g) for j in row)
            before += a
            require(b >= a and set(f) <= {0, 1})
        if n < 20:
            require(2*before == 3*n*count)

        # The first deletion round stopped immediately. Integrate every coin
        # on the depth two tree exactly, including dummy activations.
        x = [0]*(K+1)
        x[3] = 3*V//L*L
        after, _, base, hist = step(3, x, 3*U, U//40000)
        k, star, a, active, stay, flow, _ = hist
        require(k == 3 and not star)
        _, gain = undo(x, hist, after, [[v]+[0]*i for i, v in enumerate(after)])
        A = F(active, 9*V)
        passive = 1-A
        rates = {j: F(w, 3*V) / (passive*comb(3, j)*passive**j*A**(3-j))
                 for j, w in flow[3]}
        require(all(0 <= t <= 1 for t in rates.values()))
        offer = sum((3-j)*w for j, w in flow[3] if j > 0)
        thin = F(offer*V//active, V)/F(offer, active)
        require(0 <= thin <= 1)
        for r in range(n):
            near = set(g[r])
            ball = sorted(near | set().union(*(g[j] for j in near))-{r})
            require(len(ball) == 9)
            # Condition on r active, then enumerate its nine surrounding bits.
            chance = F(0)
            for bits in product(range(2), repeat=9):
                touched = {r} | {j for j, bit in zip(ball, bits) if bit}
                if near & touched:
                    continue
                q = A**sum(bits)*passive**(9-sum(bits))
                for j in near:
                    b = len(g[j]-touched)
                    q *= rates[b]*thin if b else 0
                chance += q
            require(gain <= a*chance < gain+1)
            require(passive*A**3*rates[0] == F(base, 3*V))
    print("Petersen, Heawood, McGee checks passed", flush=True)


# Based on Harangi rsb examples 11, 20, 24 and 29. See the report.
INDEPENDENCE_PARAMETERS = {
    3: (
        (261933687079135,),
        (6666086534857, 7677760228254, 8195019086590, 8431000629581,),
        (2870042798613, 1841545422377, 2250006425494, 3038405353531,),
        (3165933505813, 6834066494182, 4883397567842, 5116602432158, 6095517698074,
         3904482301926, 5480953620339, 4519046379658,),
        (6795303156360, 3204696843638, 5286822371639, 4713177628361, 8674976592715,
         1325023407283, 1387534019161, 8612465980838, 4640506698512, 5359493301488,
         3303786488251, 6696213511749, 6352613127670, 3647386872329, 2043214513786,
         7956785486214,),
        (9996626547109, 3373452890, 8713498361729, 1286501638270, 4164446163476,
         5835553836524, 7846751027580, 2153248972420, 1308745464442, 8691254535558,
         3708559846785, 6291440153212, 9015234588179, 984765411821, 9958472436994,
         41527563006, 8089912671106, 1910087328892, 8343168773592, 1656831226409,
         6301412434702, 3698587565298, 3968921628436, 6031078371564, 5196389678824,
         4803610321177, 2595314020321, 7404685979677, 5979217753847, 4020782246152,
         7601545346061, 2398454653940,),
        (9995938656166, 3156191272285, 1280023831815, 9906437398082, 8392752708588,
         621567885846, 24070818680, 682455743836, 5068883542034, 218719023992,
         7097076060443, 8872255793933, 882778943905, 9674692820321, 12806363344,
         9917812417033, 9270193573605, 285194680411, 9992367550815, 6879547775412,
         8911062477105, 9988003676141, 3597587880027, 226161306615, 2897589406855,
         9933431749732, 5921918573659, 51361601177, 25636432, 4541391749574,
         32016806056, 1340726397594,),
    ),
    4: (
        (261499603930551,),
        (6752915058878, 7847893205574, 8280208072726,),
        (3523253343602, 1293722062336, 2869604862065, 2313419732691,),
        (3068305705662, 3559503528996, 3372190769063, 4859777837938, 4794196661889,
         346025539111, 3232857894892, 1321513355076, 5445628710815, 793620112326,
         6535500250262, 2670879649869,),
        (5775447538600, 4224552469053, 1508198428476, 8491801583493, 7643273793438,
         2356726200240, 452108240017, 9547891867163, 2917349067550, 7082650936292,
         3423975195043, 6576024811611, 4972149930089, 5027850075738, 9554158660360,
         445841373463, 4084371672818, 5915628327431, 8619708750673, 1380291255029,
         9489312753261, 510687276654, 5833223227199, 4166776770508,),
        (9761275727873, 2164151017459, 9980091491175, 572587373151, 6307045490,
         2036487851374, 942589149022, 54756835174, 4293678290253, 103329633863,
         3672710195045, 9742560471252, 9242338740717, 9588870810327, 157938634332,
         9103958457181, 105472305602, 6427917106309, 1087334771359, 2299978791458,
         9966492970203, 705931253404, 9908372583900, 2156315739375,),
    ),
    5: (
        (243457773334248,),
        (9000300423406, 7010070433635, 7868467324729,),
        (4985778882063, 5014221117904,),
        (2338908159519, 7661091845954, 6551281246306, 3448718752429,),
        (4110309476942, 840769811962, 5048920713491, 2736494886048, 2098381983895,
         5165123139839, 2550654659433, 3763094848054, 3686250498449, 2995454325790,
         539083666388, 6465462016825,),
        (558015645572, 5689452439800, 31470305675, 4513187442813, 589734215187,
         9944332550850, 7873024607414, 129805966109, 1762703522872, 9585339802459,
         6642059556673, 9680693106346,),
    ),
    6: (
        (260926593742032,),
        (7776061757091, 8374961912025, 8430537655923,),
        (3684512397778, 4221551411270, 2093936199409,),
        (791829397177, 9208170601388, 3288308317829, 6711691682772, 3561370240164,
         6438629759478,),
        (9654818695340, 345181305379, 8267076709213, 1732923292070, 382795631787,
         9617204369209, 6097006459847, 3902993538581, 5739403322801, 4260596677017,
         7137682532033, 2862317468064,),
        (176303846918, 9983810310915, 9996822203208, 3308676525497, 2452057233,
         9686680152372, 348814933484, 6666387835076, 1458201507119, 9999691984797,
         476258, 1635176544595,),
    ),
}


def independence_upper(d):
    # Discrete RSB inequality (6) of Harangi. All stored inputs are in 1/J.
    J = 10**13
    W = 10**24
    (lam,), ms, *probs, weights = INDEPENDENCE_PARAMETERS[d]
    require(lam > J and all(0 < m < J for m in ms))
    require(all(0 <= p <= J for p in weights))
    require(len(ms) == len(probs) and len(weights) == len(probs[-1]))
    blocks = []
    width = 1
    for level in probs:
        arity = len(level)//width
        require(arity*width == len(level) and min(level) > 0)
        row = []
        for i in range(0, len(level), arity):
            den = sum(level[i:i+arity])
            prev = 0
            for j in range(arity):
                cur = J*sum(level[i:i+j+1])//den
                row.append(cur-prev)
                prev = cur
            require(prev == J)
        blocks.append((arity, row))
        width = len(row)

    def evaluate(star):
        k = d if star else 2
        denom = J**k
        values = {}
        for indices in combinations_with_replacement(range(width), k):
            p = 1
            for i in indices:
                p *= weights[i] if star else J-weights[i]
            v = W*(lam-J)*p
            values[indices] = (W+(v+denom*J-1)//(denom*J) if star
                               else W-(v+denom*lam-1)//(denom*lam))
        for (arity, row), m in zip(reversed(blocks), reversed(ms)):
            bits = bin((m << 70)//J)[2:].zfill(70)
            result = Counter()
            for indices, value in values.items():
                a = W
                x = value
                for bit in bits:
                    x = isqrt(x*W)+star
                    if bit == '1':
                        a = (a*x+star*(W-1))//W
                # One more copy of the last root bounds the binary tail.
                a = (a*x+star*(W-1))//W
                parent = tuple(i//arity for i in indices)
                mult = 1
                for count in Counter(parent).values():
                    mult *= factorial[count]
                for count in Counter(indices).values():
                    mult //= factorial[count]
                for i in indices:
                    mult *= row[i]
                result[parent] += mult*a
            values = {key: (v+star*(denom-1))//denom for key, v in result.items()}
        return F(values[(0,)*k], W)

    s, e = evaluate(True), evaluate(False)
    require(s >= 1 and 0 < e <= 1)
    g = F(2, 10**12)
    for m in ms:
        g *= F(m, J)
    lo, hi = 0, 500000000000
    while lo+1 < hi:
        mid = (lo+hi)//2
        if s*s*power_enclosure(F(J, lam), mid*g)[1] <= e**d:
            hi = mid
        else:
            lo = mid
    require(hi < 500000000000)
    return hi


def main():
    constants()
    graph_checks()
    tabs = gauss_tables()
    for d, lower in [(3, 912920), (4, 844349), (5, 812440)]:
        bound = cubic_paths()+cubic_extra(tabs) if d == 3 else other_cut(d, tabs)
        require(bound-F(1, 10**12) > F(lower, 10**6))
        upper = maxcut_upper(d, HARANGI[d])
        require(upper == {3: 9238674767, 4: 8679013143, 5: 8346377979}[d])
        print(f"c_infty({d}) >= {lower}/1000000  g0=2*10^98+82  "
              f"Harangi upper <= {upper}/10000000000", flush=True)
    for d, lower in [(3, 445464), (4, 400880), (5, 365276), (6, 336039)]:
        result, bonus, steps = independence(d, 40000 if d == 3 else 4000,
                                             200 if d == 3 else 60)
        require(result+bonus > F(lower, 10**6))
        upper = independence_upper(d)
        require(upper == {3: 450785209434, 4: 411094130388,
                          5: 379170309147, 6: 352899484557}[d])
        print(f"i_infty({d}) >= {lower}/1000000  g0=2^{8*steps+10}+2  "
              f"rounds={steps}  Harangi upper <= {upper}/1000000000000  "
              f"base={result}  bonus={bonus}", flush=True)
    print("checks", checks, "failures 0  peak RSS KiB",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()
