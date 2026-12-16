#!/usr/bin/env python3
"""Exact arithmetic companion for RELATED_MAKESPAN_RESULTS.md."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt
import random

checks = Counter()
stats = Counter()


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    checks[label] += 1


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def log_bounds(x, n=46):
    x = F(x)
    check("log domain", 1 <= x <= 4)
    z = (x - 1) / (x + 1)
    t = 2 * z
    a = 0
    for j in range(n):
        a += t / (2*j+1)
        t *= z*z
    return a, a + t / ((2*n+1)*(1-z*z))


def exp_bounds(xlo, xhi, precision):
    # Fixed-point positive recurrence, rounding out after each operation.
    check("exp domain", 0 <= xlo <= xhi <= 1)
    d = 10**precision
    u, v = floor(xlo*d), ceil(xhi*d)
    a = b = lo = hi = d
    for i in range(1, precision+40):
        a = a*u//(i*d)
        b = -((-b*v)//(i*d))
        lo += a
        hi += b
    return F(lo, d), F(hi+2*b, d)


def det_parameters():
    d = 10**750
    k = isqrt(5*d*d)
    check("golden root", k*k < 5*d*d < (k+1)**2)
    tl, th = F(k-d, 2*d), F(k+1-d, 2*d)
    el, eh = exp_bounds(tl, th, 745)
    low, high = (2+tl)*el, (2+th)*eh
    check("det frontier", F("4.85717813619678179") < low < high < F("4.85717813619678180"))
    p = 10**720
    r = F(ceil(eh*p), p)
    c = F(ceil(r*p/tl), p)
    check("det ceilings", ceil(el*p) == ceil(eh*p) and ceil(r*p/tl) == ceil(r*p/th))
    q = 10**715
    check("rational reproducibility", floor(low*q) == floor(high*q))
    target = F(floor(low*q), q)-F(1, 10**711)
    check("integral coefficient", r >= eh and c*tl >= r and c >= 3)
    check("strict deterministic gain", target+F(1,10**711) <= low and
          0 < c+r-target < F(2, 10**711))
    check("det rounded target missed", target > F("4.857178"))
    return r, c, target


R, C, DET = det_parameters()
H = R/C
N = 4000
BAND = F(6,5)
STOP = 100
DECAY = 10**7
E0 = F(1,10**9)
LAST = E0/DECAY**STOP
GATE = 1+F(2,10**7)
GUARDS = 10
BASE = F(5,4)
B = F("2.1555352035005")
D = B/(B-1)
TH = F("0.677")
A = F(1,10**11)
BONUS = A*F("1.38")
LOW = D+1-A
HIGH = D+1+BONUS
RAND = F("4.3110704070008")
K = 2**50
COUNT = 8
TOL = F(1,10**7)


def verify_deterministic():
    # Normalized by C times the maximum speed of the group.
    check("h interval", F(".61803") < H < F(".61804") and R < F("1.856"))
    check("price bounds", (C+R-DET)/C < LAST/100 and
          (C+R-DET)/C+(1+H)*LAST < 2*LAST)
    check("singleton reserve", H-(C+R-DET)/C > F(".61"))
    l = 1-2*E0
    u = l+N*(GATE-l)
    cap = l+H
    check("guard range", u < F("1.001") and F("2.03")*u/l < BASE**4)
    check("second guard post", F(".387") < F("1.03")*F(".3819") and u < F("1.03")*l and F(".3819")/F("2.03") > F(".18"))
    check("first bins", BASE**GUARDS > F("1.001")/F(".18")*BASE)
    t = (N-6)*l/(N*GATE)
    check("first preload", 2*u-cap*t < F(".387") and l-H > F(".3819"))
    check("large last job", l-F(".387") > F(".61"))
    check("second bins", BASE*F(".387") < l/F("2.03") and
          F("2.03")*F(".387")/F(".3819") < BASE**4)
    t = (N-11)*F(".3819")/(N*GATE)
    check("second preload", F(".3819")-(2*F(".387")-cap*t) > F(".22"))
    check("second time", F(".387")/l < F(".388"))
    check("gate and min", GATE*F(".388") < 1 and
          GATE < 2 and F(".387")*2 < 1)
    b = F(3,2)
    check("transport separation", F(".61")*C/b > BAND)
    check("second job forced", F(".22")*C*BAND > F(".39")*R)
    delta = (N-10)*F(".22")*log_bounds(F(390,388))[0]/N
    check("extra integral", delta > F(".001"))
    # J is the dense weighted sum in the paper.
    check("sparse and surplus", (C+R-DET)/C < F(".01")*LAST and
          H-(C+R-DET)/C > F(".61") and 2/F(".61") < 4)
    check("integrated slack", C*log_bounds(F("1.856"))[1]*2 < 4)
    check("bad weight", E0*(2/(GATE-1)+4/delta) < F(".011"))
    spare = 2*N*BAND/(BAND-1)*(F(1,DECAY)+BAND**(-STOP))
    check("singletons by band", spare < F(".006") and
          E0 + BAND-1+E0/N < 2 and H-F(".006")/100 > F(".61"))
    demand = F(N-5,N)*F(".61")*log_bounds(b)[0]*(1-F(".011"))
    supply = b*(F(".39")+F(".011")+4*F(".006"))/C
    check("final integrated cut", demand > supply)
    lo, hi = exp_bounds(F(1), F(1), 32)
    check("Euler bracket", F("2.71828182845") < lo <= hi < F("2.71828182846"))


def verify_randomized():
    lo, hi = log_bounds(B)
    x, y = F("2.1555352035005025"), F("2.1555352035005026")
    check("BCK stationary point", log_bounds(x)[1] < 1-1/(2*x)
          and log_bounds(y)[0] > 1-1/(2*y))
    z, zz = log_bounds(F("2.155"))
    check("BCK displayed value", F("4.31107058") < F("3.31")/zz
          <= F("3.31")/z < F("4.31107059"))
    check("phase transitions", 1/B < TH < 1 and HIGH < B*LOW and LOW < HIGH)
    check("terminal credit", LOW-D+A == 1)
    check("cap variation", (HIGH-LOW)/TH <= HIGH and LOW*B > HIGH)
    u = TOL
    for h in range(COUNT):
        loss = A+u+TOL
        check("phase induction", D-B**h*A > HIGH/B and
              2*(1-loss) > D+u and loss < F(".005"))
        if h == 0:
            check("first wave", loss < F(".000001"))
        u = B*(u+loss)
    check("speed after two edges", F(".995")*(F(".999999")/TH)**2 > B)
    bad = A/TOL + A*D*COUNT*(1+TOL)/TOL
    check("removed machines", bad < F(".0017"))
    g = TH/F(".999999")
    v = g*D
    # Sum_{n>=7} (n+1) B^{-n} and the worst multiplicity for exposed jobs.
    tail = g*g/B**7*(8*D + D/(B-1))
    short = g*g*7*B*A/F(".995")
    bound = (v+bad*(1+v+v*v)+tail+short)/(1+v)
    check("two-edge inequality", bound < F(".578") < BONUS/(A+BONUS))
    error = log_bounds(B, 25)[1]-log_bounds(B, 25)[0]
    disc = (B-1)/K/lo + 1/F(K) + 2*error/lo
    check("seed discrepancy", disc < F(3,10**15))
    avg = (LOW*(B-1/TH)+HIGH*(1/TH-1))/lo
    check("finite seed maximum", avg+2*LOW*B*disc < RAND < 2*x)
    check("random rounded target missed", RAND > F("4.311"))
    print("BCK minimum in", 2*x, 2*y)
    print("random rational bound", RAND, "deterministic rational numerator", DET.numerator,
          "denominator", DET.denominator)


def phase(x, base):
    """Least power >= x and its exponent."""
    j, y = 0, F(1)
    while y < x:
        j += 1
        y *= base
    while y >= x*base:
        j -= 1
        y /= base
    return y, j


def partition(s):
    # First machine is always single. Form runs within geometric speed bands.
    groups = [(0, 1, None)]
    start = 1
    while start < len(s):
        _, k = phase(s[0]/s[start], BAND)
        # band k is [BAND^k, BAND^(k+1)) for the inverse speed ratio
        if BAND**k > s[0]/s[start]:
            k -= 1
        eta = E0/DECAY**min(k, STOP)
        end = start+1
        while end < len(s) and s[end]*BAND**(k+1) > s[0] and s[end]*(1+eta) >= s[start]:
            end += 1
        many = (end-start)//N
        for g in range(many):
            i = start+g*N
            groups.append((i, i+N, eta))
        for i in range(start+many*N, end):
            groups.append((i, i+1, None))
        start = end
    return groups


def det_run(s, jobs, ts, opt):
    groups = partition(s)
    work = [F(0)]*len(s)
    total = [F(0)]*len(groups)
    peak = 0
    history = []
    for j, (p, t) in enumerate(zip(jobs, ts)):
        dest = None
        for g in range(len(groups)-1, -1, -1):
            a, e, eta = groups[g]
            v = s[a]
            if p > R*t*v:
                continue
            if eta is None:
                if work[a]+p <= DET*t*v:
                    dest = a
            else:
                check("speed group", v <= s[e-1]*(1+eta))
                if total[g] >= GATE*N*C*t*v:
                    continue
                q = min(range(a,e), key=work.__getitem__)
                z = work[q]+p
                cap = DET*t*v/(1+eta)
                check("group price", cap >= C*t*v*(1+H-2*eta))
                if z > cap:
                    check("min rejection", min(work[a:e]) > (1-2*eta)*C*t*v)
                    continue
                # Guards are indexed in work units. Scaling all bands is harmless.
                _, idx = phase(z, BASE)
                guard = a+idx%GUARDS
                dest = q
                if work[guard]+p <= min(cap, F("2.03")*z):
                    dest = guard
                    stats["guard placements"] += 1
                else:
                    stats["minimum placements"] += 1
            if dest is not None:
                work[dest] += p
                total[g] += p
                peak = max(peak, work[dest]/s[dest])
                history.append((g, p))
                break
        check("det assignment", dest is not None)
        check("det prefix", peak <= DET*t <= DET*opt[j])
        check("work accounting", sum(total) == sum(jobs[:j+1]))
        if len(s) < 30:
            audit_cut(s, jobs, ts, history, None)
    stats["det runs"] += 1


def offline(s, jobs):
    # Common integer work and completion-time units. DP over all subsets.
    from math import lcm
    m, n = len(s), len(jobs)
    scale = lcm(*(x.denominator for x in jobs))
    units = lcm(*(x.numerator for x in s))
    speeds = [units*x.denominator//x.numerator for x in s]
    p = [floor(x*scale) for x in jobs]
    size = 1 << n
    w = [0]*size
    for b in range(1, size):
        bit = b & -b
        w[b] = w[b^bit]+p[bit.bit_length()-1]
    dp = [v*speeds[0] for v in w]
    for v in speeds[1:]:
        nxt = dp.copy()
        for b in range(1,size):
            a = b
            best = dp[b]
            while a:
                value = max(dp[b^a], w[a]*v)
                if value < best:
                    best = value
                a = (a-1)&b
            nxt[b] = best
        dp = nxt
    out = [F(dp[(1<<j)-1], scale*units) for j in range(1,n+1)]
    if m**n <= 1500:
        best = sum(jobs)/s[0]
        for perm in product(range(m), repeat=n):
            w = [0]*m
            for j, a in enumerate(perm):
                w[a] += p[j]*speeds[a]
            best = min(best, F(max(w),scale*units))
        check("independent optimum", best == out[-1])
    stats["exact DP prefixes"] += n
    return out


def pressure(s, jobs, opt):
    speeds, total = [], F(0)
    for v in s:
        total += v
        speeds.append(total)
    ts = []
    for j in range(len(jobs)):
        prefix = sorted(jobs[:j+1],reverse=True)
        w, t = F(0), F(0)
        for p in prefix:
            w += p
            t = max(t, min(max(p/v, w/b) for v,b in zip(s,speeds)))
        check("pressure", 0 < t <= opt[j] and (not ts or t >= ts[-1]))
        left = [v*t for v in s]
        for p in prefix:
            need = p
            for i, v in enumerate(s):
                if p <= t*v:
                    take = min(need, left[i])
                    left[i] -= take
                    need -= take
            check("prefix packing", need == 0)
        ts.append(t)
    return ts


def audit_cut(s, jobs, ts, history, ys):
    # Use the last successful job as the source, process all slower rejections.
    # Include the accepting machine and faster ones as unconstrained receivers.
    j = len(history)-1
    src = history[j][0]
    sel = [j]
    limits = [ts[j]]*(src+1)
    for i in range(src+1,len(s)):
        ids = [k for k in sel if jobs[k] <= s[i]*(R*ts[k] if ys is None else ys[k])]
        last = max(ids, default=-1)
        x = ts[last] if ids else F(0)
        check("monotone cut", x <= limits[-1])
        limits.append(x)
        keep = [k for k in range(last) if history[k][0] == i]
        sel.extend(keep)
        if ids:
            w = sum((jobs[k] for k in keep), F(0))
            if ys is None:
                check("cut price", w > (DET-R)*x*s[i])
            else:
                price = LOW if x <= TH*ys[last] else HIGH
                check("cut price", w > (price-1)*ys[last]*s[i])
    if ys is not None:
        level = {ts[k]:ys[k] for k in range(j+1)}
        lim = [level.get(x, F(0)) for x in limits]
        for y in set(ys[k] for k in sel):
            check("phase cut", sum(jobs[k] for k in sel if ys[k] == y)
                  <= y*sum(v for v,b in zip(s,lim) if b >= y))
        check("summed phase cut", sum(jobs[k] for k in sel) <= D*sum(v*b for v,b in zip(s,lim)))
    else:
        points = sorted({b for k in sel for b in (ts[k], R*ts[k])})
        for a,b in zip(points,points[1:]):
            # y in the open interval. Test at the limiting left endpoint.
            check("continuous cut", sum(jobs[k] for k in sel if ts[k] <= a and R*ts[k] >= b)
                  <= a*sum(v for v,x in zip(s,limits) if R*x >= b))
        check("summed continuous cut", sum(jobs[k] for k in sel)
              <= C*sum(v*x for v,x in zip(s,limits)))


def mesh(i):
    return 1+(B-1)*i/K


@lru_cache(maxsize=8192)
def cdf(i):
    if i == 0 or i == K:
        return i
    return floor(K*log_bounds(mesh(i),25)[0]/log_bounds(B,25)[0])


def draw(seed):
    a,b = 0,K
    while a+1 < b:
        j = (a+b)//2
        if cdf(j) <= seed:
            a = j
        else:
            b = j
    return mesh(a)


def next_true(threshold, power):
    return ceil((threshold/power-1)*K/(B-1))


def random_paths(s, jobs, ts, opt):
    # From the leftmost unprocessed lattice point advance to the first
    # possible branch change. No sampling or enumeration of all seeds.
    means = [F(0)]*len(jobs)
    first, count = 0,0
    while first < K:
        u = mesh(first)
        stop = K
        ys, history, peaks = [], [], []
        work = [F(0)]*len(s)
        peak = F(0)
        for j,(p,t) in enumerate(zip(jobs,ts)):
            power,_ = phase(t/u,B)
            y = power*u
            ys.append(y)
            check("geometric phase", y/B < t <= y)
            stop = min(stop,next_true(t,power/B))
            price = LOW
            if t > TH*y:
                price = HIGH
                stop = min(stop,next_true(t,TH*power))
            if j:
                check("nondecreasing cap", prev <= price*y)
            prev = price*y
            dest = None
            for i in range(len(s)-1,-1,-1):
                req = max(p, (work[i]+p)/price)/s[i]
                if req <= y:
                    dest = i
                    break
                stop = min(stop,next_true(req,power))
            check("random assignment", dest is not None)
            history.append((dest,p))
            work[dest] += p
            peak = max(peak,work[dest]/s[dest])
            check("path maximum", peak <= price*y and t <= opt[j])
            peaks.append(peak)
            if len(s) < 20:
                audit_cut(s,jobs,ts,history,ys)
        check("constant decisions", first < stop <= K)
        mass = cdf(stop)-cdf(first)
        check("integer law", mass >= 0)
        if mass and stats["paths"] < 2:
            check("binary sampler", draw(cdf(first)) >= u and draw(cdf(stop)-1) < mesh(stop))
        count += mass
        for j,v in enumerate(peaks):
            means[j] += mass*v
        first = stop
        stats["paths"] += 1
    check("all seeds", count == K)
    for t,o,w in zip(ts,opt,means):
        check("expected maximum", w <= K*RAND*t <= K*RAND*o)
    stats["seed-input pairs"] += count


def ebenlendr_interval(x):
    # F(x) = sum_{k>=1} E_1(k log(x/(x-1))). Split off 72 terms.
    from math import factorial, lcm
    e, n, cutoff = 72, 200, 40
    den = 10**23
    low, high = log_bounds(x/(x-1))
    w = (x-1)/x
    tail = w**(e+1)/((1-w)*(e+1)*low)
    fact = factorial(n)
    common = lcm(*range(1,n+1))*fact
    # Polynomial antiderivative of (sum_{i=1}^n (-z)^i/i!)/z.
    coeff = [((-1)**i)*(common//(i*factorial(i))) for i in range(1,n+1)]

    def poly(z):
        a,b = z.numerator,z.denominator
        t,v = 0,1
        for c in reversed(coeff):
            t = t*a+c*v
            v *= b
        return F(t*a,v*common)

    p = poly(F(cutoff))
    rem = F(cutoff**(n+1), (n+1)*factorial(n+1))
    log2 = log_bounds(2, 28)
    results = []
    for side,base in [(0,ceil(den*high)),(1,floor(den*low))]:
        check("old integral range", 0 < base and e*base < cutoff*den)
        total = 0
        for k in range(1,e+1):
            arg = F(base*k,den)
            v = cutoff/arg
            j = 0
            while v >= 2:
                v /= 2
                j += 1
            q = j*log2[side]+log_bounds(v,28)[side]
            part = q+p-poly(arg)
            total += floor(part*den)+side
        results.append(F(total,den))
    return (results[0]-e*rem,results[1]+e*rem+tail+F(e,cutoff)*F(3,8)**cutoff)


def near_equality_tests():
    # Conditional local histories with specified starting loads.
    # These are checks on the two lemmas, separate from end-to-end inputs.
    m = 20
    y0 = B**(-7)
    load = [(D-1)*y0]*m
    history = [[] for _ in range(m)]
    for i in range(8):
        y = y0*B**i
        for _ in range(m):
            dest = next((k for k in range(m) if load[k]+y <= LOW*y),None)
            check("local phase fit", dest is not None)
            history[dest].append(y)
            load[dest] += y
        check("local phase rejection", min(load)+y > LOW*y and max(load) == D*y)
    for i in range(m):
        u = TOL
        for h,p in enumerate(reversed(history[i])):
            y = B**(-h)
            check("eight jobs", (1-A-u-TOL)*y <= p <= y)
            u = B*(2*u+A+TOL)
    # Heap implements least-work tie breaking in the block.
    from heapq import heapify, heappop, heappush
    from math import lcm
    initial = C*(1-H)**2
    unit = lcm(initial.denominator, R.denominator, (R*(1-H)).denominator)
    load = [floor(unit*initial)]*N
    total = sum(load)
    heap = [(w,i) for i,w in enumerate(load)]
    heapify(heap)
    history = [[] for _ in range(N)]
    for t in (1-H,F(1)):
        p = floor(R*t*unit)
        check("integral scaling", p == R*t*unit and floor(initial*unit) == initial*unit)
        cap = floor(DET*t*unit/(1+E0))
        cap_total = ceil(GATE*N*C*t*unit)
        ref = C*t*unit
        route = {}
        for _ in range(N):
            while heap[0][0] != load[heap[0][1]]:
                heappop(heap)
            x,q = heap[0]
            z = x+p
            check("local minimum", total < cap_total and z <= cap)
            if z not in route:
                route[z] = phase(F(z,unit),BASE)[1]%GUARDS
            guard = route[z]
            is_guard = load[guard]+p <= min(cap,203*z//100)
            i = guard if is_guard else q
            history[i].append((t,is_guard))
            load[i] += p
            total += p
            heappush(heap,(load[i],i))
        check("local block rejection", min(load) == max(load) == ref and min(load)+p > cap)
    check("local sizes", R > F(".61")*C and R*(1-H) > F(".22")*C and 1-H < F(".388"))
    finals = sum(any(t == 1 and not special for t,special in h) for h in history)
    earlier = sum(any(t != 1 and not special for t,special in h) for h in history)
    check("two forced sets", finals >= N-5 and earlier >= N-10)


def tests():
    rng = random.Random(261238415)
    streams = [[1]*8, [1,2,4,8,16,32,64,128], [1,1,1,1,1,1,10**5],
               [1,3,1,5,12,2,20,60], [91,1,12,3,1,1,135],
               [TH,1,B*TH,B,B**2*TH,B**2], [F(i,7) for i in (7,4,5,8,15,12,20)]]
    profiles = [[1],[1]*4,[8,8,2,2,2],[13,3,3,3],[F(1,3)**j for j in range(5)],
                [F(6,7)**j for j in range(5)], [1,F(1,10**4)], [8,F(3,2),1]]
    cases = [(s,p) for s in profiles for p in streams]
    for _ in range(30):
        s = [F(rng.randint(1,25),rng.randint(1,10)) for j in range(rng.randint(2,5))]
        jobs = [F(rng.randint(1,40),rng.randint(1,8)) for j in range(rng.randint(4,8))]
        cases.append((s,jobs))
    for speeds, seq in cases:
        s = sorted(map(F,speeds),reverse=True)
        jobs = list(map(F,seq))
        opt = offline(s,jobs)
        ts = pressure(s,jobs,opt)
        det_run(s,jobs,ts,opt)
        random_paths(s,jobs,ts,opt)
    # Large profiles. An injection on speed-one machines is optimal.
    for slow in [F(1),1-E0/2]:
        s = [F(1)]*25+[slow]*(N-24)
        jobs = list(map(F,[1]*10+[2]*5+[4]*3+[9,9,10,20,250]))
        opt = [max(jobs[:j+1]) for j in range(len(jobs))]
        check("injection optimum", len(jobs) <= 25 and s[24] == s[0] == 1)
        det_run(s,jobs,opt,opt)
        random_paths(s,jobs,opt,opt)
    check("guard coverage", stats["guard placements"] > 0 and stats["minimum placements"] > 0)


if __name__ == "__main__":
    verify_deterministic()
    verify_randomized()
    check("historical root", ebenlendr_interval(F("2.56498771698"))[1] < 1
          < ebenlendr_interval(F("2.56498771699"))[0])
    near_equality_tests()
    tests()
    for name in sorted(checks):
        print(name, checks[name])
    for name in sorted(stats):
        print(name, stats[name])
    print("checks",sum(checks.values()),"failures",0)
