"""Reproduce the finite certificates in EDGE_WEIGHTED_MATCHING_RESULTS.md."""
import resource

resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial

checks = 0


def require(ok, message):
    global checks
    checks += 1
    if not ok:
        raise ArithmeticError(message)


# Directed fixed-point arithmetic. One integer unit represents 1 / S.
S = 10**20


def ceildiv(x, y):
    return -((-x) // y)


def down(x):
    return x.numerator * S // x.denominator


def up(x):
    return ceildiv(x.numerator * S, x.denominator)


def exp_neg(x, k):
    """Bracket exp(-x) by consecutive odd and even Taylor polynomials."""
    require(isinstance(x, F) and x >= 0 and k > 0 and k % 2 == 0, "exp domain")
    term = total = F(1)
    for j in range(1, k + 1):
        term *= -x / j
        total += term
    require(0 < total - term <= total <= 1, "exp enclosure")
    return total - term, total


def power_grid(den, n):
    lo, hi = exp_neg(F(1, den), 16)
    a, b = down(lo), up(hi)
    out = [(S, S)]
    for _ in range(n):
        l, h = out[-1]
        l, h = l*a // S, ceildiv(h*b, S)
        require(0 < l <= h <= S and h - l < 10**7, "power enclosure")
        out.append((l, h))
    return out


def hpyz():
    # Appendix B.2 of arXiv:2611.11133v1. Check its constant only.
    lam = F(9, 2)
    lo, hi = exp_neg(lam, 52)
    def integral(b, n):
        base = 1 + lam + b
        return sum(((-lam)**k / (factorial(k)*(base + lam*k))
                    for k in range(n+1)), F(0))
    left = integral(hi, 49)
    right = integral(lo, 50)
    require(0 < left < right, "integral bounds")
    def g0(b, val):
        x = b + (1+lam+b)*lam*val
        return x/(1+x)
    l0, h0 = g0(lo, left), g0(hi, right)
    require(0 < l0 < h0 < 1, "zero-age bounds")
    low = (1-(1-lo)*h0)/(1+hi)
    high = (1-(1-hi)*l0)/(1+lo)
    a = 55629786949622547654
    require(F(a, S) < low < high < F(a+1, S), "HPYZ constant")
    print("HPYZ potential constant only, open interval", F(a, S), F(a+1, S))


def price_tables(grid):
    # zeta(2) <= sum_{k<=N} 1/k^2 + 1/N.
    n = 4096
    zeta = sum(ceildiv(S, k*k) for k in range(1, n+1)) + ceildiv(S, n)
    require(zeta < 16449342*S//10**7, "zeta enclosure")
    co = []
    alt = F(0)
    for k in range(1, 257):
        alt = F(1, k) - alt
        require(alt > 0 if k % 2 else alt < 0, "series sign")
        co.append((k*(k+1), down(alt / (k*(k+1)))))
    require(len(co) % 2 == 0, "paired series truncation")
    single, joint = [], []
    for lo, hi in grid:
        # Lower bounds for R_1(z) and R_2(z) at z = exp(-j / DEN).
        r1 = r2 = 0
        l, h = lo, hi
        for k, (den, c) in enumerate(co, 1):
            l, h = l*lo // S, ceildiv(h*hi, S)
            r1 += l // (den*k)
            r2 += c*(l if c >= 0 else h) // S
        single.append(ceildiv(hi*zeta, S)-r1)
        joint.append(ceildiv(hi*zeta, S)-r2)
        require(min(single[-1], joint[-1]) > 0, "price positivity")
    return single, joint


def clock_bound():
    # All costs below are integer upper bounds, in units of S^(-1).
    den = 128
    gap = den//4
    stop = 8*den
    end = 15*den
    grid = power_grid(den, end)
    one, two = price_tables(grid)
    B = [S-lo*(den+j)//den for j, (lo, _) in enumerate(grid)]
    require(B[0] == 0 and all(0 <= v < S for v in B), "tangent constants")
    # For single horizons the trivial cost t is always available.
    points = []
    for i in range(stop+gap):
        t = 2*i+1
        val, idx = min((2*den*B[j]+t*one[j], j) for j in range(end+1))
        points.append((min(val, t*S), idx))
    head = paired = used = 0
    for i in range(stop):
        mass = grid[i][1]-grid[i+1][0]
        require(0 < mass <= S, "cell mass")
        t = 2*i+1
        v, idx = points[i]
        if i < gap:
            head += mass*v
        cost = v+points[i+gap][0]
        # Search over a small, fixed family of admissible tangents.
        # Neither the search itself nor its optimality is needed in the proof.
        orig = cost
        for off in range(12, 25, 2):
            a = idx+off
            for diff in range(2, 45, 2):
                b = a+diff
                require(0 <= a <= b <= end, "tangent indices")
                late = ceildiv(grid[a][1]*two[diff], S)
                cand = 2*den*(B[a]+B[b])+t*(one[a]+one[b])+2*gap*late
                cost = min(cost, cand)
        used += cost < orig
        paired += mass*min(4*den*S, cost)
    require(used > 0, "two-horizon improvement")
    scale = 2*den*S*S
    head = F(head, scale)
    paired = F(paired, scale) + F(2*grid[stop][1], S)
    bound = (head + F(grid[gap][1], S)*paired)/(1+F(grid[gap][0], S))
    require(bound < F(578437631, 10**9), "independent score ceiling")
    print("Independent diffuse scores <", F(578437631, 10**9))
    tournament_bound(one, B, den, bound)


def tournament_bound(one, B, den, bound):
    # Each tested line gives an upper bound. Searching for the best
    # line is optional. Truncate the sum by lower bounding misses by zero.
    target = F(581, 1000)
    require(bound*F(241, 240) < target, "large tournaments")
    require(bound*F(1000, 999) < F(579017, 10**6), "1000 candidates")
    grid = power_grid(den, len(B)-1)
    for m in range(2, 241):
        slopes = [min(S, v+ceildiv(v-grid[j][0], m-1))
                  for j, v in enumerate(one)]
        require(min(slopes) > 0, "upper slopes")
        prob = S//(m+1)
        missed = 0
        for k in range(6*m):
            low, high = 0, len(B)-1
            while low < high:
                mid = (low+high)//2
                if m*(B[mid+1]-B[mid]) >= k*(slopes[mid]-slopes[mid+1]):
                    high = mid
                else:
                    low = mid+1
            cost = min(m*S, k*S, m*B[low]+k*slopes[low])
            require(0 <= cost <= m*S, "tournament upper cost")
            missed += prob*(m*S-cost)
            prob = prob*m//(m+1)
        require(1-F(missed, m*S*S) < target, "small tournament m="+str(m))
    print("Symmetric singleton laws, uniform fixed-size samples <", target)
    print("Same sampled class with 1000 candidates <", F(579017, 10**6))


def mass_only_bound():
    # Use a midpoint sum for the convex obstruction on [0, 2].
    den = 600
    grid = power_grid(2*den, 4*den)
    values = []
    for i in range(2*den):
        p = max(0, S*(2*den-2*i-1)//(2*den))
        for d in (2, 3, 4, 5, 6):
            step = den//d
            if i >= step:
                old = values[i-step]
                g = old + ((S-old)**d - S**d)//(d*S**(d-1))
                require(0 <= g <= old, "partition recurrence")
                p = max(p, g)
        values.append(p)
    integral = F(sum(p*grid[2*i+1][0] for i, p in enumerate(values)), den*S*S)
    require(1-integral < F(61531, 100000), "mass-only ceiling")
    print("Total-mass miss curve conversion <", F(61531, 100000))


def small_checks():
    # Path inequality in rational coordinates, via its derivative in Q.
    for a0 in range(1, 13):
        for b0 in range(1, a0+1):
            a, b = F(a0, 12), F(b0, 12)
            for x0 in range(13):
                x = F(x0, 12)
                u = (a+b)/(1+x)
                if x <= b/a:
                    require(u >= a and u*x <= b, "joint derivative branch")
                else:
                    require(b/x >= b and b/x < a, "common maximizer")
    # Check the stop-loss inequality for exact independent, asymmetric scores.
    for widths in product(range(1, 5), repeat=3):
        scores = [dict() for _ in widths]
        for z in product(*(range(d) for d in widths)):
            i = max(range(3), key=lambda k: (z[k], k))
            scores[i][z[i]] = scores[i].get(z[i], 0)+1
        n = widths[0]*widths[1]*widths[2]
        for r in range(1, 13):
            t = F(r, 12)
            p = [F(sum(c*d > n*t for c in m.values()), d)
                 for d, m in zip(widths, scores)]
            lhs = sum(max(F(0), F(c, n)-t/d)
                      for d, m in zip(widths, scores) for c in m.values())
            require(lhs <= 1-(1-p[0])*(1-p[1])*(1-p[2])-t*sum(p),
                    "independent local scores")
    # Check sampling without replacement in the partition bound.
    for n in range(2, 26):
        for k in range(n+1):
            for d in range(2, min(n, 6)+1):
                require(F(comb(k, d), comb(n, d)) >= F(k, n)**d-F(d*(d-1), 2*n),
                        "finite group collision bound")


@lru_cache(None)
def bellman(state, future):
    # Remaining labels are symmetric. The next deletion is uniform.
    if not state:
        return F(0)
    m = len(state)
    w = future[0]
    best = F(-1)
    for a in range(-1, m):
        z = tuple(max(x, w) if i == a else x for i, x in enumerate(state))
        value = sum((z[i]+bellman(tuple(sorted(z[:i]+z[i+1:])), future[1:])
                    for i in range(m)), F(0))/m
        best = max(best, value)
    return best


def triangular_checks():
    # Exact Yao best replies and a direct threshold-wise policy simulation.
    for n in range(1, 7):
        orders = list(permutations(range(n)))
        for weights in product((1, 2, 4), repeat=n):
            total = 0
            for order in orders:
                held = [0]*n
                for j, w in enumerate(weights):
                    chosen = min(order[j:], key=lambda k: (held[k], k))
                    held[chosen] = max(held[chosen], w)
                total += sum(held)
            optimum = bellman((0,)*n, weights)
            require(F(total, factorial(n)) == optimum, "triangular policy")
            plain = sum(width*bellman((0,)*n, tuple(int(v >= w) for v in weights))
                        for w, width in ((1, 1), (2, 1), (4, 2)))
            require(plain == optimum, "triangular decomposition")
            require(1000000*optimum >= 632120*sum(weights), "triangular check")
    require(bellman((0, 0), (1, 2)) == F(5, 2), "two labels")


def splitting_checks():
    # Compare complete threshold choice histories, including missed rows.
    n = 3
    labels = tuple(range(n))
    orders = list(permutations(labels))
    groups = [tuple(i for i in labels if mask & (1 << i)) for mask in range(1, 8)]
    for supports in product(groups, repeat=3):
        if any(set(a).intersection(b) and not set(b).issubset(a)
               for j, a in enumerate(supports) for b in supports[j+1:]):
            continue
        for weights in product((1, 2), repeat=3):
            for level in (1, 2):
                counts = {}
                for rank in orders:
                    taken = set()
                    history = ()
                    for group, w in zip(supports, weights):
                        i = next((k for k in rank if w >= level and k in group
                                  and k not in taken), -1)
                        if i >= 0:
                            taken.add(i)
                        history += (i,)
                    counts[history] = counts.get(history, 0)+1
                states = [((0,)*n, (), F(1))]
                for group, w in zip(supports, weights):
                    nxt = []
                    for held, record, mass in states:
                        low = min(held[i] for i in group)
                        tied = [i for i in group if held[i] == low]
                        for i in tied:
                            z = held[:i]+(max(w, low),)+held[i+1:]
                            step = i if low < level <= w else -1
                            nxt.append((z, record+(step,), mass/len(tied)))
                    states = nxt
                actual = {}
                for _, record, mass in states:
                    actual[record] = actual.get(record, F(0))+mass
                require(actual == {r: F(k, len(orders)) for r, k in counts.items()},
                        "splitting supports and Ranking")


def suffix_checks():
    # Constants in the estimate for arbitrary suffix sizes.
    lo, hi = exp_neg(F(1), 18)
    require(lo > F(1, 3) and hi < F(36788, 100000), "Euler constant")
    require(F(1, 2)+F(1, 9)-F(9, 32) >= F(1, 4), "size three slack")
    require(F(1, 2)-F(2, 9) >= F(1, 4), "size four and above")
    require(F(1, 2)/(1-F(1, 9)) < F(3, 5), "MGF coefficient")
    require((1-3*F(2, 5)**3)*F(71, 72)/4 > F(3, 5)**2/2, "absorb rounding")
    require(F(16, 27) < 2*lo, "size two polynomial")
    for m in range(1, 19):
        for u in range(m+1):
            w = (1,)*m
            z = (0,)*(m-u)+(1,)*u
            lost = m+u-bellman(z, w)
            exp_lo, _ = exp_neg(F(m-u, m), 20)
            require(lost <= m*exp_lo if u < m else lost == m, "suffix induction")
            if u < m and m >= 3:
                exp_lo, _ = exp_neg(F(m-u, m)+F(1, 4*m*m), 20)
                require(lost <= m*exp_lo, "suffix strengthened estimate")


def assign(z, row):
    yield z
    for i, w in enumerate(row):
        if w > z[i]:
            yield z[:i]+(w,)+z[i+1:]


@lru_cache(None)
def best_offline(z, rows):
    if not rows:
        return sum(z)
    return max(best_offline(q, rows[1:]) for q in assign(z, rows[0]))


def mixed_checks():
    # Two fixed rows, uniform nonempty hidden subset, then a uniform
    # permutation of that subset. OPT can react to both hidden choices.
    n = 3
    initial = (0,)*n
    rows = [tuple(w if mask & (1 << i) else 0 for i, w in enumerate((1, 2, 4)))
            for mask in range(1, 8)]
    worst = F(1)
    for first, second in product(rows, repeat=2):
        states = {b for a in assign(initial, first) for b in assign(a, second)}
        for schedule in ((1, 1, 1), (2, 2, 2), (1, 2, 4), (4, 2, 1)):
            reply = {z: F(0) for z in states}
            opt = F(0)
            for mask in range(1, 8):
                group = tuple(i for i in range(n) if mask & (1 << i))
                k = len(group)
                for z in states:
                    old = sum(z[i] for i in range(n) if i not in group)
                    start = tuple(sorted(z[i] for i in group))
                    reply[z] += old+bellman(start, schedule[:k])
                for order in permutations(group):
                    tail = tuple(tuple(schedule[j] if i in order[j:] else 0
                                       for i in range(n)) for j in range(k))
                    opt += F(best_offline(initial, (first, second)+tail), factorial(k))
            ratio = max(reply.values())/opt
            require(ratio >= F(633, 1000), "mixed hidden-subset game")
            worst = min(worst, ratio)
    require(worst == F(143, 162), "mixed game minimum")
    print("Minimum best-reply ratio in 196 mixed games", worst)


def adwords():
    # Modified Panigrahi and Zhang distribution, unit budgets.
    b, r = F(61, 100), F(31, 100)
    u, v, z = F(37, 100), F(365, 1000), F(223, 1000)
    h, d = F(1, 2), 58
    end = b*(d-2)/d
    require(0 < r < h and 0 < z < v < u < end < b < 1, "bid parameters")
    layers = ((h, u), (h-r, v), (r, z))
    pot = {F(0): F(0), r: r*z, h: r*z+(h-r)*v, F(1): r*z+(h-r)*v+h*u}
    def gain(old, bid, size):
        amt = min(old, bid)
        return amt-(pot[old]-pot[old-amt])/size

    states = (F(0), r, F(1))
    for size in (b, F(1)):
        for old in states:
            require(gain(old, 1-r, size) <= gain(F(1), 1-r, size), "first block")
    w, l, m = gain(F(1), 1, b), gain(F(1), h, b), gain(h, h, b)
    require(0 < l <= m and l+m == w, "half bid gains")
    for old in states:
        require(gain(old, 1, b) <= w and gain(old, h, b) <= l, "middle block")
    # Exhaust both locations of the sole possible new half-budget,
    # including no such advertiser. Include the option of discarding.
    for place in (-1, 0, 1):
        third = sum(m if k == place else l for k in (0, 1))/2
        require(third <= w/2, "hidden half")
    for k, old in enumerate((F(0), r, h, F(1))):
        used = layers[len(layers)-k:]
        require(sum(t for t, _ in used) == old and
                sum(t*c for t, c in used) == pot[old], "budget decomposition")
        for size in (z, v, u, end):
            envelope = sum(t*max(0, 1-c/size) for t, c in layers)
            require(gain(old, 1, size) <= envelope, "suffix envelope")

    def log_lower(x):
        require(x >= 1, "log argument")
        q = (x-1)/(x+1)
        return 2*sum(q**(2*k+1)/(2*k+1) for k in range(20))

    first = pot[1]+(1-r)*(1-b)-(h*u+(h-r)*v)*log_lower(1/b)
    middle = b/d*(w+l+w/2)
    last = sum(t*(end-c-c*log_lower(end/c)) for t, c in layers)
    opt = 1-r*(1-b)
    bound = (first+middle+last)/opt
    require(bound < F(631896, 10**6), "AdWords limit")
    require((first+middle+last+F(2, 2900000))/opt < F(6319, 10000),
            "finite AdWords adversary")
    print("General-bid AdWords only, universal ceiling <", F(631896, 10**6))


def main():
    require(resource.getrlimit(resource.RLIMIT_AS) == (235_000_000, 235_000_000),
            "memory cap")
    hpyz()
    clock_bound()
    mass_only_bound()
    small_checks()
    triangular_checks()
    splitting_checks()
    suffix_checks()
    mixed_checks()
    adwords()
    print("checks", checks, "failures", 0)
    # VmHWM describes this executable's memory image. ru_maxrss may
    # also count a larger parent process before exec on Linux.
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    try:
        with open("/proc/self/status", encoding="ascii") as status:
            for line in status:
                if line.startswith("VmHWM:"):
                    peak = int(line.split()[1])
                    break
    except OSError:
        pass
    print("peak RSS (KiB)", peak)


if __name__ == "__main__":
    main()
