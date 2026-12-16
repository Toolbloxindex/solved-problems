#!/usr/bin/env python3
"""Exact scalar certificates and finite replays for SUBMODULAR_RESULTS.md."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt

checks = 0


def require(condition, label):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(label)


def elements(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


# Coefficients in increasing order for identities over Q[X].
class Polynomial(tuple):
    def __new__(cls, data):
        if isinstance(data, (int, F)):
            data = [data]
        data = list(map(F, data))
        while len(data) > 1 and not data[-1]:
            data.pop()
        return tuple.__new__(cls, data)

    def __add__(self, other):
        other = Polynomial(other)
        a = [F(0)] * max(len(self), len(other))
        for p in (self, other):
            for i, t in enumerate(p):
                a[i] += t
        return Polynomial(a)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial(-a for a in self)

    def __sub__(self, other):
        return self + (-Polynomial(other))

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = Polynomial(other)
        a = [F(0)] * (len(self) + len(other) - 1)
        for i, u in enumerate(self):
            for j, v in enumerate(other):
                a[i + j] += u * v
        return Polynomial(a)

    __rmul__ = __mul__


def algorithm_certificate():
    x = Polynomial([0, 1])
    zero = Polynomial(0)
    # Multiply the mixture coefficients of A,C by 1+x.
    den, num = 1 + x, x
    mu = x * (1 - x)
    require(x * (den - num) - num == zero, "lower chain")
    require(mu * (den - num) - (1 - x) * num == zero, "upper chain")
    require(1 - 4 * mu == (1 - 2*x) * (1 - 2*x), "square slack")
    # x >= 1/q implies K*x^2 >= 1+x, by factorization.
    for q in (3, 5, 19, 30000):
        K = q * (q + 1)
        h, m, d = q + 1, K * q * q, F(1, q)
        require(K * x * x - (1 + x) == (q*x - 1)*(h*x + 1),
                "reservation slack")
        require(K % 2 == 0 and h <= K - 1 and F(h, K) == d, "copies")
        require(m % K == 0 and m // K == q*q, "fixed counts")
        require(h * F(1, 2*q*(K-1)) <= d/2, "absent image gain")
        # For a active and c inactive slots, the squared conditional
        # deletion bound is c/(4*m*a). Addition swaps a and c.
        a = m // K
        require(F(m-a, 4*m*a) <= d*d/4, "worst count bound")
        for n in (1, 2, 7, 103):
            G2 = n**3
            step = d / G2
            eta = step * d / 4
            rounds = 2 * n * q*q * G2
            require(F(n, 2*rounds)/step + step*G2/2 + eta/step == d,
                    "regret budget")
            require(0 < eta/n < 1 and step*step*G2 <= 1, "projection")
    require((1 - x) * (1 - 2*x) == 1 - 3*x + 2*x*x, "total loss")
    q = 30000
    r = F(4, 9) * (1 - F(1, q)) * (1 - F(2, q))
    require(r == F(449955001, 1012500000), "fixed guarantee")
    require(r > F(1111, 2500) and r - F(401, 1000) > F(43, 1000),
            "strict deterministic improvement")
    print("Deterministic R(q) = 4(q-1)(q-2)/(9q^2), limit 4/9")
    print("R(30000) =", r, "> 1111/2500")


def sqrt_bounds(x):
    scale = 10**22
    a = isqrt(x.numerator * scale**2 // x.denominator)
    lo, hi = F(a, scale), F(a+1, scale)
    require(0 <= lo and lo*lo <= x < hi*hi, "square root enclosure")
    return lo, hi


def maximum(eta, theta, lam, mu, chi):
    b = 2 * (eta - mu*chi)
    values = []
    for c, a in ((theta + 2*mu*chi, 2*eta),
                 (lam + 2*mu*chi, 2*eta + lam)):
        require(a > 0 and 0 < b < 2*a, "concave interior maximum")
        peak = c + b*b/(4*a)
        p = Polynomial([0, 1])
        require(4*a*(peak - (c+b*p-a*p*p)) == (2*a*p-b)*(2*a*p-b),
                "global square")
        values.append(peak)
    return max(values)


def hardness_certificate():
    def series(k):
        return sum(F((-1)**i, (2**i)*factorial(i)) for i in range(k+1))
    lo, hi = 1-series(32), 1-series(33)
    cap = F(393469340288, 10**12)
    require(F(3, 8) < lo < hi < cap < F(2, 5), "coverage bounds")
    old = lambda v: 2*v*(1-v)
    require(F(47730243, 10**8) < old(lo) < old(hi) < F(47730244, 10**8),
            "two components")
    z0 = sqrt_bounds((3*lo - 1)/(2*lo))[0]
    z1 = sqrt_bounds((3*hi - 1)/(2*hi))[1]
    require(0 < z0 < z1 < F(1, 2), "first vertex")
    u0, u1 = old(z0), old(z1)
    require(0 < (1-u1)/(1+u1) < (1-u0)/(1+u0) < z0, "second vertex")
    beta = lambda u: 4*u/(1+6*u+u*u)
    # Increasing on (0,1) by the derivative numerator 4(1-u^2).
    require(F(47043868, 10**8) < beta(u0) < beta(u1)
            < F(47043869, 10**8) < F(8, 17), "four components")
    require(maximum(F(6,17), F(5,17), F(6,17), F(0), cap) == F(8,17),
            "three components")
    low, high = sqrt_bounds(F(3))
    require(F(46410161, 10**8) < 2*low-3 < 2*high-3 < F(46410162, 10**8),
            "literature coefficient")
    w = tuple(F(a, 10**12) for a in
              (370219031687, 269301932213, 320591388997, 39887647103))
    require(sum(w) == 1 and min(w) > 0, "rational weights")
    N = 10**11
    L = N*N
    require(N % 2 == 0 and N >= 4 and 1 + L + N-1 == L+N, "witness budget")
    t = F(L+N, L*N)
    require(N*t/(2*(1-t)) <= F(1,2) + F(2,N), "finite coverage")
    y = Polynomial([4, 1])
    slack = (y+4)*(y*y-y-1)-y*y*(y+1)
    require(slack == Polynomial([8, 11, 2]), "coverage for all N >= 4")
    bound = maximum(*w, cap) + F(4,N)
    require(bound < F(47043869, 10**8), "rational finite certificate")
    print("Existing finite symmetry gap upper bound", bound)
    print("Existing limiting B in (47043868/10^8, 47043869/10^8)")


def check_submodular(f, n):
    require(min(f) >= 0 and len(f) == 1 << n, "domain")
    for s, base in enumerate(f):
        available = ((1 << n)-1) ^ s
        for i in elements(available):
            a = 1 << i
            for j in elements(available & (a-1)):
                b = 1 << j
                require(f[s | a] + f[s | b] >= base + f[s | a | b],
                        "discrete submodularity")


def cut(n, a, b):
    return [int(bool(a & s) and bool(b & ~s)) for s in range(1 << n)]


def discrete_checks():
    n = 5
    for a in range(1 << n):
        for b in range(1 << n):
            check_submodular(cut(n, a, b), n)
    # All four components with 4 indices and one representative per bundle.
    # Common unit 1/3 for the J term.
    tables = [[], [], [], []]
    for s in range(1 << 10):
        v, w = s & 1, (s >> 1) & 1
        a, b = (s >> 2) & 15, (s >> 6) & 15
        tables[0].append(v ^ w)
        tables[1].append((b & ~a).bit_count())
        tables[2].append(a.bit_count()*(1-v*w))
        tables[3].append((1-v)*int(bool(b & 3)) + (1-w)*int(bool(b & 12)))
    for f in tables:
        check_submodular(f, 10)
    witness = 1 | (11 << 2) | (4 << 6)
    require([f[witness] for f in tables] == [1, 1, 3, 1], "four scores")
    for perm in ((0,1,3,2,4,5,7,6,8,9), (0,1,2,3,5,4,6,7,9,8),
                 (1,0,4,5,2,3,8,9,6,7)):
        for s in range(1 << 10):
            t = sum(1 << perm[i] for i in elements(s))
            require(all(f[s] == f[t] for f in tables), "group generators")


# Finite replays use q=3. Only occupied slots and a single new slot need
# consideration, as unoccupied slots of one type are exchangeable.
Q = 3
K = Q * (Q + 1)
H = Q + 1
SLOTS = K * Q**2


def distribution(assign, extra=None):
    """Joint law of the image mask and the queried slot bit."""
    blocks = {}
    for key in set(assign) | ({extra} if extra is not None else set()):
        blocks.setdefault(key[0], []).append(key)
    states = {(0, 0): F(1)}
    for j, keys in blocks.items():
        a = SLOTS*j//K
        require(0 < a < SLOTS and len(keys) <= SLOTS, "block size")
        denominator = comb(SLOTS, a)
        masses = {}
        for take in range(1 << len(keys)):
            r = a-take.bit_count()
            if r < 0 or r > SLOTS-len(keys):
                continue
            weight = F(comb(SLOTS-len(keys), r), denominator)
            union, z = 0, 0
            for i in elements(take):
                key = keys[i]
                union |= assign.get(key, 0)
                if key == extra:
                    z = 1
            masses[union, z] = masses.get((union, z), 0) + weight
        new = {}
        for (u, a1), p in states.items():
            for (v, b1), w in masses.items():
                key = (u | v, a1 | b1)
                new[key] = new.get(key, 0) + p*w
        states = new
    require(sum(states.values()) == 1, "hypergeometric normalization")
    if extra is not None:
        require(sum(p*z for (u,z),p in states.items()) == F(extra[0],K),
                "slot marginal")
    return states


def options(assign, block):
    old = sorted(key for key in assign if key[0] == block)
    return old + [(block, len(old))]


def expected(f, outcomes, fixed=0):
    return sum(p*f[s | fixed] for (s, z), p in outcomes.items())


def independent(f, groups, fixed=0):
    masses = {fixed: F(1)}
    for mask, p in groups:
        if not mask or not p:
            continue
        out = {}
        for s, w in masses.items():
            out[s] = out.get(s, 0) + w*(1-p)
            t = s | mask
            out[t] = out.get(t, 0) + w*p
        masses = out
    return sum(p*f[s] for s, p in masses.items())


def totals(x):
    return [sum(x[i] for i in elements(s)) for s in range(1 << len(x))]


def round_small(f, rank, groups):
    """Tiny-instance pipage replay. All rank slacks are checked directly."""
    n = len(f).bit_length() - 1
    x = []
    for i in range(n):
        miss = F(1)
        for mask, p in groups:
            if mask & (1 << i):
                miss *= 1-p
        x.append(1-miss)
    require(all(t <= r for t,r in zip(totals(x),rank)), "product feasibility")
    require(all(K**H % p.denominator == 0 for p in x), "common grid")
    capacity = rank[-1]
    left = capacity - sum(x)
    for i in range(n, n+capacity):
        p = min(F(1), left)
        x.append(p)
        groups.append((1 << i, p))
        left -= p
    require(not left, "dummy fill")
    original = (1 << n)-1
    rank = [min(capacity, rank[s & original]+(s >> n).bit_count())
            for s in range(1 << len(x))]
    f = [f[s & original] for s in range(len(rank))]
    before = independent(f, groups)
    exposed = set()

    def rec(part):
        fractional = [i for i in elements(part) if 0 < x[i] < 1]
        if not fractional:
            return
        require(len(fractional) >= 2, "integral part mass")
        fractional.sort(key=lambda i: i not in exposed)
        i,j = fractional[:2]
        for k in (i, j):
            if k not in exposed:
                old = independent(f, groups)
                groups[:] = [(s & ~(1 << k), w) for s,w in groups]
                groups.append((1 << k, x[k]))
                exposed.add(k)
                require(independent(f, groups) >= old, "decoupling")
        prior = independent(f, groups)
        mass = totals(x)
        require(all(t <= r for t,r in zip(mass,rank)), "base feasibility")
        rest = [(s,w) for s,w in groups if s not in (1 << i, 1 << j)]
        ends = []
        for u,v in ((i,j),(j,i)):
            step, split = min((r-mass[s], s) for s,r in enumerate(rank)
                              if (s >> u)&1 and not (s >> v)&1)
            a, b = x[u]+step, x[v]-step
            require(0 <= b <= 1 and 0 <= a <= 1, "exchange endpoints")
            trial = rest + [(1 << u, a), (1 << v, b)]
            ends.append((independent(f, trial), split, u, v, a, b, trial))
        gain, split, u, v, x1, x2, choice = max(ends, key=lambda e:e[0])
        x[u], x[v] = x1, x2
        groups[:] = choice
        require(gain >= prior, "pipage convexity")
        require(sum(x[k] for k in elements(split)) == rank[split], "tight cut")
        sides = (part & split, part & ~split)
        for side in sorted(sides, key=int.bit_count):
            require(side and side != part, "proper split")
            rec(side)

    rec(len(rank)-1)
    result = sum(1 << i for i,t in enumerate(x) if t == 1)
    require(result.bit_count() == rank[result] == capacity, "integral base")
    require(f[result] >= before, "lossless product rounding")
    return result & original


def replay(f, rank, x):
    n = len(x)
    all_bits = (1 << n)-1
    d = F(1,Q)
    require(all(t <= r for t,r in zip(totals(x),rank)), "feasible state")
    large = sorted((i for i in range(n) if x[i] >= d),
                   key=lambda i:x[i]*(1-x[i]))
    small = [i for i in range(n) if x[i] < d]
    small_mask = sum(1 << i for i in small)
    units = [0]*n
    for i in large:
        p = x[i]/(1+x[i])
        units[i] = -((-K*p)//1)
        require(p <= F(units[i], K) <= x[i], "large reservation")
    g = [F(0)]*n
    slots = {}
    charges = []
    while True:
        candidates = []
        for i in small:
            if units[i] == H:
                continue
            units[i] += 1
            possible = all(t <= K*r for t,r in zip(totals(units),rank))
            units[i] -= 1
            if possible:
                candidates.append(i)
        if not candidates:
            break
        best = (F(0), None, None)
        for key in options(slots, 1):
            law = distribution(slots, key)
            for i in candidates:
                delta = sum(p*(f[s | (1 << i)]-f[s])
                            for (s,z),p in law.items() if z)
                if delta > best[0]:
                    best = (delta, i, key)
        delta, i, key = best
        if not delta:
            break
        charges.append(delta)
        units[i] += 1
        slots[key] = slots.get(key, 0) | (1 << i)
    law = distribution(slots)
    small_value = expected(f, law)
    require(small_value == f[0] + sum(charges), "telescoping gains")
    for i in small:
        g[i] = max(F(0), expected(f, law, 1 << i)-small_value)
        require(sum(p for (s,z),p in law.items() if (s >> i)&1) <= d,
                "small image cap")
    cost = dot(g,x)
    require(cost <= sum(charges), "small greedy charging")
    for v in set(g) - {F(0)}:
        require(K*sum(x[i] for i in small if g[i] >= v)
                <= sum(1 for c in charges if K*c >= v), "threshold accounting")
    contexts = [expected(f, law, o & ~small_mask) for o in range(1 << n)]
    remain = all_bits ^ small_mask
    for i in large:
        bit = 1 << i
        remain ^= bit
        mu = x[i]*(1-x[i])
        choices = []
        for key in [None] + options(slots, units[i]):
            score, field = F(0), F(0)
            for (s,z), weight in distribution(slots, key).items():
                lower = f[s | bit] - f[s]
                upper = f[s | remain | bit] - f[s | remain]
                field += weight*((1-z)*lower+z*upper)
                score += weight*(x[i]*(1-z)*lower-(1-x[i])*z*upper
                                 -z*lower+mu*(1-z)*upper)
            choices.append((score, field, key))
        score, g[i], key = min(choices, key=lambda t:t[0])
        require(score <= 0, "observable comparison")
        if key is not None:
            slots[key] = slots.get(key, 0) | bit
    value = expected(f, distribution(slots))
    groups = [(mask,F(j,K)) for (j,k),mask in slots.items()]
    prod = independent(f,groups)
    require(prod >= (1-d)*value, "fixed counts to product")
    output = round_small(f,rank,groups)
    require(f[output] >= prod and output.bit_count() == rank[output],
            "rounded independent set")
    for o, val in enumerate(f):
        linear = sum(g[i] for i in elements(o)) - dot(x, g)
        small_linear = sum(g[i] for i in elements(o & small_mask)) - cost
        require((1-d)*val <= contexts[o]+small_linear+cost,
                "small comparator")
        require(contexts[o] <= F(9,4)*value-small_value+linear-small_linear,
                "large comparator")
        require((1-d)*val <= F(9,4)*value + linear - f[0],
                "full pointwise inequality")
    return g, output


def instance_checks():
    n = 5
    size = 1 << n
    uniform = [min(2,s.bit_count()) for s in range(size)]
    partition = [int(bool(s & 3))+min(2,(s >> 2).bit_count()) for s in range(size)]
    # Binary matroid with two triangles sharing element 0.
    columns = (1,2,3,4,5)
    binary = []
    for s in range(size):
        span = {0}
        for i in elements(s):
            span |= {v ^ columns[i] for v in span}
        binary.append(len(span).bit_length()-1)
    objectives = []
    for edges in ([(5, 1, 2), (7, 2, 1), (6, 12, 3), (9, 19, 28)],
                  [(3, 10, 1), (4, 5, 2), (11, 16, 8), (9, 8, 16)],
                  [(19, 1, 28), (5, 4, 16), (13, 2, 1), (8, 16, 3)]):
        objectives.append([sum(w * int(bool(a & s) and bool(b & ~s))
                               for w,a,b in edges) for s in range(size)])
    objectives.append([3 + 2*binary[s] + 4*min(s.bit_count(), 2)
                       - 2*s.bit_count() for s in range(size)])
    objectives.append([6 + 4*s.bit_count() - s.bit_count()**2 for s in range(size)])
    states = [(uniform,(3,6,12,15,12)), (uniform,(8,8,8,8,8)),
              (partition,(16,8,1,7,23)), (binary,(9,15,13,4,1)),
              (binary,(22,9,8,3,7)), (uniform,(0,0,24,8,16))]
    for f in objectives:
        check_submodular(f,n)
        for rank, nums in states:
            replay(f, rank, [F(a,24) for a in nums])
    # A second placement loses value on one outcome and wins in mean.
    # Deleting that negative marginal pointwise would be invalid.
    f = [0, 7, 3, 0]
    check_submodular(f,2)
    old = [(0,F(3,4)), (2,F(1,4))]
    require(f[3]-f[2] < 0 and f[3]-f[3] == 0, "negative becomes zero")
    gain = sum(p*(f[s | 1]-f[s]) for s,p in old)
    require(gain == F(9,2) and gain > 0, "expected marginal drops")
    # Exhaustive directed cut replays with every three-element tail and head.
    for a,b in product(range(8),repeat=2):
        f = cut(3,a,b)
        replay(f, [min(1,s.bit_count()) for s in range(8)],
               [F(1,6), F(1,3), F(1,2)])
    print("Comparison and rounding replays", len(objectives)*len(states)+64)


def trajectory():
    # Entire q=3 run, using the exact projector on the rank 1 simplex.
    f, rank = [1, 11, 7, 0], [0, 1, 1, 1]
    n, M = 2, max(f)
    G2 = n**3
    d = F(1,Q)
    step = d/G2
    T = 2*n*G2*Q**2
    x = [F(0),F(0)]
    regret, best = F(0), 0
    visited = set()
    for _ in range(T):
        g, out = replay(f,rank,x)
        v = [a/M for a in g]
        require(dot(v,v) <= G2, "norm bound")
        best = max(best, f[out])
        regret += v[0] - dot(v,x)
        visited.add(sum(t >= d for t in x))
        z = [a+step*b for a,b in zip(x,v)]
        x = [max(a,F(0)) for a in z]
        if sum(x) > 1:
            t = max(F(0),min(F(1),(1+z[0]-z[1])/2))
            x = [t,1-t]
        w = [a-b for a,b in zip(z,x)]
        require(max([0]+w) <= dot(w,x), "projection gap")
    require(regret <= T*d, "regret replay")
    require(best >= F(4,9)*(1-d)*(1-2*d)*M, "trajectory guarantee")
    require(len(visited) >= 2, "threshold crossing")
    print("Projected rounds", T, "best value", best, "optimum", M)


def rank_and_coupling_checks():
    # Conditional deletion and addition probabilities without the variance bound.
    for j in range(1, K):
        a = SLOTS*j//K
        prob = F(j,K)
        law = [comb(SLOTS,k)*prob**k*(1-prob)**(SLOTS-k)
               for k in range(SLOTS+1)]
        require(sum(law)==1 and sum(k*p for k,p in enumerate(law))==a, "binomial")
        loss = sum(p*max(0,a-k) for k,p in enumerate(law))
        extra = sum(p*max(0,k-a) for k,p in enumerate(law))
        require(loss == extra and loss/a <= F(1,2*Q), "deletion")
        require(extra/(SLOTS-a) <= F(1,2*Q), "addition")
        if j==1:
            require(H*extra/(SLOTS-a) <= F(1,2*Q), "duplicate union bound")
    # Integer minimization via Section 6.1, with exact comparison to brute force.
    # Scale the iterates by the inverse step so all updates are integral.
    n = 4
    for units in product(range(4), repeat=n):
        loads = totals(units)
        table = [2*(min(1,(s&3).bit_count())+min(1,(s>>2).bit_count()))-load
                 for s,load in enumerate(loads)]
        scale = 1+4*n*max(map(abs,table))**2
        y = [0]*n
        best = table[0]
        for _ in range(1+n*scale):
            previous = 0
            slopes = [0]*n
            for i in sorted(range(n),key=lambda j:-y[j]):
                nxt = previous | (1 << i)
                best = min(best,table[nxt])
                slopes[i] = table[nxt]-table[previous]
                previous = nxt
            # The known minimum is used to shorten this test only.
            if best == min(table):
                break
            y = [min(scale,max(0,t-v)) for t,v in zip(y,slopes)]
        require(best == min(table), "integer submodular minimization")


def main():
    algorithm_certificate()
    hardness_certificate()
    discrete_checks()
    rank_and_coupling_checks()
    instance_checks()
    trajectory()
    print("Checks", checks, "with 0 failures")
    # Linux VmHWM measures this image, excluding a launcher before exec.
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    try:
        with open("/proc/self/status", encoding="ascii") as status:
            for line in status:
                if line.startswith("VmHWM:"):
                    peak = int(line.split()[1])
                    break
    except OSError:
        pass
    print("Peak RSS", peak, "KiB")


if __name__ == "__main__":
    main()
