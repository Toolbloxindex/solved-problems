#!/usr/bin/env python3
"""Offline exact checks for paper.pdf. Python 3.9+ on Linux, stdlib only."""
import resource

# A hard limit on virtual address space also bounds resident process memory.
CAP = 235_000_000
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
cap = min([CAP] + [v for v in (soft, hard) if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


# The calculation below is independent of the cube search.
def asymptotic_coefficient():
    """Enclose the nonlogarithmic coefficient of 1/k by rationals."""
    def atan_bounds(r):
        # Alternating sums through indices 11 and 12.
        low = sum(Q((-1)**i, (2*i+1)*r**(2*i+1)) for i in range(12))
        return low, low + Q(1, 25*r**25)

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    require(3 < pi_lo < pi_hi < 4, 'pi')

    def reduced_log(y):
        require(1 <= y <= 2, 'log range')
        z = (y-1)/(y+1)
        low = sum(2*z**(2*i+1)/(2*i+1) for i in range(12))
        return low, low + 2*z**25/(25*(1-z*z))

    l2, u2 = reduced_log(Q(2))

    def integer_log(n):
        k = n.bit_length()-1
        lo, hi = reduced_log(Q(n, 2**k))
        return k*l2+lo, k*u2+hi

    base = 10**18
    cut = 4096
    lower = upper = 0
    for n in range(2, cut+1):
        lo, hi = integer_log(n)
        lower += (base*lo) // (n*n)
        upper += (base*hi) // (n*n) + 1
    zlo = Q(lower, base) + (1+integer_log(cut+1)[0])/(cut+1)
    zhi = Q(upper, base) + (1+integer_log(cut)[1])/cut
    # log(2*pi^2) = 4 log(2) + log(pi^2/8).
    lo = (1+4*l2+reduced_log(pi_lo**2/8)[0])/6 + 2*zlo/pi_hi**2 - Q(1, 8)
    hi = (1+4*u2+reduced_log(pi_hi**2/8)[1])/6 + 2*zhi/pi_lo**2 - Q(1, 8)
    require(Q('0.72875477') < lo < hi < Q('0.72875488'), 'asymptotic constant')
    print('0.72875477 < coefficient of 1/k after log(k)/(6k) < 0.72875488')


def harper(n):
    return sum(comb(j, j // 2) for j in range(n))


def lex_data(n):
    """Compute closed neighborhoods directly in simplicial order."""
    seen = set()
    order = [s for t in range(n + 1) for s in combinations(range(n), t)]
    boundary = [0]
    for i, s in enumerate(order, 1):
        mask = sum(1 << x for x in s)
        seen.add(mask)
        seen.update(mask ^ (1 << x) for x in range(n))
        boundary.append(len(seen) - i)
    require(max(boundary) == harper(n), 'base peak')
    return order, boundary


def small_exclusion(n, target):
    """Bits of B are exactly the sums seen so far. Reserve enough final slots."""
    visits = [0] * (n + 1)
    limit = harper(n)

    def visit(last, B, used):
        visits[used] += 1
        require(used < n, 'unexpected small integer solution')
        for x in range(last + 1, limit - (n - used) + 2):
            new = B << x
            if B & new == 0:
                visit(x, B | new, used + 1)

    visit(0, 1, 0)
    require(visits == target, 'unexpected traversal counts')
    print('small cube', n, visits)


def has_realization_at_11(word, d):
    # word is indexed from 1. Its value at 11 is 1, so index 1 must
    # occur in the top four, index 0 must be absent.
    require(word[11] == 1, 'singleton block')
    for A in ((1,), (1, 2), (1, 3), (1, 2, 3)):
        for B in combinations(range(4), len(A)):
            u = 11 + sum(d[i] for i in A) - sum(d[i] for i in B)
            if 1 <= u <= 49 and word[u] != min(B):
                break
        else:
            return True
    return False


def enumerate_words(blocks, d):
    """Cover from the right, enforcing all single replacements in the window."""
    word = [None] * 50

    def search(block_no, uncovered, counts):
        if not uncovered:
            require(not any(counts), 'block multiplicities not exhausted')
            if block_no == len(blocks):
                require(None not in word[1:], 'incomplete word')
                require(not has_realization_at_11(word, d), 'surviving word')
                return 1
            a, b, histogram = blocks[block_no]
            return search(block_no + 1, set(range(a + 1, b + 1)), list(histogram))
        j = max(uncovered)
        total = 0
        for m in range(1, 5):
            if not counts[m] or counts[0] < m - 1:
                continue
            tile = {j - d[i] for i in range(m)}
            if not tile <= uncovered:
                continue
            # Every other covered site is forbidden as a tile maximum.
            need = {u: 0 for u in tile}
            need[j] = m
            if m < 4:
                for i in range(m):
                    u = j + d[m] - d[i]
                    if u <= 49:
                        need[u] = i
            if any(word[u] is not None and word[u] != v for u, v in need.items()):
                continue
            fresh = [u for u in need if word[u] is None]
            for u in fresh:
                word[u] = need[u]
            left = counts.copy()
            left[m] -= 1
            left[0] -= m - 1
            total += search(block_no, uncovered - tile, left)
            for u in fresh:
                word[u] = None
        return total

    return search(0, set(), [])


def distinct_sums():
    cuts = (0, 1, 3, 4, 10, 11, 13, 14, 35, 36, 38, 39, 45, 46, 48, 49)
    hist = {1: (0, 1, 0, 0, 0), 2: (1, 0, 1, 0, 0),
            6: (3, 1, 1, 1, 0), 21: (10, 5, 3, 2, 1)}
    blocks = [(a, b, hist[b - a]) for a, b in zip(cuts, cuts[1:])]
    for n, r in ((6, 14), (7, 36), (8, 65), (9, 158)):
        order, boundary = lex_data(n)
        require(boundary[r] == harper(n), 'critical prefix')
        W = 2**n + 1 - 2*r - harper(n)
        require(2*n <= W < harper(n), 'reflection margin')
        if n < 8:
            continue
        require(all(boundary[r + t] == harper(n) for t in cuts), 'cuts')
        if n == 9:
            require(all(len(s) == 4 for s in order[r-1:r+49]), 'lift level')
        for a, b, counts in blocks:
            h = Counter(n - 1 - max(s) for s in order[r+a:r+b])
            require(h == Counter({j: c for j, c in enumerate(counts) if c}), 'histogram')
    small_exclusion(6, [1, 18, 171, 1050, 3642, 3031, 0])
    small_exclusion(7, [1, 37, 703, 8778, 72123, 286264, 138975, 0])
    leaves = {}
    for d2 in range(2, 6):
        for d3 in range(d2 + 1, 21):
            count = enumerate_words(blocks, (0, 1, d2, d3))
            if count:
                leaves[d2, d3] = count
    require(leaves == {(2, 8): 15, (2, 11): 2, (2, 14): 2}, 'word counts')
    print('cube patterns before the last test', leaves, 'survivors 0')
    for n, example in [
            (10, [148, 225, 265, 285, 296, 302, 305, 307, 308, 309]),
            (11, [285, 433, 510, 550, 570, 581, 587, 590, 592, 593, 594]),
            (12, [554, 845, 993, 1069, 1108, 1130, 1141, 1145, 1147, 1149, 1152, 1157])]:
        S = {0}
        for a in example:
            S = S | {s + a for s in S}
        require(len(S) == 2**n and len(example) == n, 'example')
        print('n', n, 'proved floor', harper(n)+1, 'witness', max(example))


# Exact certificates. The coefficients define integer weights by floors only.
N = 2048
C = {
 3: (10063570538, -312528582, -7191192, -200548, -5711, -163, -5),
 4: (10159192198, -468931334, -11148480, -319089, -9272, -269, -8),
 5: (10264906454, -606277433, -14555731, -420675, -12332, -360, -10),
 6: (10371496144, -728257179, -17482668, -506684, -14912, -437, -13),
 7: (10475163856, -837963978, -20018511, -579897, -17092, -503, -15),
 8: (10574421207, -937714342, -22238347, -642819, -18952, -558, -16),
}

# k, lower/upper (10^-8), odd/even sigma ceiling (10^-7),
# prior lower/upper (10^-5), prior odd/even ceilings (10^-5).
ROWS = [
    (3, 42803748, 42821397, 19477800, 20931650, 42415, 42885, 195134, 209635),
    (4, 35164273, 35179001, 23614575, 25222615, 34981, 35240, 236322, 252391),
    (5, 30380370, 30393262, 27660919, 29347895, 30236, 30451, 276756, 293619),
    (6, 27057684, 27069291, 31650744, 33383449, 26947, 27124, 316626, 333949),
    (7, 24590825, 24601469, 35600883, 37362408, 24501, 24653, 356109, 373722),
    (8, 22672343, 22682236, 39521218, 41302044, 22589, 22735, 395578, 413378),
]


def weights(k):
    B = 10**18
    r = [B]
    for i in range(N):
        r.append(r[-1] * (k*i + 1) // (k*(i+1)))
    w = []
    for i in range(N+1):
        z = B * (N*N - 8*i*(N-i)) // (N*N)
        a, b = B, z
        v = 0
        for c in C[k]:
            v += c*a
            a, b = b, 2*z*b // B - a
        w.append(r[i] * r[N-i] * v * 10**13 // (B**3 * 10**10))
    require(min(w) > 0 and w[::-1] == w, 'invalid weights')
    return w


def euler(k, t):
    return sum((-1)**i * comb(2*k, i) * (t-i)**(2*k-1) for i in range(t))


def exact_interval(k):
    w = weights(k)
    S = sum(w)
    power = 2*k-1
    width = (power*S.bit_length() + 7) // 8
    require(S**power < 1 << (8*width), 'carry bound')
    x = int.from_bytes(b''.join(a.to_bytes(width, 'little') for a in w), 'little')
    data = (x**power).to_bytes(width*(N*power+1), 'little')

    def coefficient(i):
        j = ((k-1)*N+i)*width
        return int.from_bytes(data[j:j+width], 'little')

    row = [coefficient(i) for i in range(1-k, N+k)]
    require(row == row[::-1], 'power symmetry')
    low = min(row[k-1:k+N])
    E = [sum(w[i]*row[t-1+i] for i in range(N+1)) for t in range(1, 2*k)]
    require(E == E[::-1] and E[k-1] >= low*S > 0, 'energy consistency')
    L = Q(N * low**(2*k), E[k-1]**power)
    A = [euler(k, t) for t in range(1, 2*k)]
    require(min(A) > 0 and A == A[::-1] and sum(A) == factorial(power), 'Eulerian row')
    U = Q((N+1)*sum(a*b for a, b in zip(A, E)), factorial(power)*S**(2*k))
    return L, U


def sidon():
    for k, lo, hi, odd, even, old_l, old_u, old_o, old_e in ROWS:
        L, U = exact_interval(k)
        l, u = Q(lo, 10**8), Q(hi, 10**8)
        require(Q(old_l, 10**5) < l < L <= U < u < Q(old_u, 10**5), 'interval')
        for h, top, old in ((2*k-1, odd, old_o), (2*k, even, old_e)):
            q = Q(top, 10**7)
            require(q**h * l > factorial(k)*factorial(h-k), 'root comparison')
            require(q < Q(old, 10**5), 'prior comparison')
        print(f'k={k}   0.{lo:08d} < M_k < 0.{hi:08d}   sigma ceilings / 10^7', odd, even)
    m2 = Q(57463960715151959, 10**17)
    require(m2 * Q('1.515462')**3 > 2 and m2 * Q('1.624300')**4 > 4,
            'conditional k=2 arithmetic')


if __name__ == '__main__':
    distinct_sums()
    asymptotic_coefficient()
    sidon()
    print('RLIMIT_AS bytes', cap, 'peak RSS KiB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print('PASS, 0 failures')
