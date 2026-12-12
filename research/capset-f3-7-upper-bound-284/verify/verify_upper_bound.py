"""Exact certificate for a(7) <= 284. Run with ordinary Python 3.10+."""
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are checked")


def profiles(n, m):
    return [(x, y, n-x-y)
            for x in range((n+2)//3, min(n, m)+1)
            for y in range((n-x+1)//2, min(x, n-x)+1)]


def moments(t):
    x, y, z = t
    n = x+y+z
    return (3*(x*x+y*y+z*z)-n*n, (3*x-n)*(3*y-n)*(3*z-n))


def target(n, q):
    return n*(q-n), n*(q-n*n)


def compare(t, q):
    s, u = moments(t)
    S, U = target(sum(t), q)
    return u*S-s*U


def forced(n, q, m):
    # Some nonconstant direction has u/s <= U/S.
    return [t for t in profiles(n, m) if moments(t)[0] and compare(t, q) <= 0]


def minimum_cases(n, q, m):
    limit = max(t[2] for t in forced(n, q, m))
    return {t for t in profiles(n, m) if t[2] <= limit}


def small_bounds():
    # A line contains at most two points of a cap.
    assert not forced(5, 9, 2)
    assert not forced(10, 27, 4)
    p = (9, 9, 3)
    assert forced(21, 81, 9) == [p] and compare(p, 81) == 0
    assert Fraction(target(21, 81)[0], moments(p)[0]) == Fraction(35, 2)
    assert forced(20, 81, 9) == [(9, 9, 2)]
    assert forced(19, 81, 9) == [(8, 8, 3), (9, 8, 2), (9, 9, 1)]
    print("Dimensions 2, 3, 4 bounded by 4, 9, 20", flush=True)


# Four digits, most significant digit first. The last three index F_3^3.
V = [tuple(i//k % 3 for k in (27, 9, 3, 1)) for i in range(81)]
Z = [[sum(((-x-y) % 3)*k for x, y, k in zip(u, v, (27, 9, 3, 1)))
      for v in V] for u in V]
bit = [1 << i for i in range(81)]
full = (1 << 81)-1


def items(mask):
    while mask:
        p = mask & -mask
        yield p.bit_length()-1
        mask ^= p


def caps3(mask, n, chosen=()):
    if n == 0:
        yield chosen
        return
    while mask.bit_count() >= n:
        p = mask & -mask
        x = p.bit_length()-1
        mask ^= p
        rest = mask
        for y in chosen:
            rest &= ~bit[Z[x][y]]
        yield from caps3(rest, n-1, chosen+(x,))


def normalized4(a, b, c, lists):
    # Layer 0 contains an affine frame. Layer 1 contains the origin of F_3^3.
    for A in lists[a]:
        if not {1, 3, 9}.issubset(A):
            continue
        bad = [sum(bit[Z[x][y]] for x in A) for y in range(27)]
        for B in lists[b]:
            mask = (1 << 27)-1
            for y in B:
                mask &= ~bad[y]
                if mask.bit_count() < c:
                    break
            else:
                for C in caps3(mask, c):
                    yield frozenset(A + tuple(27+i for i in B) + tuple(54+i for i in C))


def form(v):
    a, b, c, d = v
    return (a*a+b*b+c*c-d*d) % 3


Q = {i for i in range(1, 81) if form(V[i]) == 0}
hole = min(Q)


def copies():
    # Construct explicit invertible affine images of Q. Only coverage matters.
    for w in V[1:]:
        levels = [[i for i in Q if sum(a*b for a, b in zip(w, V[i])) % 3 == r]
                  for r in (1, 2)]
        if list(map(len, levels)) == [9, 9]:
            break
    L, R = levels
    assert len(L) == len(R) == 9
    found = set()

    def extend(images, choices):
        if not choices:
            found.add(frozenset(i for i, v in enumerate(images) if v in Q))
            return
        o = images[0]
        for b in choices[0]:
            if b in images:
                continue
            # Adjoin translates by b-o and o-b to this affine subspace.
            bigger = images+[Z[Z[v][b]][o] for v in images]+[Z[Z[v][o]][b] for v in images]
            assert len(set(bigger)) == len(bigger)
            extend(bigger, choices[1:])

    for o in L:
        extend([o], [L, L, L, R])
    return found


def reflections(A):
    # Linear generators. Check each permutation and its action on the actual set.
    gen = []
    for a in V:
        q = form(a)
        if q == 0:
            continue
        perm = []
        for u in V:
            t = q*(sum(x*y for x, y in zip(u, a))-2*u[3]*a[3]) % 3
            perm.append(sum(((x+t*y) % 3)*k for x, y, k in zip(u, a, (27, 9, 3, 1))))
        if {perm[x] for x in A} == A:
            assert len(set(perm)) == 81 and perm[0] == 0
            assert all(perm[Z[x][y]] == Z[perm[x]][perm[y]] for x in range(81) for y in range(81))
            gen.append(perm)
    return gen


def closure(x, gen):
    seen = {x}
    todo = [x]
    for v in todo:
        for p in gen:
            if p[v] not in seen:
                todo.append(p[v])
                seen.add(p[v])
    return seen


def classify4():
    assert len(Q) == 20
    assert 0 not in Q and {Z[0][x] for x in Q} == Q
    assert all(x == y or Z[x][y] not in Q for x in Q for y in Q)
    assert closure(hole, reflections(Q)) == Q
    images = copies()
    subsets = {s-{x} for s in images for x in s}
    lists = {n: [s for s in caps3((1 << 27)-1, n) if 0 in s] for n in (8, 9)}
    assert list(map(len, lists.values())) == [18720, 702]
    for t, expected in [((9, 9, 2), 162), ((9, 9, 1), 324),
                        ((9, 8, 2), 1296), ((8, 8, 3), 0)]:
        n = 0
        for S in normalized4(*t, lists):
            assert S in (images if sum(t) == 20 else subsets)
            n += 1
        assert n == expected
        print("Normalized 4-dimensional caps", t, n, flush=True)


def has_cap(mask, n, fixed=0, center=None):
    # Branch on the first point omitted from a contained line.
    if mask.bit_count() < n:
        return False
    rest = mask
    for x in items(mask):
        rest ^= bit[x]
        for y in items(rest):
            z = Z[x][y]
            if rest & bit[z]:
                if mask.bit_count() == n:
                    return False
                for v in (x, y, z):
                    remove = bit[v]
                    if center is not None:
                        remove |= bit[Z[center][v]]
                    if fixed & remove:
                        continue
                    if has_cap(mask & ~remove, n, fixed, center):
                        return True
                    fixed |= remove
                return False
    return True


def has_twenty(mask):
    # Every 20-cap is centrally symmetric by classify4.
    for o in range(81):
        M = mask & ~bit[o]
        P = sum(bit[x] for x in items(M) if M & bit[Z[o][x]])
        if P.bit_count() >= 20 and has_cap(P, 20, center=o):
            return True
    return False


def glue44(t):
    a, b, c = t
    assert c >= 2
    A = Q if a == 20 else Q-{hole}
    assert a == len(A)
    allow = [full ^ sum(bit[Z[x][y]] for y in A) for x in range(81)]
    # Undirected differences, ordered by orbit size for efficiency.
    gen = reflections(A)+[Z[0]]
    left = set(range(1, 81))
    orbits = []
    while left:
        D = closure(min(left), gen)
        assert D <= left
        left -= D
        orbits.append(D)
    adj = [full ^ bit[x] for x in range(81)]
    reached = 0

    def fill(C, mask, available):
        nonlocal reached
        if available.bit_count() < b:
            return
        if len(C) == c:
            reached += 1
            assert not (has_twenty(available) if b == 20 else has_cap(available, b))
            return
        if available.bit_count() <= b+1 and not has_cap(available, b):
            return
        for x in items(mask):
            B = available & allow[x]
            if B.bit_count() >= b:
                blocked = sum(bit[Z[x][y]] for y in C)
                fill(C+(x,), mask & adj[x] & (-2 << x) & ~blocked, B)

    for D in sorted(orbits, key=len, reverse=True):
        i = min(D)
        fill((0, i), adj[0] & adj[i] & ~bit[Z[0][i]], allow[0] & allow[i])
        for x in range(81):
            adj[x] &= ~sum(bit[Z[0][Z[x][y]]] for y in D)
    print("Excluded in dimension 5", t, "final masks", reached, flush=True)


def dimension5():
    for t in profiles(44, 20):
        if t[2] < 8:
            glue44(t)
    # Delete one point from the smallest nonempty layer of a 45-cap.
    candidates = [t for t in profiles(45, 20) if t[2] >= 9]
    assert all(compare(t, 243) >= 0 for t in candidates)
    assert {t for t in candidates if compare(t, 243) == 0} == set(P45)
    assert Fraction(target(45, 243)[0], moments(P45[0])[0]) == 55
    exclude_next(46, 20, P45)
    print("45-cap profiles established, 46 excluded", flush=True)


def exclude_next(n, m, allowed):
    # For every direction all possible deletions must obey the previous theorem.
    for t in profiles(n, m):
        assert any(tuple(sorted([x-(i == j) for j, x in enumerate(t)], reverse=True))
                   not in allowed for i in range(3) if t[i])


P45 = [(18, 18, 9), (15, 15, 15)]
P112 = [(45, 45, 22), (40, 36, 36)]


def desc(t):
    return tuple(sorted(t, reverse=True))


def allowed(n, m):
    if m == 20 and n == 44:
        return [t for t in profiles(n, m) if t[2] >= 8]
    if m == 20 and n == 45:
        return P45
    if m == 45 and n == 112:
        return P112
    return profiles(n, m)


def mixed(A, B, C):
    # The three directions other than the original one in a pencil.
    return [desc(A[i]+B[(i+j) % 3]+C[(2*i+j) % 3] for i in range(3)) for j in range(3)]


def matrices(t, m, M):
    # A and B have the usual signs. The index of C is negated.
    a, b, c = t
    rows = {n: set(allowed(n, m)) for n in range(c, M+1)}
    # good[x,y] has bit z if the line (x,y,z) may be a slice.
    good = {(x, y): sum(bit[z] for z in range(m+1)
                        if desc((x, y, z)) in rows.get(x+y+z, ()))
            for x in range(m+1) for y in range(m+1)}
    Bs = {(u, v, w) for u, v, w in rows[b]} | {(u, w, v) for u, v, w in rows[b]}
    for A in rows[a]:
        for B in Bs:
            P, Q1, R = [good[A[0], B[k]] & good[A[1], B[k-1]] & good[A[2], B[k-2]]
                        for k in range(3)]
            if not (P and Q1 and R):
                continue
            v = [sum(A[i]*B[(k-i) % 3] for i in range(3)) for k in range(3)]
            # With z=c-x-y, T is affine in x and y.
            u0, u1, u2 = 3*v[2]*c-a*b*c, 3*(v[0]-v[2]), 3*(v[1]-v[2])
            for x in items(P):
                for y in items(Q1):
                    z = c-x-y
                    if 0 <= z <= m and R & bit[z] and desc((x, y, z)) in rows[c]:
                        yield A, B, (x, y, z), u0+u1*x+u2*y


def pencil112():
    # Always take a direction of type K. There are exactly 55 high A rows.
    K, L = P112
    high, flat = P45
    assert 55*(-810) == -45*45*22
    found = set()
    for A, B, C, T in matrices(K, 20, 45):
        if A == high:
            assert T >= -810
            if T == -810:
                assert desc(B) == high
                assert sorted(mixed(A, B, C)) == [L, L, K]
                found.add(high)
        else:
            assert A == flat and T == 0
            if desc(B) == flat:
                D, E, F = mixed(A, B, C)
                assert D == E == F and D != K
                found.add(flat)
    assert found == set(P45)
    # The 55 high B rows have already been used by the 55 high A rows.
    assert 2*(55+1) > 45
    assert (3**6-1)//2-56 == 308
    for i in range(2):
        assert 56*moments(K)[i]+308*moments(L)[i] == target(112, 729)[i]


# Each list is in the order S(A), U(A), S(B), U(B), S(C), U(C), T.
# A tuple of three lists gives outer weights, inner weights and the values
# of f on profiles(111,45), ordered by increasing first and second entries.
CERT = {
    (45, 44, 22): [-57098765, -7544582, 12847222, 1273148, 0, 0, 2777778],
    (45, 43, 23): [-60856101, -7544582, 7573788, 443885, 5006711, 195934, 2718796],
    (44, 44, 23): [18845523, 1457979, 18845523, 1457979, 2046366, -175177, 2717391],
    (45, 42, 24): [-62399151, -7544582, 5814124, 320016, 5814124, 474416, 2667549],
    (44, 43, 24): [14535596, 1114617, 9291464, 513333, 6228159, 321824, 2664729],
    (45, 44, 23): [-61683105, -7544582, 18266908, 1715982, 0, 0, 2657005],
    (45, 43, 24): [-61459067, -7544582, 4159678, 243791, 6253230, 521102, 2605512],
    (44, 44, 24): [15023798, 1335310, 15023798, 1335310, 7340038, -306226, 2604167],
    (112, 112, 61): [-26337115, -1158421, -26337115, -1150418, 393891, -12481, 475703],
    (112, 111, 62): [-26337115, -1203557, 4454181, 164246, 1289270, 35973, 472246],
    (112, 110, 63): [-26337115, -1206774, 3918295, 131437, 835913, 18635, 468975],
    (111, 111, 63): ([21048268, 578496, 21048268, 578496, 2110218, 22863, 468937], [-67901235, -3361599, -67901235, -3361599, -42747400, -2117697, -7198552], [1543336910, 1417047300, 1195706886, 1133229272, 1042398905, 764194451, 313387437, 576761611, 426339684, 128840650, -243682625, -489592539, -77803407, -120500450, 175420108, -308361888, -660905908, -981041844, -1507151424, -1235299966, -947287842, -1181550229, -1174846015, -1353672786, -1701980702, -2140386859, -2645521215, -2433232507, -2342284488, -2119417832, -2031412860, -2098934669, -2309120601, -2595564342, -2896193944, -3268708142, -3723250468, -3220949338, -3369907971, -3230606444, -3216827495, -3328571123, -3482663198, -3648212131, -3796756691, -3987649698, -4250499569, -4568560544, -5000000000, -4933020644, -4772426766, -4707351261, 5000000000, 5000000000, -4851762443, -4821222163, -4832753746, -4807551002, -4854006478, -4925668855, -5000000000]),
    (112, 109, 64): [-26337115, -1189692, 3618170, 123334, 1653688, 45503, 465883],
    (111, 110, 64): ([21090369, 583058, 3994420, 110634, 2459804, 42266, 465807], [-67901235, -3266866, -67901235, -3266866, -45345872, -1911603, -7758133], [1555370451, 1430225655, 1208626368, 1147053500, 1051996428, 766825213, 291539853, 579311770, 420682770, 103424770, -176868602, -523599509, -209427607, -272999535, -463715320, -488930652, -688327903, -1004731686, -1438593553, -1314221704, -1232557502, -1122580449, -1203846834, -1411563884, -1664525361, -2041408182, -2533895483, -2486157708, -2247520333, -2077817993, -2070156303, -2209509281, -2342320786, -2531744043, -2795504696, -3177239673, -3644098982, -3554868121, -3354643285, -3287256309, -3352707191, -3454660370, -3508223504, -3588716854, -3737778627, -3938847002, -4197254712, -4528670920, -5000000000, -4953056324, -4855146852, -4860872448, 5000000000, 5000000000, -4910936717, -4856339014, -4834270422, -4830556433, -4857442680, -4905499620, -5000000000]),
    (112, 108, 65): [-26337115, -1177565, 2553924, 83598, 2445550, 67197, 462963],
    (111, 109, 65): ([20548914, 567859, 3281757, 86837, 3000271, 63180, 462848], [-67901235, -3271023, -67901235, -3271023, -45935571, -1859934, -7837009], [1552458897, 1430553958, 1214631364, 1154691161, 1062062051, 784174721, 321029170, 601577024, 446983177, 137795484, -217219631, -524490645, -166823719, -228788455, -414682665, -534879690, -716473323, -997279318, -1431186214, -1243140176, -1219576726, -1170199807, -1277149452, -1410888915, -1663028247, -2032356799, -2543861568, -2453900001, -2236002678, -2119104289, -2169033823, -2250297209, -2337952765, -2529485414, -2799648752, -3179574337, -3640905350, -3542458171, -3379700060, -3362772088, -3464105206, -3470509541, -3503802305, -3587838472, -3742855593, -3942091620, -4212129603, -4537478841, -5000000000, -4957955890, -4901423055, -4963467715, 5000000000, 5000000000, -4889935737, -4849549790, -4825051550, -4850719629, -4871257307, -4922279907, -5000000000]),
    (110, 110, 65): [4775511, 150162, 4775511, 150162, 2404059, 31785, 462810],
    (112, 107, 66): [-26337115, -1164398, 2982055, 97039, 2439385, 66730, 460210],
    (111, 108, 66): [5374212, 181712, 3952502, 123581, 2538911, 55699, 460056],
    (110, 109, 66): [4845980, 158798, 4366819, 139330, 2558339, 54204, 459979],
    (112, 106, 67): [-26337115, -1143745, 3521673, 118057, 2365395, 69121, 457618],
    (111, 107, 67): [5547489, 192936, 3428881, 107183, 2720533, 73531, 457425],
    (110, 108, 67): [4773362, 160831, 3749837, 119716, 2844533, 76298, 457309],
    (109, 109, 67): [4022084, 130685, 3953675, 127945, 3121088, 72650, 457271],
}


def gap(t, m, M, q, weights, bonus=None, inner=False):
    # Return D*min(pointwise expression) minus the known moment contribution.
    assert len(weights) == 7 and all(type(x) is int for x in weights)
    assert (q, m, M) in [(243, 20, 45), (729, 45, 112)]
    D = (q-1)//2
    total = -weights[6]*t[0]*t[1]*t[2]
    score = []
    for j, n in enumerate(t):
        u, v = weights[2*j:2*j+2]
        s, r = target(n, q)
        total += u*s+v*r
        table = {}
        for x in range(min(n, m)+1):
            for y in range(min(n-x, m)+1):
                z = n-x-y
                if z <= m:
                    p = (x, y, z)
                    s, r = moments(p)
                    table[p] = u*s+v*r
                    if bonus and not inner and n == 111:
                        table[p] += bonus[desc(p)]
        score.append(table)
    w = weights[6]
    h, k, l = score
    minimum = None
    count = 0
    for A, B, C, T in matrices(t, m, M):
        cost = h[A]+k[B]+l[C]+w*T
        if inner:
            cost -= sum(bonus[D1] for D1 in mixed(A, B, C))
        if minimum is None or cost < minimum:
            minimum = cost
        count += 1
    assert count > 0
    return D*minimum-total, count


def reject(t, dimension):
    data = CERT[t]
    m, M, q = {6: (20, 45, 243), 7: (45, 112, 729)}[dimension]
    correction = 0
    bonus = None
    if isinstance(data, tuple):
        assert dimension == 7 and 111 in t
        data, inner, values = data
        keys = profiles(111, 45)
        assert len(values) == len(keys) and all(type(x) is int for x in values)
        bonus = dict(zip(keys, values))
        p = (45, 45, 21)
        delta, _ = gap(p, 20, 45, 243, inner, bonus, True)
        # Each 111-slice has total f at most f(p)-delta.
        correction = t.count(111)*(bonus[p]-delta)
    delta, count = gap(t, m, M, q, data, bonus)
    assert delta > correction, (t, delta, correction)
    print("Excluded", t, "matrices", count, "margin", delta-correction, flush=True)


def upper():
    used = set()
    for n in (111, 112):
        cases = minimum_cases(n, 729, 45)
        cases.remove((45, 45, n-90))
        for t in sorted(cases):
            reject(t, 6)
        used.update(cases)
    pencil112()
    exclude_next(113, 45, P112)
    print("111 has a (45,45,21) direction. 112 spectrum established. 113 excluded.", flush=True)
    cases = minimum_cases(285, 2187, 112)
    assert len(cases) == 16 and max(t[2] for t in cases) == 67
    for t in sorted(cases, key=lambda x: x[::-1]):
        reject(t, 7)
    assert used | cases == set(CERT)


if __name__ == "__main__":
    small_bounds()
    classify4()
    dimension5()
    upper()
    print("PASS. No 285-cap in dimension 7. Hence a(7) <= 284.")
