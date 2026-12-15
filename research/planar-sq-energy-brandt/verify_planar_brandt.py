#!/usr/bin/env python3
"""Exact finite checks for triangle-free graphs and triangulations. Python standard library."""
import resource

soft, hard = resource.getrlimit(resource.RLIMIT_AS)
cap = 245_000_000
cap = min(v for v in (cap, soft, hard) if v != resource.RLIM_INFINITY)
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

from collections import Counter
from itertools import combinations, permutations, product
from math import isqrt, comb
from random import Random
from fractions import Fraction as F


def require(test, message):
    if not test:
        raise ArithmeticError(message)


# Lower triangles of the six integer matrices, in the flag order in the paper.
BLOCKS = {
    (0,): (
        (1010,),
        (-39031, 5618625),
        (-17141, 634651, 554808),
        (-1291107, -28350514, -31337510, 14421178696),
        (-17142, 634623, 33439, 76924089, 554817),
        (-1291057, -28344877, 76922159, -8059231630, -31337416, 14420758378),
        (-121976, 46973451, 1736274, -654197190, 1735927, -654125106, 449999691),
        (1152, -41454574, 328077, 794754369, 328446, 794677749, -426985124, 418726513),
        (-39379, 511607, 165830, 178077017, 1201426, -36963419, -5766311, 10323157, 2835916),
        (3674160, -90384079, -63425579, -5763275060, -63426934, -5762993741, 98390171, -531921180, -157959913, 14185964258),
        (1511039, 14073616, -26514014, -3355761039, -26516834, -3355175525, 568692222, -736938863, -77795748, 6497634613, 6988005560),
        (176349, 89973851, 35651053, -10289620386, -43324806, 6109623655, 976877414, -979193263, -109629615, 1901996993, 293554374, 11868229742),
        (-39378, 511661, 1201398, -36961569, 165839, 178071145, -5765622, 10322424, 778914, -157957220, -77790147, 47238708, 2835842),
        (176322, 89967393, -43324277, 6109802273, 35651575, -10289440423, 976803275, -979117336, 47241645, 1901800545, 293093128, -5523918936, -109626665, 11868151348),
        (519542, -102823109, -8212328, 916422498, -8211717, 916295548, -914232120, 835273826, 209448, 840125290, -687414993, -1860681681, 208234, -1860544295, 1933742686),
    ),
    (1, 0, 0, 0, 0, 0): (
        (226204,),
        (-904676, 3618306),
        (-904676, 3618294, 3618306),
        (-6392198, 25565907, 25565907, 180641937),
        (-7961422, 31842088, 31842104, 224987805, 10380558544),
        (-7962148, 31845007, 31844990, 225008318, -9820092615, 10380609646),
        (-6392198, 25565907, 25565907, 180641902, 224987780, 225008293, 180641937),
        (-7961454, 31842213, 31842230, 224988664, 6235395093, -5674927036, 224988690, 10380628010),
        (-7962117, 31844882, 31844865, 225007408, -5674929239, 6235443992, 225007434, -9820159878, 10380674706),
        (-128547220, 514130851, 514130851, 3632712066, 4524508509, 4524921030, 3632712066, 4524526293, 4524903247, 73053903985),
        (65041497, -260136592, -260136668, -1838056329, -19839975009, 15261202752, -1838056329, -19840111360, 15261339103, -36963345318, 86487833915),
        (65044292, -260147843, -260147767, -1838135305, 15261313106, -19840282112, -1838135305, 15261431460, -19840400467, -36964933577, -49082077970, 86489441175),
    ),
    (1, 1, 0, 0, 0, 0): (
        (10796882,),
        (-7752765, 5566936),
        (230142831, -165255571, 16676309955),
        (230148864, -165259902, -6864871565, 16676567105),
        (-353340197, 253718273, -7531690918, -7531888341, 11563470136),
        (-277505849, 199264891, -5915230819, -5915385912, 9081700216, 7132576076),
        (661818095, -475221965, 14107114378, 14107480000, -21658751254, -17010338415, 50447575452),
        (-953892338, 684948222, -5011985373, -35654305314, 31217226384, 24517355459, -63411016590, 216540812342),
        (-953819502, 684895935, -35652222136, -5010963868, 31214842889, 24515483187, -63406358103, -43056387922, 216527750154),
        (274745359, -197283618, 5856385415, 5856543119, -8991378073, -7061616637, 6961119246, -19333366894, -19331707398, 16871410427),
    ),
    (1, 1, 1, 0, 0, 0): (
        (28924045,),
        (-200659, 1402),
        (-5168503, 35856, 26617566062),
        (-5169045, 35860, -13307626750, 26617351647),
        (187493, -1301, 13308058557, 13307843944, 26615970739),
        (-5167745, 35851, -13307168625, -13306953919, -26616003012, 26616892826),
        (188792, -1310, 13308516682, -26616461609, -13307876226, 13307843721, 26616429112),
        (188251, -1306, -26616676118, 13308516775, -13308090839, 13308058427, -13308549187, 26616643714),
        (-88340740, 612861, 15785813, 15787467, -572649, 15783499, -576617, -574963, 269813213),
    ),
    (1, 1, 0, 0, 1, 0): (
        (15397971046,),
        (6546934643, 16137536708),
        (6546875365, 7461147163, 16137529646),
        (-6581090592, -2495524781, -21131420504, 156409027097),
        (-16666150489, -7690307086, -17311476083, 67066530043, 84640100417),
        (-6582747289, -21132931959, -2497028903, -132752153577, -41988951945, 156412050215),
        (-16666595855, -17311935444, -7690707870, -41990405994, -35020769356, 67068846265, 84641007178),
        (-17298962030, -14556868466, -14556775469, 14594515342, 16011978525, 14597799416, 16013017641, 39260874058),
    ),
    (1, 1, 0, 0, 1, 1): (
        (15201117532,),
        (1007426105, 10645934093),
        (1007480842, 66762305, 10645960243),
        (1007488306, 66776067, -10512414601, 10645961232),
        (-14591713989, -967039009, -967091547, -967098712, 14006741086),
        (1007543042, -10512395707, 66783322, 66770550, -967151258, 10645949594),
        (-14591713989, -967039005, -967091551, -967098716, 14006741068, -967151254, 14006741086),
    ),
}


def positive(matrix):
    """Sylvester's criterion via fraction-free symmetric elimination."""
    a = [list(row) for row in matrix]
    prev = 1
    while a:
        d = a[0][0]
        require(d > 0, "nonpositive leading principal minor")
        for i in range(1, len(a)):
            for j in range(1, len(a)):
                q, r = divmod(d*a[i][j] - a[i][0]*a[0][j], prev)
                require(not r, "Bareiss remainder")
                a[i][j] = q
        a = [row[1:] for row in a[1:]]
        prev = d


def six_vertex_graphs():
    """Exhaust labeled masks. For each new class mark every permuted copy."""
    pairs = list(combinations(range(6), 2))
    orderings = list(permutations(range(6)))
    triangles = [sum(1 << pairs.index(e) for e in combinations(t, 2))
                 for t in combinations(range(6), 3)]
    seen = set()
    for g in range(1 << 15):
        if g in seen or any(g & t == t for t in triangles):
            continue
        a = [[0]*6 for i in range(6)]
        for k, (i, j) in enumerate(pairs):
            a[i][j] = a[j][i] = g >> k & 1
        for perm in orderings:
            seen.add(sum(a[perm[i]][perm[j]] << k for k, (i, j) in enumerate(pairs)))
        yield a
    require(len(seen) == 5789, "labeled graph count")


def flag_keys(t):
    r = 2 if len(t) == 1 else 4
    edges = [e for e, v in zip(combinations(range(r), 2), t) if v]
    masks = [u for u in range(1 << r)
             if all(not (u >> i & u >> j & 1) for i, j in edges)]
    if r == 4:
        return [(u,) for u in masks]
    return [(u,v,b) for u in masks for v in masks if u <= v for b in (0,1)
            if not (b and u & v)]


def certificate():
    require([len(b) for b in BLOCKS.values()] == [15, 12, 10, 9, 8, 7], "block sizes")
    form = {}
    for typ, block in BLOCKS.items():
        labels = flag_keys(typ)
        require([len(row) for row in block] == list(range(1, len(labels)+1)),
                "wrong block shape")
        values = {(x,y): block[max(i,j)][min(i,j)]
                  for i,x in enumerate(labels) for j,y in enumerate(labels)}
        positive([[values[x,y] for y in labels] for x in labels])
        form[typ] = values
    diffs = []
    for A in six_vertex_graphs():
        gap = 0
        for i,j,k,l,a,b in permutations(range(6)):
            # Scale by 10^11. The constant term is 2 * 10^(-8).
            gap += 2000 + A[i][j]*A[j][k]*A[k][l]*(
                15_820_000_000 - 100_000_000_000*A[a][b]*(1-A[i][l]))
            def mask(x):
                return A[i][x] + 2*A[j][x]
            if not A[i][j]:
                x = tuple(sorted((mask(k),mask(l)))) + (A[k][l],)
                y = tuple(sorted((mask(a),mask(b)))) + (A[a][b],)
                gap -= form[(0,)][x,y]
            t = (A[i][j],A[i][k],A[i][l],A[j][k],A[j][l],A[k][l])
            if t in form:
                x = (mask(a)+4*A[k][a]+8*A[l][a],)
                y = (mask(b)+4*A[k][b]+8*A[l][b],)
                gap -= form[t][x,y]
        require(gap > 0, "flag inequality failed")
        diffs.append(gap)
    require(len(diffs) == 38, "unlabeled graph count")
    require(F(2,10**8) < F(1,10**5)*F(15,100)**3, "constant absorption")
    require(min(diffs) == 712800, "minimum residual")
    print("Six positive matrices, 38 types of graph, minimum integer slack", min(diffs))


def edge_rows(n, edges):
    rows = [0]*n
    for i,j in edges:
        require(i != j and 0 <= i < n and 0 <= j < n, "invalid edge")
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return rows


def bits(x):
    while x:
        v = x & -x
        yield v.bit_length()-1
        x -= v


def neighbors(g):
    return [list(bits(x)) for x in g]


def traces(N, order):
    """Traces of A^k for 0 <= k <= order. Pack each row as an integer."""
    n = len(N)
    width = max(1, (max(map(len,N))**order).bit_length())
    shifts = [i*width for i in range(n)]
    mask = (1 << width)-1
    x = [1 << i for i in shifts]
    out = [n]
    for k in range(order):
        x = [sum(x[j] for j in row) for row in N]
        out.append(sum((v >> s) & mask for v,s in zip(x, shifts)))
    return out


def cheb(g, goal):
    """Certify tr(A |A|) > goal with a uniform Chebyshev error bound."""
    N = neighbors(g)
    n = len(g)
    R = isqrt(max(sum(len(N[j]) for j in row) for row in N)-1)+1
    for D in (17,35,71,143):
        T = traces(N,D)
        f = [1]
        h = [0,1]
        lower = F(0)
        for k in range(1,D+1):
            if k % 2:
                m = sum(x*y for x,y in zip(T,h))
                lower += F((-1)**((k+1)//2)*8*R**2*m, k*(k*k-4)*R**k)
                if lower > F(22*goal,7) + F(2*n*R**2,k*(k+2)):
                    return k
            f, h = h, [x-R*R*y for x,y in zip([0]+[2*z for z in h], f+[0,0])]
    raise ArithmeticError(("spectral interval too wide",g,goal))


def moment_test(g, s2, s3, s4, goal):
    """Test the PSD trial matrix (A+tI)^2 with t chosen on a short grid."""
    n = len(g)
    for p,q in ((9,4),(5,2),(3,1),(2,1)):
        if (q*q*s3+2*p*q*s2)**2 > goal*(
                q**4*s4+4*p*q**3*s3+6*p*p*q*q*s2+p**4*n):
            return True
    return False


def planar_check(g, counter):
    n = len(g)
    s2 = 6*n-12
    goal = 3*n if n >= 10 else 3*(n-2)
    s3 = 0
    s4 = sum(row.bit_count()**2 for row in g)
    for i,row in enumerate(g):
        for j in range(i):
            c = (row & g[j]).bit_count()
            s4 += 2*c*c
            if row >> j & 1:
                s3 += 2*c
    if moment_test(g,s2,s3,s4,goal):
        counter[0] += 1
    else:
        counter[cheb(g,2*goal-s2)] += 1


def sides(F):
    return {(x,y):z for a,b,c in F for x,y,z in ((a,b,c),(b,c,a),(c,a,b))}


def expand(n, F):
    # Inverse of deleting a minimum degree vertex and filling with a fan.
    M = sides(F)
    deg = [0]*n
    for u,v in M:
        deg[u] += 1
    for u,v in M:
        w = M[u,v]
        if u < v and u < w:
            yield [(a,b,c) for a,b,c in F if {a,b,c}!={u,v,w}] + [
                (u,v,n),(v,w,n),(w,u,n)]
        if u > w or deg[u] < 4 or deg[w] < 4:
            continue
        x = M[u,w]
        # u-w is the old diagonal. Only v,x gain degree.
        if all(d >= 4 or i==v or i==x for i,d in enumerate(deg)):
            yield [(a,b,c) for a,b,c in F if not (u in (a,b,c) and w in (a,b,c))] + [
                (u,v,n),(v,w,n),(w,x,n),(x,u,n)]
    if min(deg) < 4:
        return
    for u,v in M:
        if deg[u] < 6:
            continue
        w = M[u,v]
        x = M[u,w]
        y = M[u,x]
        if all(d >= 5 or i==v or i==y for i,d in enumerate(deg)):
            yield [(a,b,c) for a,b,c in F
                   if not (u in (a,b,c) and (w in (a,b,c) or x in (a,b,c)))] + [
                (u,v,n),(v,w,n),(w,x,n),(x,y,n),(y,u,n)]


def canonical(F, n):
    M = sides(F)
    deg = [0]*n
    g = [0]*n
    for i,j in M:
        deg[i] += 1
        g[i] |= 1 << j
    require(len(M)==6*n-12 and sum(x.bit_count() for x in g)==6*n-12,
            "triangulation size")
    # Any selected directed root reconstructs the oriented map.
    lo = min(deg)
    best = None
    roots = []
    for (i,j),k in M.items():
        if deg[i] != lo:
            continue
        l = M[j,i]
        key = (deg[j],max(deg[k],deg[l]),min(deg[k],deg[l]))
        if best is None or key > best:
            best,roots = key,[]
        if key == best:
            if deg[k] >= deg[l]:
                roots.append((i,j))
            if deg[k] <= deg[l]:
                roots.append((j,i))
    # For reverse orientation swap the directed root. Either endpoint
    # choice gives a valid code. Use both reflected maps for deduplication.
    least = None
    for i,j in roots:
        rev = deg[i] > deg[j]
        if deg[i] == deg[j]:
            choices = (False,True)
        else:
            choices = (rev,)
        for reverse in choices:
            a,b = (j,i) if reverse else (i,j)
            names = [-1]*n
            names[a],names[b] = 0,1
            q = [a,b]
            code = []
            first = [a]*n
            for v in q:
                u = b if v==a else first[v]
                code.append(deg[v])
                for _ in range(deg[v]):
                    if names[u] < 0:
                        names[u] = len(q)
                        q.append(u)
                        first[u] = v
                    code.append(names[u])
                    u = M[u,v] if reverse else M[v,u]
            require(len(q)==n,"unreached vertex")
            c = bytes(code)
            if least is None or c < least:
                least = c
    return least,g


def exhaustive(limit=14):
    expected = (1,2,5,14,50,233,1249,7595,49566,339722)
    small = Counter()
    for n in (3,4):
        planar_check(edge_rows(n,combinations(range(n),2)),small)
    require(sum(small.values())==2,"orders 3 and 4")
    family = [bytes([0,1,2,0,3,1,1,3,2,0,2,3])]
    for n in range(5,limit+1):
        seen = set()
        nxt = []
        counts = Counter()
        for encoded in family:
            F = list(zip(*[iter(encoded)]*3))
            for H in expand(n-1,F):
                key,g = canonical(H,n)
                if key in seen:
                    continue
                seen.add(key)
                if n < limit:
                    nxt.append(bytes(t for f in H for t in f))
                planar_check(g,counts)
        require(len(seen)==sum(counts.values())==expected[n-5], "map count")
        print("Order",n,"maps",len(seen),"Chebyshev checks",len(seen)-counts[0],
              flush=True)
        family = nxt


def degree_checks():
    table = [(9,15,240),(10,17,250),(11,19,260),(12,22,260),
             (13,25,270),(14,30,280),(15,38,280),(16,51,290),
             (17,76,300),(18,154,310),(19,30000,315)]
    for D,N,p in table:
        for i in range(5,D):
            require(4*(i-4)*(D-i) >= 2*i-6, "degree slack")
        t = F(p,100)
        a,b = 2+2*t,8*t+6*t*t
        U = 8*D+72-6+F(2*(D-6),D-4)
        V = -48*D-144+24+F(24,D-4)
        W = 7*D-6-F(2*(D-3),D-4)
        c = 12*a*a - 6*b - t**4 - U
        f = -48*a*a + 12*b - V
        h = 48*a*a
        j = 24*a - 24*t - W - 48*a/N
        c -= min(0,j)**2/48
        require(c > h/(N*N) and c*N+f+h/N > 0, "threshold")
        if D == 19:
            j0 = 24*a-24*t-W
            require(c + min(0,j)**2/48 - min(0,j0)**2/48 > 0,
                    "Question 3 slope")
            require(-24*a*a+12*b-V > 0, "Question 3 intercept")
    # Remaining orders 15 and 16 for D=10.
    def partitions(length,total,cap):
        if not length:
            if not total:
                yield ()
            return
        for d in range(min(cap,total-4*(length-1)),(total-1)//length,-1):
            for tail in partitions(length-1,total-d,d):
                yield (d,)+tail
    count = 0
    for n in (15,16):
        for s in range(n-3):
            M = 6*n-12
            for k in range(s+1):
                for rest in partitions(n-k,M-3*k,10):
                    ds = rest+(3,)*k
                    count += 1
                    h = sum(u+v<=n+2+s for u,v in combinations(ds[:3],2))
                    if sum(ds[:3]) > 2*n-4+2*h:
                        continue
                    B = 4*sum(d*d-d for d in ds) + 36*s-14*ds.count(10)
                    C = 2*M+6*s
                    require(any((q*q*C+2*p*q*M)**2 > 3*n*(
                        q**4*B+4*p*q**3*C+6*p*p*q*q*M+p**4*n)
                        for p,q in ((12,5),(47,20),(5,2),(13,5),(14,5),(3,1))),
                            ("degree sequence",n,s,ds))
    require(count == 41824, "degree list count")
    print("Degree thresholds and",count,"degree cases verified")


def ico():
    F = []
    for i in range(5):
        j = (i+1)%5
        F.extend([(10,i,j),(11,5+j,5+i),(j,i,5+i),(j,5+i,5+j)])
    return F


def dodeca():
    # Stellate the twelve pentagonal faces of the dual of the icosahedron.
    F = ico()
    E = {(a,b):i for i,f in enumerate(F)
         for a,b in zip(f,f[1:]+f[:1])}
    return [(20+a,i,E[b,a]) for (a,b),i in E.items()]


def refine(F):
    mid = {e:i+1+max(map(max,F)) for i,e in enumerate(sorted(
        {tuple(sorted(pair)) for f in F for pair in combinations(f,2)}))}
    def m(a,b):
        return mid[min(a,b),max(a,b)]
    out = []
    for a,b,c in F:
        x,y,z = m(a,b),m(b,c),m(c,a)
        out.extend([(a,x,z),(b,y,x),(c,z,y),(x,y,z)])
    return out


def planar_samples():
    rng = Random(90402)
    counter = Counter()
    tags = Counter()

    def test(F, tag):
        n = max(map(max,F))+1
        M = sides(F)
        require(len(M)==6*n-12==3*len(F) and all((v,u) in M for u,v in M),
                "bad orientation")
        g = edge_rows(n,M)
        for u,B in enumerate(neighbors(g)):
            v = B[0]
            reached = set()
            while v not in reached:
                reached.add(v)
                v = M[u,v]
            require(reached==set(B), "link is not a cycle")
        require(12 <= n <= 100 or n == 122,"stress order")
        planar_check(g,counter)
        tags[tag] += 1

    def insert(F,j,i):
        a,b,c = F.pop(j)
        F.extend([(a,b,i),(b,c,i),(c,a,i)])

    for n in range(12,101):
        r = n-2
        B = [(r,i,(i+1)%r) for i in range(r)]+[(r+1,(i+1)%r,i) for i in range(r)]
        test(B,'bipyramid')
        for mode in ('random','nested','kleetope','one hub','two hubs','random'):
            F = [(0,1,2),(0,3,1),(1,3,2),(0,2,3)]
            for i in range(4,n):
                if mode=='random':
                    j = rng.randrange(len(F))
                elif mode=='kleetope':
                    j = 0
                elif mode=='nested':
                    j = -1
                    a,b,c = F[j]
                    F[j] = (c,a,b)
                else:
                    j = rng.choice([j for j,f in enumerate(F)
                                    if 0 in f and (mode=='one hub' or 1 in f)])
                insert(F,j,i)
            test(F,mode)
        M = sides(B)
        for _ in range(6*n):
            x,y = rng.choice(list(M))
            a,b = M[x,y],M[y,x]
            if (a,b) in M:
                continue
            del M[x,y],M[y,x]
            M.update(sides([(x,b,a),(y,a,b)]))
        test([(x,y,z) for (x,y),z in M.items() if x<min(y,z)],'flips')
    for base in (ico(), dodeca()):
        test(base,'polyhedra')
        test(refine(base),'midpoints')
        F = list(base)
        n = max(map(max,F))+1
        for i in range(n,n+len(base)):
            insert(F,0,i)
        test(F,'full kleetopes')
    print("Planar tests",dict(tags),"moment tests",counter[0],
          "largest polynomial degree",max(counter))


def has_negative_pivot(a):
    """True certifies a negative direction, with exact integer operations."""
    prev = 1
    for i,row in enumerate(a):
        if row[i] < 0:
            return True
        if not row[i]:
            return any(row[i+1:])
        for j in range(i+1,len(a)):
            t = a[j]
            for k in range(j,len(a)):
                q,r = divmod(t[k]*row[i]-row[j]*row[k],prev)
                require(not r,"indefinite Bareiss error")
                t[k] = q
        prev = row[i]
    return False


def below(g, weights):
    # Nonzero spectrum of the independent blowup = that of sqrt(W) A sqrt(W).
    # If rho <= U, test W A W + (U-7n/50)W for a negative direction.
    n = sum(weights)
    N = neighbors(g)
    x = [1]*len(g)
    for it in range(48):
        y = [sum(x[j]*weights[j] for j in nbrs) for nbrs in N]
        if it in (0,7,23,47):
            h = max(range(len(x)),key=lambda i:F(y[i],x[i]))
            a,b = 50*y[h]-7*n*x[h],50*x[h]
            if a < 0 or has_negative_pivot([
                    [b*weights[i]*weights[j]*(row>>j&1) if i!=j else a*weights[i]
                     for j in range(len(x))] for i,row in enumerate(g)]):
                return True
        x = [u+v for u,v in zip(x,y)]
    return False


def myciel(g):
    n = len(g)
    edges = [(i,j) for i,r in enumerate(g) for j in bits(r)]
    return edge_rows(2*n+1,edges+[(i+n,j) for i,j in edges]+
                     [(n+i,2*n) for i in range(n)])


def srg(g, par):
    n,d,h,k = par
    require(len(g)==n and all(r.bit_count()==d for r in g),"SRG degrees")
    for i,j in combinations(range(n),2):
        require((g[i]&g[j]).bit_count()==(h if g[i]>>j&1 else k),
                "common neighbors")


def higman():
    # Extended binary Golay octads through the parity point and coordinate 0.
    B = []
    for z in range(4096):
        w = 0
        for i in bits(z):
            w ^= 0b101011100011 << i
        if w & 1 and w.bit_count()==7:
            B.append(w>>1)
    require(len(set(B))==len(B)==77,"hexads")
    covered = Counter(t for w in B for t in combinations(bits(w),3))
    require(len(covered)==comb(22,3) and set(covered.values())=={1},"Steiner triples")
    def disjoint(H):
        return [(i,j) for i,j in combinations(range(len(H)),2) if not H[i]&H[j]]
    E = disjoint(B)+[(i,j+77) for i,b in enumerate(B) for j in bits(b)]
    H = edge_rows(100,E+[(j,99) for j in range(77,99)])
    T = [w for w in B if not w&1]
    require(len(T)==56,"Gewirtz size")
    return H,edge_rows(56,disjoint(T))


def strongly_regular():
    C = edge_rows(5,[(i,(i+1)%5) for i in range(5)])
    pairs = list(map(set,combinations(range(5),2)))
    P = edge_rows(10,[(a,b) for a,b in combinations(range(10),2)
                     if not pairs[a] & pairs[b]])
    L = edge_rows(16,[(i,i^j) for i in range(16) for j in (1,2,4,8,15)])
    E = []
    for i,j in product(range(5),repeat=2):
        E += [(5*i+j,5*i+(j+1)%5),(25+5*i+j,25+5*i+(j+2)%5)]
        E += [(5*i+j,25+5*k+(i*k+j)%5) for k in range(5)]
    O = edge_rows(50,E)
    H,G = higman()
    for graph,par,least in [(C,(5,2,0,1),None),(P,(10,3,0,1),-2),
                            (L,(16,5,0,2),-3),(O,(50,7,0,1),-3),
                            (G,(56,10,0,2),-4),(H,(100,22,0,6),-8)]:
        srg(graph,par)
        if least is not None:
            n,d,_,mu = par
            require(least**2+mu*least+mu==d and 2*least < -mu,
                    "least eigenvalue")
            require(50*(d+least) <= 7*n and (n==100)==(50*(d+least)==7*n),
                    "regular comparison")
    return C,P,L,O,G,H


def schlafli_complement():
    pairs = list(combinations(range(6),2))
    E = [(i,j+6) for i,j in permutations(range(6),2)]
    E += [(a+b,12+j) for j,p in enumerate(pairs) for a in p for b in (0,6)]
    E += [(12+i,12+j) for i,j in combinations(range(15),2)
          if set(pairs[i]).isdisjoint(pairs[j])]
    g = edge_rows(27,E)
    srg(g,(27,10,1,5))
    require(sum((x&g[j]).bit_count() for x in g for j in bits(x))==270,
            "Schlafli complement must have 45 triangles")


def quad():
    pts = list(combinations(range(6),2))
    lines = [p for p in combinations(range(15),3)
             if len(set().union(*(pts[i] for i in p)))==6]
    require(len(lines)==15,"duads and synthemes")
    return edge_rows(30,[(i,15+j) for j,L in enumerate(lines) for i in L])


def triangle_samples():
    schlafli_complement()
    C,P,L,O,G,H = strongly_regular()
    rng = Random(501993)
    counts = Counter()

    def test(g,tag,weights=None):
        require(all(not (row & g[j]) for row in g for j in bits(row)), "triangle")
        require(all(row>>i&1==0 for i,row in enumerate(g)),"loop")
        require(below(g,weights or [1]*len(g)), ("7/50 test inconclusive",tag,g))
        counts[tag] += 1

    test(C,'cycle')
    test(quad(),'quadrangle incidence')
    for base,r in ((C,5),(P,2)):
        for w in product(range(1,r+1),repeat=len(base)):
            test(base,'blowup',w)
    for base in (C,P,L):
        g = base
        while 2*len(g)+1<=100:
            g = myciel(g)
            test(g,'Mycielski')
    for n in range(5,61):
        for _ in range(5):
            S = set()
            for a in rng.sample(range(1,n//2+1),n//2):
                U = S | {a,n-a}
                if not any((a+j)%n in U for j in U) and (2*a)%n not in U:
                    S = U
            test(edge_rows(n,((i,(i+s)%n) for i in range(n) for s in S)),'Cayley')
    for n in (12,18,24,30,36):
        for _ in range(16):
            while True:
                g = edge_rows(n,((i,j) for i,j in combinations(range(n),2)
                                 if rng.randrange(n)<2))
                if all(not (row&g[j]) for row in g for j in bits(row)):
                    break
            test(g,'conditioned random')
    print("SRG parameters verified. Excluded the Schlafli complement with 45 triangles.")
    print("Strict 7/50 tests",dict(counts))


def small_question():
    # Degrees D >= 20 through order 25. For the omitted near-bipyramid
    # case the two-vertex calculation uses r>=18, a>=8/9, h<=t<=2.
    require(2*F(8,9)*6 + 2*F(8,9)**2 > 12,"two high vertices")
    cases = 0
    t = F(63,20)
    for n in range(21,26):
        M = 6*n-12
        for D in range(20,n):
            for s in range(n-3):
                if (D==n-1 and s<n-4) or (D==n-2 and s<=2):
                    continue
                C = 2*M+6*s
                R = 2*(C+2*t*M)**2/M - 4*t*C - 6*t*t*M - t**4*n
                for k in range(min(s,n-1-D+D//2)+1):
                    cases += 1
                    m4 = F((D-6)*n+12-(D-3)*k,D-4)
                    U = 4*((D+4)*M-4*D*n+(D-3)*k)-4*M-(6*n-24)+2*m4
                    P = [min(i*D,M-4*(n-i)+min(k,n-i)) for i in range(n+1)]
                    V = 4*sum((x-y)**2 for x,y in zip(P,P[1:]))-4*M-(2*D-6)
                    require(min(U,V)+3*(min(D-3,s)+5)*s < R, "small Question 3")
    require(cases == 2013, "parameter count")
    print("Additional Question 3 cases",cases)


def hub_constants():
    # 2 sqrt(2ph) <= 20k+2t at p <= 3k, h <= 16k+2t.
    require(20**2 >= 8*3*16 and 2*20*2 >= 8*3*2,"hub losses")
    require(12**2 >= 8*17 and 2*12*3 >= 8*3,"order substitution")
    require(3*17+16+4*3+20+12==111 and 3*3+2+2+3==16,"hub totals")
    require(4*17*25**2 > (8*25+6)**2, "order ten threshold")
    # The upper estimates for the 9-vertex bipyramid use sqrt(15)<31/8.
    require(1-F(22,49)**2/2 > F(8,9),"cosine estimate")
    require(15*64 < 31**2 and 2*31+1 < 8*8, "order nine threshold")


if __name__ == "__main__":
    certificate()
    degree_checks()
    small_question()
    hub_constants()
    triangle_samples()
    planar_samples()
    exhaustive()
    print("All checks passed with 0 failures")
    print("Peak RSS on Linux (KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
