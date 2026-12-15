#!/usr/bin/env python3
"""Exact finite checks for weak additivity on depolarizing channels, v1.0.
Run with python3 -I -B verify_qinfo_breakthrough.py on Linux, Python 3.9+.
All data are embedded. Source for benchmark equations and tables:
H. Mao and K. Fang, https://arxiv.org/pdf/2612.20522v1, pp. 2, 5, 7, 17.
"""

import resource

old_soft, old_hard = resource.getrlimit(resource.RLIMIT_AS)
cap = min(v for v in (200_000_000, old_soft, old_hard) if v != resource.RLIM_INFINITY)
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

from fractions import Fraction as F
from itertools import permutations, product
from math import gcd, isqrt, lcm


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


R = range(4)
PAIRS = list(product(R, repeat=2))
KEYS = list(product(R, repeat=5))
X, RHO, S = F(2767, 20000), F(-71, 500), F(1, 10)
X_EXTRA = F(13835056, 100000000)
C = F(9824285426, 10**10)
PATH = "trtprtprtprt"
# One row per interior vertex. Scale 10^10, lexicographic orbit order.
SEEDS = """
11181416403 0 2526168182 251173983 145648838 39906621 -47702376 -49038514
-71440954 -49734377 -41446109 -53079000 -73458844 2000623686 180419910 1953662863
172563719 203228296 184339307 140268696 146442686 3330683623 -2846060 -913973870
630761946 40961020 -507823073 -1003553723 166748089 -66317132 -130689180 -143836564
43584545 142007627 61684046 253025693 316375636 570669345 464927128 -30938827
46331349 143870 101858191 49362858 138417758 133547185 104784307 43961817
147203812 76733775 140470557 44430338 143425347 172817276 67782231 23143021
3756217 143145763 227418070 5970472 244164979 96208278 340767010 327695947
263267248 532997445 488303423

11181416403 0 2526168182 251173983 294294938 188522248 -15461966 127248375
66874138 -17493965 96868671 123198829 64842027 2948888613 553225834 2101257940
96317712 1721176335 120224121 708838060 -103716676 3330708139 -2735422 -914028834
630767875 40952535 -507848707 -1003600765 1565494382 -761193172 323407905 -94471731
-3610456 -83580421 -33714198 38309510 -77411540 915904805 810136119 -55463311
69783866 23582853 213926666 96749016 245086973 329172506 216852781 91361985
342839266 183403389 1465614156 342108222 -476865787 -586132085 1320326968 -23289458
-214717146 413330778 -176034656 689836164 405554963 180158898 1544146454 885997448
703891894 1944262904 1151701812

11181416403 0 6247646101 1354611449 294294938 188522248 35144096 115930997
104530988 -5138648 37733896 60472426 -25509372 4455388262 1026558348 3553232139
-10570682 1464109812 -195848575 1198810097 -2768640 3330708139 -2735422 -914028834
1723185249 -120517059 -1963359953 -2731923386 1565494382 -761193172 -6417468 -290563713
-22012408 -25547906 -226297711 44605192 -37946275 915904805 810136119 -341500716
14813469 -46034888 204994322 -1819781 354251151 614900281 240574230 126429418
670907909 421459620 1049216005 -153261227 -811536154 -1113628164 905346699 -642871197
-581557081 50187470 -328287287 737425179 711548965 128546764 1338012640 1494645431
1188296022 2892743255 1992021978

11181416403 0 6573668306 1510116515 153042075 216952311 35144096 38253508
36749549 -5138648 433827 -15567028 -84664277 4676325893 1050992955 3753534105
-48940808 1379667164 -104500342 1172918414 77672449 3330708139 -2735422 -914028834
1458156434 -197562655 -1852422163 -2790366307 1645904309 -868138265 -6417468 -214879240
46645388 -25547906 -156197767 107583345 53473175 620503102 684412036 -297854303
64226639 -18554124 204994322 66436749 428165751 686026841 240574230 186054693
740297223 464996205 893108601 -184330285 -792423408 -1211423198 774262852 -599091769
-571079538 38000344 -417880568 641723367 683635130 106550239 1220052577 1473839100
1125969841 2846555560 1922435643

11181416403 0 6573668306 1510116515 521999780 32485723 -45240909 103527646
50494230 35053865 -1499700 -48204091 -96475453 4714008534 1058431903 3734712089
-63825811 1492427320 -210524216 1084795800 171393430 3333515850 -14328612 -926630813
1458099653 -199920719 -1856748414 -2800823565 1720348582 -827657438 55759753 -196816980
44379506 21187127 -114927484 127876911 130746506 949999911 480148615 -305305316
91397950 -10893195 332823123 46827955 437162327 670304798 231564256 196005232
821797652 492487813 1128271091 -283331354 -729363813 -1124499703 987586469 -533326216
-531424995 -57534716 -426781390 561896321 696028336 144181388 1402953883 1402982188
1174361799 3109219705 2129571440

11181416403 0 6726926363 1481224991 521999780 32485723 45315744 137839308
54003792 -56274442 -19668104 -42964005 -106078674 4750345992 1066510708 3755158070
-60768858 1475508026 -225659588 1079076389 161426816 3333515850 -14328612 -926630813
1545053841 -185154197 -1914168025 -2676588878 1720348582 -827657438 80041507 -194511210
40897364 -26485378 -112552931 124483705 138716574 949999911 480148615 -307056209
76519793 -17229803 212733743 41703238 418853261 671939223 293357286 203975559
852470008 495854133 1099587803 -291055692 -717018010 -1121094813 997671943 -521471322
-545185125 -52797319 -430035486 552248372 697695248 153980785 1399177351 1397855821
1181547172 3105945313 2110652709

11181416403 0 6775361205 1501201332 530986461 68540233 45315744 85442004
8249049 -56274442 -316562 5897189 -63349178 4997885914 927983101 4341496377
185907263 1308633422 -272536865 1261369098 -61652546 3333515850 -14328612 -926630813
1520226661 -207950556 -1934947300 -2723080506 1687783269 -860894188 80041507 -142114203
86652255 -26485378 -138097165 92325314 65982112 913385674 470608143 -349724876
40465374 -29954092 212733743 87458142 471250380 717693989 293357286 161246220
796993672 483117575 852085870 -152533413 -894300963 -1199194454 755532578 -643174626
-727475897 85724782 -206954308 775329714 535301294 116572161 1151675071 1536378308
1283554854 2584514174 1928362563

11181416403 0 6775361205 1501201332 714545799 -23227181 173615647 78392856
47082748 -120424394 -63711388 9421761 -38788048 4998242700 928532115 4341334301
184805147 1729706532 -501455642 848084413 163386331 3334907735 0 -940776105
1527197113 -214526049 -1955348957 -2695409350 2067559956 -1125445764 3058386 -77733934
45453855 -59623933 -226802814 -104646398 335594483 1265916847 528629810 -417501873
48440743 70092920 194059839 159510717 623906564 447374124 488060517 245356802
515158427 735748779 1727694792 -603401385 -727416326 -914608444 1412043938 -816574235
-82240408 -273405298 -406429983 603297422 337634884 390703356 2387013070 845819345
1504977812 3481113390 2824409482

11181416403 0 7209280266 1317953550 714545799 -23227181 0 27827718
20001983 0 17583711 116623627 -169610984 5182083287 846672326 4653324210
222360225 1731023208 -422122827 811108411 26529955 3334907735 0 -940776105
1727179205 -264521676 -2255263179 -2429194407 2067559956 -1125445764 0 -111129810
31274941 0 -298335352 -157004799 494677877 1265916847 528629810 -379288964
155081987 -35355362 265392553 132910815 665887338 488598597 265392553 322547869
398754340 669324287 1574777023 -540699885 -842574778 -769341724 1341673606 -809069831
-211320813 -141832057 -330384800 574109017 294256747 306229249 2371615001 733356098
1451285252 3620501784 3091767831

11181416403 0 9706132754 405110127 0 0 0 0
0 0 0 0 0 8845624430 254313441 8504746930
259042083 300401933 -140187587 635343964 -140983591 3334907735 0 0
2017307875 -503334662 -3022566222 -1287125317 0 0 0 0
0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0
0 0 785431532 -391091030 -1902334622 -1442561830 120020339 -321011704
-412407049 434994035 -31238531 363930200 -35884048 434112547 2434801402 1375232195
2769640270 -19349914 -360331716

11181416403 0 9706132754 405110127 0 0 0 0
0 0 0 0 0 8845653112 254312091 8504746723
259042896 635380225 -140982642 300395470 -140190237 9451796880 0 0
8893910761 173127024 -8547655688 -97603506 0 0 0 0
0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0
0 0 8855372705 200788474 -8117625029 65348766 623533125 -152832239
-263343625 -176893091 17419163 177687157 12772914 -176012760 8100014063 -35231140
7765144697 626259441 285251657

"""


def chi(i, j):
    return 1 if not i or not j or i == j else -1


def pauli_signs():
    """Evaluate matrix-unit actions using integer exponents of i."""
    # Each entry gives (output basis label, phase exponent) for a column.
    P = (((0, 0), (1, 0)), ((1, 0), (0, 0)), ((1, 1), (0, 3)), ((0, 0), (1, 2)))

    def multiply(left, right):
        return tuple((left[i][0], (left[i][1] + k) % 4) for i, k in right)

    def shift(U, k):
        return tuple((i, (a + k) % 4) for i, a in U)

    def transpose(U):
        return tuple((j, U[j][1]) for j in sorted(range(2), key=lambda i: U[i][0]))

    for i, j in PAIRS:
        A = multiply(P[i], P[j])
        check(A in [shift(P[i ^ j], k) for k in R], "Pauli XOR")
        check(multiply(A, P[i]) == shift(P[j], 0 if chi(i, j) == 1 else 2), "Pauli sign")
    # On a row-vectorized matrix X the ordinary replica operator
    # sends X to P_k X P_k^T.  The transposed replica uses P_k X P_k.
    rows = []
    for X0 in P:
        signs = []
        for U in P:
            UT = transpose(U)
            Z = multiply(multiply(U, X0), UT)
            check(Z in (X0, shift(X0, 2)), "Bell diagonalization")
            signs.append(1 if Z == X0 else -1)
        rows.append(signs)
    check(
        sorted(rows) == sorted([[1] + [-chi(i, k) for k in (1, 2, 3)] for i in R]),
        "ordinary replica spectrum",
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def endpoints(x):
    """Compute K and M after the congruence by J from Section 4.3."""
    N = 1 + 3 * x * x
    v = [F(1), x, x, x]
    u = [-3 * x, F(1), F(1), F(1)]
    check(dot(v, u) == 0 and dot(v, v) == N and dot(u, u) == 3 * N, "projectors")
    check(0 < x < 1 and abs(RHO) <= 1 and abs(S) <= 1 and 0 <= C <= 1, "contractions")
    # T stores the columns of J.
    T = [v] + [[-x] + [F(i == j) for i in range(1, 4)] for j in range(1, 4)]
    w = [
        [S * (i == j) + (1 - S) * v[i] * v[j] / N + (RHO - S) * u[i] * u[j] / (3 * N) for j in R]
        for i in R
    ]
    check([dot(row, v) for row in w] == v, "W fixes the code")
    A = [[dot(row, col) for col in T] for row in w]
    D = {(k, a, b): sum(chi(k, i) * T[a][i] * T[b][i] for i in R) for k in R for a, b in PAIRS}
    K, M = {}, {}
    for key in KEYS:
        k, a, b, c, d = key
        K[key] = sum(
            N * A[i][a] * A[i ^ k][b] * A[i][c] * A[i ^ k][d] / (v[i] * v[i ^ k]) for i in R
        )
        M[key] = (C if k else 1) * D[k, a, b] * D[k, c, d]
    return K, M, D


def orbit_indices():
    perms = [(0,) + p for p in permutations((1, 2, 3))]
    ids, group = {}, {}
    for t in KEYS:
        k, a, b, c, d = t
        images = (t, (k, b, a, d, c), (k, c, d, a, b), (k, d, c, b, a))
        rep = min(tuple(p[i] for i in y) for p in perms for y in images)
        group[t] = ids.setdefault(rep, len(ids))
    check(len(ids) == 67 and list(ids) == sorted(ids), "orbit count and order")
    return group


def forced(t, kind):
    k, a, b, c, d = t
    if kind == "r":
        return k == 0 and ((a, b) == (0, 0) or (c, d) == (0, 0))
    if kind == "t":
        return (a, c) == (0, 0) or (b, d) == (0, 0)
    return (a, d) == (0, 0) or (b, c) == (0, 0)


def certificate(x):
    K, M, D = endpoints(x)
    ids = orbit_indices()
    data = [F(int(n), 10**10) for n in SEEDS.split()]
    check(len(data) == 67 * (len(PATH) - 1), "data length")
    chain = [K] + [{t: data[j + ids[t]] for t in KEYS} for j in range(0, len(data), 67)] + [M]
    # At the final r edge, rows with just one zero in a pair are
    # proportional to row 00 in each realignment block.
    for i in (-2, -3):
        raw = chain[i].copy()
        for k in R:
            raw[k, 0, 0, 0, 0] = M[k, 0, 0, 0, 0] if i == -2 or k == 0 else raw[k, 0, 0, 0, 0]
        for t in KEYS:
            k, a, b, c, d = t
            factor = F(1)
            if a * b == 0:
                factor *= D[k, a, b] / D[k, 0, 0]
                a = b = 0
            if c * d == 0:
                factor *= D[k, c, d] / D[k, 0, 0]
                c = d = 0
            chain[i][t] = factor * raw[k, a, b, c, d]
    for i in reversed(range(1, len(PATH))):
        for t in KEYS:
            if forced(t, PATH[i]):
                chain[i][t] = chain[i + 1][t]
    for i, kind in enumerate(PATH[:-1]):
        for t in KEYS:
            if forced(t, kind):
                chain[i + 1][t] = chain[i][t]
    for H in chain:
        for t in KEYS:
            k, a, b, c, d = t
            check(H[t] == H[k, b, a, d, c] == H[k, c, d, a, b], "index symmetry")
    return chain


def block(H, kind, ell):
    # Rows (i,j), columns (m,n).
    if kind == "r":
        return [[H[ell, i, j, m, n] for m, n in PAIRS] for i, j in PAIRS]
    if kind == "t":
        return [
            [sum(chi(ell, k) * H[k, i, m, j, n] for k in R) for m, n in PAIRS] for i, j in PAIRS
        ]
    return [
        [sum((1 if k == 0 else -chi(ell, k)) * H[k, i, m, n, j] for k in R) for m, n in PAIRS]
        for i, j in PAIRS
    ]


def psd_rank(matrix, label):
    # Clear denominators. A zero diagonal must have a zero row.
    # Otherwise use an integer multiple of the Schur complement.
    check(matrix == list(map(list, zip(*matrix))), ("symmetry", label))
    den = lcm(*(x.denominator for row in matrix for x in row))
    A = [[x.numerator * (den // x.denominator) for x in row] for row in matrix]
    rank = 0
    for j in range(len(A)):
        a = A[j][j]
        check(a >= 0, ("negative pivot", label, j))
        if not a:
            check(not any(A[j][j:]), ("zero diagonal", label, j))
            continue
        rank += 1
        tail = range(j + 1, len(A))
        g = 0
        for i in tail:
            for h in range(i, len(A)):
                z = a * A[i][h] - A[i][j] * A[j][h]
                A[i][h] = A[h][i] = z
                g = gcd(g, z)
        if g > 1:
            for i in tail:
                for h in tail:
                    A[i][h] //= g
    return rank


def replica_rank(H, kind):
    """Direct computational-basis cross-check, without using the Bell eigenvalues."""
    check(kind in ("t", "p"), "replica kind")
    A = [[F(0)] * 64 for _ in range(64)]
    for (k, a, b, c, d), value in H.items():
        for i, j in product(range(2), repeat=2):
            # P_k tensor P_k on |i,j>. The two phases of Y contribute i^2.
            f = i ^ (k in (1, 2))
            g = j ^ (k in (1, 2))
            sign = (-1) ** ((i + j) * (k in (2, 3)) + (k == 2))
            if kind == "p":
                row, col = 16 * (2 * f + g) + 4 * a + d, 16 * (2 * i + j) + 4 * b + c
            else:
                # Swap row and column of the entire second replica.
                row, col = 16 * (2 * f + j) + 4 * a + c, 16 * (2 * i + g) + 4 * b + d
            A[row][col] += sign * value
    return psd_rank(A, ("direct", kind))


def qubit(x):
    chain = certificate(x)
    counts = {}
    for i, kind in enumerate(PATH):
        for sign in (-1, 1):
            H = {t: chain[i + 1][t] + sign * chain[i][t] for t in KEYS}
            total = 0
            for ell in R:
                rank = psd_rank(block(H, kind, ell), (i, kind, sign, ell))
                counts[rank] = counts.get(rank, 0) + 1
                total += rank
            if kind != "r":
                check(replica_rank(H, kind) == total, ("direct replica rank", i, sign))
    check(counts == {9: 1, 10: 7, 15: 35, 16: 53}, "PSD rank census")
    print("Qubit PSD blocks by rank", sorted(counts.items()))
    print("Direct 64 by 64 replica checks", 2 * (len(PATH) - PATH.count("r")))
    return 3 * x * x / (1 + 3 * x * x)


# Directed square-root enclosures. All arguments below are rational.
def root(z):
    unit = 10**45
    a = isqrt(z.numerator * unit**2 // z.denominator)
    lo, hi = F(a, unit), F(a + 1, unit)
    check(lo * lo <= z < hi * hi, "square root")
    return lo, hi


def compare(d, p, new):
    # Sign of beta minus the right side, with p in replacement units.
    n, h = d - 1, d + 1
    B = tuple((1 - F(2, d * d)) * p + 2 * y / d for y in root(p * (1 - (1 - F(1, d * d)) * p)))
    if new:
        check(0 < p < 1 and n * p <= 1, "stationary point domain")
        a, b = F(0), F(1, h)

        def poly(t):
            return (1 - h * t) * (1 - t) * (1 - t + n * p * t) - p * (1 + n * t) * (
                1 + n * h * t * t
            )

        for _ in range(100):
            t = (a + b) / 2
            if poly(t) > 0:
                a = t
            else:
                b = t
        check(poly(a) >= 0 >= poly(b), "stationary point")

        def bound(y, z):
            return (
                (1 + n * y) ** 2 / ((1 + n * p * z / (1 - z)) ** 2 * (1 + n * h * z * z)) - 1
            ) / n

        lo, hi = bound(a, b), bound(b, a)
    else:
        gamma = F(h, d + 2)
        theta = F(d * d + d + 2, (d + 2) ** 2)
        r = 4 * (1 - gamma) + p * gamma * (3 - F(2, d))
        L = tuple((p * r - gamma + z) / 2 for z in root((gamma + p * r) ** 2 + 16 * p * theta))
        lo, hi = ((1 - p) ** 2 / (h + d * y) for y in reversed(L))
    check(lo <= hi, "interval ordering")
    if B[1] < lo:
        return -1
    if B[0] > hi:
        return 1
    raise ArithmeticError("unresolved endpoint comparison")


def display(z, k=12):
    v = z.numerator * 10**k // z.denominator
    return f"{v // 10**k}.{v % 10**k:0{k}d}"


def ln_bounds(x):
    # 1 <= y < 2 after multiplication by a power of two.
    def series(y):
        t = (y - 1) / (y + 1)
        check(0 <= t <= F(1, 3), "log reduction")
        s = 2 * sum(t ** (2 * i + 1) / (2 * i + 1) for i in range(32))
        return s, s + 2 * t**65 / (65 * (1 - t * t))

    check(0 < x <= 1, "log input")
    k = 0
    while x < 1:
        x *= 2
        k += 1
    a, b = series(x)
    c, d = series(F(2))
    return a - k * d, b - k * c


def hashing(q):
    # Natural logs divided by log(2).
    a, b = ln_bounds(1 - q)
    c, d = ln_bounds(q / 3)
    e, f = ln_bounds(F(1, 2))
    return 1 - ((1 - q) * a + q * c) / f, 1 - ((1 - q) * b + q * d) / e


def rate_check(q):
    # Mao and Fang, Table 3, columns 3 to 6, plus the endpoint from (69).
    table = """
    0.08 0.471029390
    0.10 0.372680765
    0.12 0.281945633
    0.14 0.200442564
    0.16 0.131684364
    0.18 0.080915978
    0.189 0.067307355623
    0.190 0.066169072633
    0.200 0.054846546425
    0.210 0.043639925805
    0.220 0.032550498602
    0.240 0.010729081199
    0.250 0
    """
    # Table 3, first pair of columns, giving gains above hashing.
    gains = """
    0.060 1.3184e-8
    0.072 7.72770e-7
    0.082 8.559862e-6
    0.096 9.8774936e-5
    0.115 9.47773200e-4
    0.147 9.945047569e-3
    """
    pairs = [tuple(map(F, row.split())) for row in gains.strip().splitlines()]
    first, delta = pairs[0]
    check(len(pairs) == 6 and len(table.strip().splitlines()) == 13, "node counts")
    check(all(t >= first and g >= delta for t, g in pairs), "first tabulated gain")
    for row in table.strip().splitlines():
        t, u = map(F, row.split())
        check(t >= first and u - hashing(t)[1] > delta, ("upper table", t))
    old = F(55858263627, 1055858263627)
    check(F("0.05") < old < q < F("0.055"), "qubit ordering")
    check(first == F("0.060") and 2 * old * (first - q) > delta, "chord slack")
    check(q == F(22968867, 422968867), "endpoint")
    check(4 * q / 3 == F(30625156, 422968867), "replacement endpoint")
    for x, digits in ((old, 52903183648), (q, 54303918779)):
        check(digits < x * 10**12 < digits + 1, "qubit decimal enclosure")
    check(display(old, 8) == "0.05290318", "Mao and Fang, Table 1, d=2")
    check(display(q - old) == "0.001400735131", "absolute increase")
    check(display(100 * (q / old - 1), 8) == "2.64773315", "relative increase")
    print("Qubit q, old and new", display(old), display(q))
    print("Qubit p, old and new", display(4 * old / 3), display(4 * q / 3))
    print("Qubit gain in q, relative percent", display(q - old), display(100 * (q / old - 1)))
    low, high = hashing(q)
    check(high - low < F(1, 10**28), "entropy precision")
    check(F("0.6095246063241892") < low <= high < F("0.6095246063241893"), "rate decimal")
    check(delta == F(103, 7812500000), "rate gap")
    print("Capacity at new endpoint", display(low, 16))
    print("Old upper function there", display(low + delta, 16))
    print("Strict rate improvement", delta)


# Each integer j represents the open interval (j, j+1) times 10^-12.
BRACKETS = [
    (3, 49499359551, 51524139572),
    (4, 49418482771, 51744696258),
    (5, 47681328862, 50075427272),
    (6, 45519732948, 47872663290),
    (7, 43327190306, 45588857854),
    (8, 41238298994, 43387602985),
    (10, 37505340743, 39418015268),
    (16, 29409542579, 30745664422),
    (32, 18842393186, 19467929638),
    (64, 11157948861, 11395253439),
    (100, 7718994001, 7836036652),
    (1000, 932410748, 934180871),
]


def dimensions():
    for d in range(3, 15):
        check(compare(d, F(1, 16), True) > 0, ("uniform cutoff", d))
    print("Dimension, old q, new q, safe new p (rounded downward)")
    printed = {3: "0.04949935", 4: "0.04941848"}
    for d, old, new in BRACKETS:
        if d in printed:
            check(display(F(old, 10**12), 8) == printed[d], ("Mao and Fang, Table 1", d))
        check(old + 1 < new, ("record comparison", d))
        for j, mode in ((old, False), (new, True)):
            f = F(d * d, 10**12 * (d * d - 1))
            check(compare(d, f * j, mode) < 0 < compare(d, f * (j + 1), mode), ("bracket", d, j))
            check(f * (j + 1) <= F(1, 16), ("range", d))
        print(d, display(F(old, 10**12)), display(F(new, 10**12)), display(f * new))


def main():
    pauli_signs()
    print("Main certificate, x =", X)
    q = qubit(X)
    rate_check(q)
    print("Additional feasible point using the same seeds, x =", X_EXTRA)
    extra = qubit(X_EXTRA)
    check(F("4.15e-7") < extra - q < F("4.16e-7"), "additional feasible point")
    check(display(extra, 14) == "0.05430433452038", "additional point decimal")
    print("Additional q, increase", display(extra, 14), display(extra - q, 14))
    dimensions()
    check(resource.getrlimit(resource.RLIMIT_AS) == (cap, cap), "address-space limit")
    print("Address space capped at", cap, "bytes")
    # VmHWM excludes any pre-exec high-water mark inherited from the launcher.
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    try:
        with open("/proc/self/status", encoding="ascii") as status:
            for line in status:
                if line.startswith("VmHWM:"):
                    peak = int(line.split()[1])
                    break
    except OSError:
        pass  # Use Linux ru_maxrss if procfs is unavailable.
    check(0 < peak * 1024 < 64_000_000, "peak RSS")
    print("Peak RSS in KiB", peak)
    print("PASS, 0 failures")


if __name__ == "__main__":
    main()
