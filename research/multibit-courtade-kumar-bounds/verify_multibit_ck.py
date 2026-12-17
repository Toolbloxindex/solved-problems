"""Exact certificate for the four-bit level-one and information bounds."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

# Each witness is a rectangle, quadratic coefficient, and frequency list.
# Rectangle scale 1000, coefficient scale C, frequency scale 20, tilt scale 100.
ROWS = (
    ((0, 0, 1540, 1700), 32040841195, (
        (36, 100, 31567312947), (72, 100, -664618789), (81, 100, -3108548571),
        (126, 100, 387283429), (135, 100, 600265534), (162, 100, -369780425),
        (234, 100, -145792970), (243, 100, 229035587), (279, 100, -80814464),
        (315, 100, 21417342),
    )),
    ((0, 0, 1700, 1770), 57896223244, (
        (9, 100, 344710498727), (45, 100, 23167405327), (54, 100, 40590354),
        (72, 100, -7281993431), (126, 100, 927035473), (135, 100, 109324879),
        (162, 100, -84607806), (171, 100, -426719345), (189, 100, 185685112),
        (252, 100, 48078466), (279, 100, -50750626), (315, 100, 14382797),
    )),
    ((0, 0, 1770, 1810), 76182380592, (
        (9, 100, 548160972630), (45, 100, 17983169450), (54, 100, 4628479580),
        (72, 100, -8473910256), (117, 100, 170555336), (126, 100, 1033216911),
        (162, 100, -89440128), (171, 100, -470482141), (189, 100, 63710800),
        (198, 100, 163798837), (288, 100, -30882075), (315, 100, 19974416),
    )),
    ((0, 0, 1810, 1950), 30973951666, (
        (36, 100, 19397301007), (45, 100, 12493712193), (72, 100, -6741159205),
        (81, 100, 5495087142), (90, 100, -8887846081), (108, 100, 4768476320),
        (162, 100, -682509174), (171, 100, -65963208), (198, 100, 92195625),
        (207, 100, 336835439), (243, 100, -267250558), (261, 100, 9807814),
        (270, 100, 104594712), (315, 100, -11444515),
    )),
    ((0, 0, 1950, 2070), 32686836806, (
        (36, 100, 24216414218), (45, 100, 10093772640), (72, 100, -5523743150),
        (81, 100, 1990464718), (90, 100, -6341540709), (108, 100, 4507995709),
        (153, 100, -196522189), (162, 100, -634141569), (198, 100, 269299156),
        (207, 100, 196277980), (234, 100, -132063461), (243, 100, -159615678),
        (261, 100, 90131054), (270, 100, 31587757), (315, 100, -8472316),
    )),
    ((0, 0, 2070, 2200), 35200258820, (
        (36, 100, 35282862015), (45, 100, 2123575509), (81, 100, -6846600475),
        (90, 100, -2165832616), (99, 100, 1130661811), (108, 100, 3601667796),
        (153, 100, -569264457), (162, 100, -378882642), (198, 100, 519575708),
        (234, 100, -270865319), (243, 100, -61194424), (261, 100, 151898604),
        (297, 100, -9166616), (315, 100, -7636861),
    )),
    ((0, 0, 2200, 2330), 37094053286, (
        (27, 100, 3674903533), (36, 100, 37498385767), (72, 100, 1719678263),
        (81, 100, -11594048636), (99, 100, 4090226550), (108, 100, 1423532549),
        (153, 100, -614999963), (162, 100, -314142611), (189, 100, 248279780),
        (198, 100, 317559334), (225, 100, -140311460), (234, 100, -211123265),
        (252, 100, 149708818), (315, 100, -7668340),
    )),
    ((0, 0, 2330, 2465), 40531506297, (
        (27, 100, 18505140841), (36, 100, 31646397250), (81, 100, -9922282581),
        (90, 100, -1749334612), (99, 100, 6472085667), (108, 100, 648863161),
        (144, 100, -432394962), (153, 100, -727272521), (189, 100, 639364303),
        (198, 100, 4344989), (225, 100, -400695746), (234, 100, -7248270),
        (252, 100, 209347752), (279, 100, -38248543), (288, 100, -6973983),
    )),
    ((0, 0, 2465, 2600), 37188126456, (
        (27, 100, 811401179), (36, 100, 43721337696), (72, 100, -11217007559),
        (81, 100, 6195474344), (90, 100, -11547964864), (99, 100, 10212222217),
        (135, 100, -138692758), (144, 100, -1208594754), (180, 100, 191167479),
        (189, 100, 464819490), (216, 100, -212450375), (225, 100, -230481687),
        (252, 100, 258882489), (261, 100, 20044763), (270, 100, -111938640),
    )),
    ((0, 0, 2600, 2850), 39429567081, (
        (27, 100, 13104100226), (36, 100, 39303445259), (72, 100, -13463990271),
        (90, 100, 7249651391), (99, 100, -8547202898), (108, 100, 9887215600),
        (126, 100, -3079853686), (135, 100, -631124200), (171, 100, 3691668),
        (180, 100, 729396640), (207, 100, -105107498), (216, 100, -422968120),
        (243, 100, 110330095), (252, 100, 244597571), (279, 100, -239486751),
        (297, 100, 94165850),
    )),
    ((0, 0, 2850, 3200), 46492112115, (
        (27, 100, 59757898252), (36, 100, 13600743402), (81, 100, -51659263362),
        (90, 100, 95816844550), (99, 100, -93229615632), (108, 100, 63857430091),
        (117, 100, -22761224514), (153, 100, 68875540), (162, 100, 1129424954),
        (198, 100, -312673526), (207, 100, -304398531), (234, 100, 432116890),
        (261, 100, -12537242), (270, 100, -286129936), (288, 100, 9010825),
        (297, 100, 221452640), (315, 100, -94078478),
    )),
    ((750, 875, 1500, 1625), 103272233294, (
        (9, 100, 926665689986), (54, 100, 5611605425), (108, 100, -882409131),
        (162, 100, 374814172), (171, 100, -126093027), (270, 100, -66986832),
        (279, 100, 28679551), (90, 103, -370169713), (99, 103, -5298674),
        (288, 110, 34261664),
    )),
    ((750, 875, 1625, 1750), 51685806751, (
        (18, 100, 116118575110), (27, 100, 1823931607), (63, 100, 4117627250),
        (99, 100, -1597588923), (153, 100, 393874485), (162, 100, 214682595),
        (189, 100, -252615387), (243, 100, 31052636), (279, 100, -105556387),
        (288, 100, 118327787), (315, 100, -19559232), (81, 103, -479344804),
        (99, 103, -240569363),
    )),
    ((750, 875, 1750, 1875), 31499674300, (
        (27, 100, 22521799580), (36, 100, 10462758561), (72, 100, 2342051161),
        (90, 100, -1996249540), (99, 100, -972174558), (144, 100, 320245700),
        (153, 100, 438324989), (189, 100, -63769322), (198, 100, -326483071),
        (234, 100, 177270264), (270, 100, -38916825),
    )),
    ((750, 875, 1875, 2000), 29237586039, (
        (27, 100, 4910074670), (36, 100, 22561617205), (72, 100, -1927560402),
        (81, 100, 4802525777), (90, 100, -4948412982), (144, 100, 733508758),
        (153, 100, 92970228), (189, 100, -255453657), (198, 100, -172913459),
        (225, 100, 17406661), (234, 100, 224131802), (261, 100, -83388181),
    )),
    ((875, 937, 1625, 1750), 108473475717, (
        (9, 100, 975683669017), (54, 100, 6014257124), (99, 100, -295506903),
        (108, 100, -373752767), (162, 100, 387749405), (270, 100, -95345552),
        (279, 100, 101409536), (90, 103, -244271666), (99, 103, -458902791),
        (171, 103, -110760025),
    )),
    ((875, 1000, 1500, 1625), 80541270969, (
        (9, 100, 685829872738), (54, 100, 5825804966), (99, 100, -162916068),
        (108, 100, -407896414), (162, 100, 144206517), (99, 103, -347919701),
        (207, 110, 25555253),
    )),
    ((875, 1000, 1750, 1875), 128225434650, (
        (9, 100, 1182305849241), (54, 100, 6042892500), (99, 100, -665699310),
        (153, 100, 361769421), (162, 100, 143787908), (171, 100, -186368572),
        (270, 100, -114541624), (279, 100, 94547959), (288, 100, 24920363),
        (90, 103, -405144601), (99, 103, -659639516),
    )),
    ((875, 1000, 1875, 2000), 50957659027, (
        (18, 100, 95292960830), (27, 100, 13012310906), (63, 100, 4373383194),
        (90, 100, -2525795902), (99, 100, -179431243), (144, 100, 498454941),
        (153, 100, 326954864), (189, 100, -434160584), (198, 100, -11525999),
        (225, 100, 167217955), (270, 100, -31783929), (288, 100, 5069958),
        (90, 103, -419520815),
    )),
    ((937, 968, 1687, 1750), 105283631197, (
        (9, 100, 940891159490), (54, 100, 6171696528), (99, 100, -161625975),
        (108, 100, -170392164), (162, 100, 356800546), (171, 100, -161590812),
        (270, 100, -60560055), (279, 100, 54538717), (90, 103, -479864113),
        (99, 103, -640119173),
    )),
    ((937, 1000, 1625, 1687), 55075505638, (
        (9, 100, 279964185323), (18, 100, 40948589765), (54, 100, 5659693161),
        (99, 100, -275462008), (108, 100, -225036260), (162, 100, 112215809),
        (270, 100, -16137797), (99, 103, -584402383),
    )),
    ((968, 1000, 1687, 1718), 29326823607, (
        (18, 100, 20208814910), (27, 100, 14552344182), (54, 100, 5048214281),
        (99, 100, -389975284), (108, 100, -190734757), (162, 100, 134968241),
        (270, 100, -49476481), (279, 100, 34819763), (99, 103, -545956843),
    )),
    ((968, 1000, 1718, 1750), 101677776674, (
        (9, 100, 902685779261), (54, 100, 6206581519), (99, 100, -388371126),
        (162, 100, 170731022), (270, 100, -80551205), (279, 100, 72615655),
        (99, 103, -802592451), (81, 110, -198204907),
    )),
)
C = 10**11
D = 10**30
GRID = 500
UNIT = 10**9
GAP = F(1, 20000)


def require(ok, msg):
    if not ok:
        raise ArithmeticError(str(msg))


def ceil(n, d):
    return -((-n) // d)


@lru_cache(maxsize=90000)
def cosine(p, q):
    """Integer enclosure of D cos(p/q), using seven angle doublings."""
    require(0 <= p <= 128*q and q > 0, 'cosine domain')
    m = p*p
    n = (128*q)**2
    # Interval Horner recursion 1 - z^2 R / ((2j-1)(2j)).
    lo = hi = D
    for j in range(13, 0, -1):
        den = n*(2*j-1)*(2*j)
        lo, hi = D-ceil(m*hi, den), D-m*lo//den
    err = ceil(D, factorial(27))
    lo -= err
    hi += err
    for _ in range(7):
        mn = 0 if lo <= 0 <= hi else min(lo*lo, hi*hi)
        mx = max(lo*lo, hi*hi)
        lo = max(-D, 2*mn//D-D)
        hi = min(D, ceil(2*mx, D)-D)
    require(lo <= hi, 'cosine enclosure')
    return lo, hi


def power_up(x, exponent):
    """Upper bound in scale D, integer exponent."""
    require(0 <= x <= D and exponent >= 0, 'power domain')
    z = D
    while exponent:
        if exponent & 1:
            z = ceil(x*z, D)
        x = ceil(x*x, D)
        exponent >>= 1
    return z


def fractional_up(x, w):
    """Upper bound for (x/D)^((UNIT/w)^2) in scale D."""
    require(0 < w <= UNIT and 0 <= x <= D, 'fractional power domain')
    for _ in range(24):
        x = isqrt(x*D)+1
        x = min(D, x)
    return power_up(x, ((1 << 24)*UNIT**2)//(w*w))


@lru_cache(maxsize=60000)
def envelope(j, l, r):
    """Upper bound for |cos(j w / 20)|^(1/w^2) on one interval."""
    den = 20*UNIT
    if 2*j*r <= 3*den:
        if l == 0:
            n = 1 << 36
            return power_up(ceil(D*800*n, 800*n+j*j), n)
        x = cosine(j*l, den)[1]
        return fractional_up(x, l)
    topl = max(map(abs, cosine(j*l, den)))
    topr = max(map(abs, cosine(j*r, den)))
    err = ceil(D*(j*(r-l))**2, 8*den**2)
    return fractional_up(min(D, max(topl, topr)+err), r)


def coverage():
    intervals = []
    boxes = []
    for rect, b, terms in ROWS:
        a, c, l, h = rect
        require(b > 0 and all(0 < j <= 315 and z >= 100 for j,z,d in terms), rect)
        require(l < h, rect)
        if c:
            require(750 <= a < c <= 1000 and 1500 <= l < h <= 2000, rect)
            boxes.append(rect)
        else:
            require(a == 0 and (h <= 1810 or l >= 2200 or 1810 <= l < h <= 2200), rect)
            require(all(z == 100 for j,z,d in terms), rect)
            intervals.append((l,h))

    def tile(iv, left, right):
        for l,h in sorted(iv):
            require(l == left and l < h, (iv,left))
            left = h
        require(left == right, (iv,right))

    tile(intervals, 1540, 3200)
    cuts = sorted({750,1000} | {t for a,c,l,h in boxes for t in (a,c)})
    for x,y in zip(cuts, cuts[1:]):
        tile([(l,h) for a,c,l,h in boxes if a <= x and y <= c], 1500, 2000)
    return len(intervals), len(boxes)


def intercept(rect, b, terms):
    """Smallest grid-derived upper intercept, returned as a Fraction."""
    a,c,l,h = rect
    # H=(l+h)/2000, A=(a+c)/2000, T=(a*c+l*h+2400000)/2000000
    # twice the average hinge is (Hx+A-T)_+ + (Hx-A-T)_+
    # Work in units of 1/(C D), clearing GRID by the choice of C.
    t = a*c+l*h+2400000
    require(C % (4000000*GRID) == 0 and C % (GRID**2) == 0, 'grid scale')
    tot = sum(abs(d) for j,z,d in terms)
    curv = 800*b + sum(abs(d)*j*j for j,z,d in terms)
    require(16*b*2000 >= (l+h)*C, ('tail derivative',rect))
    require(8000*(l+h) >= t+1000*(a+c) and t > 1000*(a+c), ('hinges',rect))
    tail = F(8*(l+h),2000)-F(t,2000000)+F(tot-64*b,C)
    worst = None
    for i in range(8*GRID+1):
        u = 1000*(l+h)*i-t*GRID
        v = 1000*(a+c)*GRID
        loss = (max(0,u+v)+max(0,u-v))*(C//(4000000*GRID))
        val = loss*D
        for j,z,d in terms:
            clo, chi = cosine(j*i,20*GRID)
            val -= d*(clo if d >= 0 else chi)
        # Compare after multiplying by GRID^2 to keep the quadratic exact.
        val = val*(GRID*GRID)-b*i*i*D
        if worst is None or val > worst:
            worst = val
    return max(tail, F(worst, C*D*GRID**2)+F(curv, 3200*C*GRID**2))


def verify_row(row):
    rect,b,terms = row
    a,c,l,h = rect
    if c:
        wmax = ceil(UNIT*c,l)
    elif 1810 <= l and h <= 2200:
        wmax = 42*UNIT//100
    else:
        wmax = ceil(1000*UNIT,l)
    constant = intercept(rect,b,terms)
    room = F(1,10)-GAP-constant-F(b,C)
    require(room > 0 and 0 < wmax < UNIT, ('room',rect))
    cap = (room.numerator*C*D)//room.denominator
    boundary = 53*UNIT//100
    leaves = 0
    for lo,hi,small in [(0,min(wmax,boundary),True),(boundary,wmax,False)]:
        if lo >= hi:
            continue
        coeff = [(j,ceil(abs(d)*z**9,100**9) if small else ceil(abs(d)*100,z))
                 for j,z,d in terms]
        todo = [(lo,hi)]
        while todo:
            x,y = todo.pop()
            value = sum(d*envelope(j,x,y) for j,d in coeff)
            if value <= cap:
                leaves += 1
                continue
            require(y-x > 1, ('frequency bound',rect,x,y,F(value-cap,C*D)))
            mid = (x+y)//2
            todo.extend(((x,mid),(mid,y)))
    return leaves


def exp_lower(n, terms):
    return sum(F(n**j, factorial(j)) for j in range(terms+1))


def scalar_checks():
    s = F(12,5)
    tau = F(53,100)
    low = F(181,100)
    r = F(42,100)
    require(F(154,100)**2 < s and F(256,25) < (F(1,10)-GAP)*exp_lower(5,10), 'outer')
    require(low*r > F(3,4) and low**2-1 > F(9,4), 'first coefficient')
    require(F(11,5)**2*(1-r*r) <= 4, 'residual norm')
    require(4*tau*tau > 1 and 2*F(2,3)**2 < F(9,10), 'count')
    require(F(3,2) < F(100,53) < F(19,10), 'sigma endpoints')
    for sig in [F(3,2),F(100,53)]:
        require(F(4,5)-2*(1-tau*sig)**2-F(1,20)*sig**2 >= F(3,5), 'margin')
    for l,h in [(15,16),(16,17),(17,19)]:
        v = F(h*h,1000)
        require(2*tau*F(l,10)-F(4,5) > v, 'moment monotonicity')
        value = F(5,24)
        for j in range(1,5):
            g = 2*j*tau*F(l,10)-F(4,5)+v*F(1,2)
            value += comb(4,j)*81*v*F(g.denominator**3,512*g.numerator**3)
        require(value < F(11,25), 'concentrated moment bound')
    require(F(1,8)*(F(1,2)-F(11,25)) == F(3,400), 'moment saving')
    d = 16*GAP
    u = F(400,3)*GAP
    require(d == F(1,1250) and u == F(1,150), 'near regime')
    require(d < F(1,100) and F(4,5)-(d+u)*F(1,2) > F(3,4), 'head threshold')
    require(2*GAP + 64*15*u**3 < F(1,2000), 'stability')
    x = F(3,2)
    require(1-x**2*F(1,2)+x**4*F(1,24)-x**6*F(1,720) > 0, 'cosine sign')
    require(F(4,3)**4 > 3 and F(9,8)**4 > F(3,2) and 4**4 >= 100, 'fourth roots')
    rho = F(1,400)
    b = F(8,5)
    require(F(4,3)*F(9,8)+12*rho < b, 'fourth norm')
    require(F(1,2)+b*b*F(1,2)+b**4*F(1,3) < 4 and 8*rho**2 <= GAP, 'Taylor')
    delta = F(1,2000)
    require(exp_lower(9,15) > 4000 and exp_lower(5,10) > 100, 'log bounds')
    require(2+32*delta <= 3 and 2 <= 3*(1-rho*rho), 'local comparison')
    require(delta*34+3*rho*rho < F(4,5)*(F(1,16)-delta)*(1-rho)**4, 'local error')
    # Chi-squared estimates of (36)
    x = F(1,128**2)
    cell = F(1,16)
    require((1-6*cell)*x < GAP and 51*x < 1, 'chi-squared gap')
    require(F(8,5)*cell-18*delta >= cell+delta, 'chi-squared stability')
    require(33*cell+1 < 51*(cell-delta), 'chi-squared remainder')
    require(F(141,100)**2 < 2 and 1+(F(141,100)+2)**2 > F(71,20)**2, 'induction 3')
    require(1+(F(71,20)+4)**2 > F(38,5)**2 and 36+(2+F(38,5))**2 > 128, 'induction 5')


def low_noise_checks():
    """Uniform comparisons on the scales of (4), without constructing the towers."""
    # For integers m >= 2, log_2 m <= m. The exponent comparisons
    # below use R >= 1000 k M, N >= R^10, P >= N^1000.
    require(32768 >= 10+2 and 8*2 >= 10 and 8*5**3 >= 1000, 'tower growth')
    require(32768 >= 4*1024*4+10+2, 'slice size')
    require(2**20*factorial(20) <= 2**1000 and 20*7 >= 8*13, 'time')
    require(F(3,1000) < F(1,8) and F(4,1000) <= F(1,100), 'scale exponents')
    # Treat L >= 2^1000 and k,M <= L^(1/1000). Each pair says
    # coefficient * L^(exponent/1000) <= L^(target/1000).
    def dominates(coeff, exponent, target):
        require(target >= exponent and coeff <= 2**(target-exponent), 'scale comparison')
    dominates(4,1-12000,-8000)
    dominates(6,1-12000,-10)
    dominates(4,250+2+1500-12000,-8000)
    dominates(4,1-12000,-8000)
    # (23) with 1/L <= epsilon <= 1/10
    require(5-2-2 >= 10*F(1,10), 'gradient slack')
    # The first term after (24) uses 2 (2k)^(3/2) <= k d for d>=1000k.
    require(4*2**3 <= 1000**2, 'projection')
    # (26), multiplying each of the four errors by 16 R^2 N.
    dominates(16,4-12000,0)
    require(16 <= 2**6 and 80 < 2**17, 'fine approximation')
    dominates(32,4-7000,0)
    require(16 <= 1000 and 3 < 1000, 'rounding')
    # (28) and (29)
    require(4*256 == 1024 and exp_lower(4,4) > 16, 'rare projection')
    dominates(4,1,10)
    dominates(8,10-12000,-1000)
    require(F(5,256)+F(1,100) < F(1,4), 'rare upper')
    require(1-F(2,100)*F(100,98)**2-F(1,8)-F(4,100) > F(1,2), 'rare lower')
    require(F(1,4)-F(1,100) > F(1,5), 'log separation')


def atan_partial(n, last):
    return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(last+1))


GD = 10**120
# Bounds on the standard normal density at zero in units 1/GD.
normal_lo = 3989422804014326*(GD//10**16)
normal_hi = 3989422804014327*(GD//10**16)


def normal_check():
    pi_lo = 16*atan_partial(5,15)-4*atan_partial(239,4)
    pi_hi = 16*atan_partial(5,16)-4*atan_partial(239,5)
    t2 = F(5,12)
    t4 = F(120,119)
    require(2*F(1,5) == t2*(1-F(1,25)), 'first doubling')
    require(2*t2 == t4*(1-t2*t2) and t4-F(1,239) == 1+t4*F(1,239), 'Machin')
    require(2*pi_hi*normal_lo**2 < GD*GD < 2*pi_lo*normal_hi**2, 'normalization')


def series(x, y, integrated, last, upward):
    """Directed enclosure of a polynomial in -x^2/(2 y^2) at scale GD."""
    z = x*x
    v = 2*y*y
    val_lo = val_hi = 0
    for j in range(last,-1,-1):
        den = factorial(j)*(2*j+1 if integrated else 1)
        val_lo,val_hi = GD//den-ceil(z*val_hi,v),ceil(GD,den)-z*val_lo//v
    return val_hi if upward else val_lo


def normal_bound(x, y, integrated=True, upward=False):
    require(0 <= x <= 5*y and y > 0, 'normal series range')
    factor = normal_hi if upward else normal_lo
    val = series(x,y,integrated,64 if upward else 63,upward)
    require(val >= 0, 'normal series sign')
    p,q = (val*factor*x,GD*y) if integrated else (val*factor,GD)
    return (GD//2 if integrated else 0)+(ceil(p,q) if upward else p//q)


def halfspaces():
    roots = [0,6744897501,11503493803,15341205443,18627318674,21538746940]
    bins = [636619,1615711,2712043,3872013,5072454,6301028]
    scale = 10**10
    for k,(x,n) in enumerate(zip(roots,bins),1):
        m = 2**k
        if x:
            require(normal_bound(x,scale,True,True) < GD-GD//m, 'quantile left')
        require(normal_bound(x+1,scale) > GD-GD//m, 'quantile right')
        low = normal_bound(x+1,scale,False)
        high = normal_bound(x,scale,False,True)
        require(n*GD**2 < (m*low)**2*10**6 and (m*high)**2*10**6 < (n+1)*GD**2, 'halfspace')
    return bins


def gaussian_checks():
    normal_check()
    bins = halfspaces()
    require(exp_lower(12,16) > 100000, 'Gaussian tail')
    size = 250
    phi = [normal_bound(i,size) for i in range(5*size)]
    require(all(GD//2 <= p <= GD for p in phi), 'CDF range')
    for m,cap in [(32,F(47,10)),(64,F(29,5)),(128,F(349,50))]:
        require(m == 1 << (m.bit_length()-1) and cap+F(1,100) < m.bit_length()-1, 'output size')
        total = 0
        for i,p in enumerate(phi):
            for _ in range(m.bit_length()-1):
                p = (p*p)//GD
            total += (2*i+1)*(GD-p)
        bound = F(m,m-1)*(F(total,size*size*GD)+F(2*m,500000))
        require(bound < cap, ('Gaussian comparison',m,bound))
        print('Gaussian',m,'upper bound',cap)
    require(2*128*24 < 2**14 and 128*48 < 2**13, 'small and retained cells')
    require(F(128*48,2**24)+F(8,2048)+F(2**10*2048**3*2**13,2**74) < F(1,100), 'replacement')
    return bins


def main():
    scalar_checks()
    low_noise_checks()
    print('Scalar and scale comparisons passed')
    a,b = coverage()
    counts = [verify_row(row) for row in ROWS]
    print('Boxes',a,b,'certified frequency intervals',sum(counts))
    print('Level-one gap outside concentrated case', GAP)
    bins = gaussian_checks()
    print('Halfspace millionth bins', *bins)
    print('All exact checks passed')


if __name__ == '__main__':
    main()
