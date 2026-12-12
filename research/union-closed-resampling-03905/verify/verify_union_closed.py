"""Exact zero-float verifier for the 781/2000 union-closed frequency bound. Python 3, standard library only."""
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import lcm

if not __debug__:
    raise RuntimeError("Run without -O")

S = 10**20
N = 10**7
ZERO, ONE, HALF = F(0), F(1), F(1, 2)
s, w = F(1219, 2000), F(8, 25)
lam = 1/w-2
J = 24
gap = F(11, 100000)
slack = F(1, 4000)
bins = [(F(k,100), F(l,1000), F(u,1000)) for k,l,u in
        [(350,400,700), (160,160,400), (60,60,160), (13,16,60)]]

def ceildiv(a,b):
    assert b > 0
    return -((-a)//b)

def ceil_scaled(x):
    return ceildiv(x.numerator*S,x.denominator)

# For 0 <= u/v <= 1/3, return a lower bound for
# W log((v+u)/(v-u)) with absolute error below 30.
W = 10**27
terms = 29
assert W*9 < 4*(2*terms+1)*3**(2*terms+1)
def mant(u,v):
    assert 0 <= 3*u <= v and v > 0
    z = 2*W*u
    den = v
    out = 0
    uu, vv = u*u, v*v
    for i in range(1,2*terms,2):
        out += z//(den*i)
        z *= uu
        den *= vv
    return out

logtwo = mant(1,3)
@lru_cache(maxsize=200000)
def log_bounds(x):
    a,b = x.numerator,x.denominator
    assert a > 0 and b > 0
    k = a.bit_length()-b.bit_length()
    if k >= 0:
        b <<= k
    else:
        a <<= -k
    if a < b:
        a *= 2
        k -= 1
    t = mant(a-b,a+b)+k*logtwo
    lo = t+min(k,0)*30
    hi = t+(1+max(k,0))*30
    return F((lo*S)//W,S), F(ceildiv(hi*S,W),S)

@lru_cache(maxsize=100000)
def ent(x):
    assert 0 <= x <= 1
    if x == 0 or x == 1:
        return ZERO,ZERO
    ll,lh = log_bounds(x)
    rl,rh = log_bounds(1-x)
    return -x*lh-(1-x)*rh,-x*ll-(1-x)*rl

def check_grid(nodes):
    assert nodes[0] == 0 and nodes[-1] == 1 and len(nodes) == 121
    for a,b in zip(nodes,nodes[1:]):
        assert a < b
        m = (a+b)/2
        dl,dh = log_bounds((1-m)/m)
        for t in (a,b):
            assert ent(m)[1]+max(dl*(t-m),dh*(t-m))-ent(t)[0] < gap
    assert 1-s == F(781,2000) > F(3888,10000) > F(38271,100000)
    assert log_bounds(2)[1] < bins[0][2]
    assert all(l == u2 for (_,l,_),(_,_,u2) in zip(bins,bins[1:]))
    assert slack > (1+2*w)*gap + F(7,200000) and lam > 1
    q = F(199,200)
    assert s*ent(q)[0]/q > bins[-1][1]+gap
    assert (1-w/4)*s*ent(q*q)[0] > F(20001,20000)*q*ent(q)[1]
    # Monotonicity check in the low entropy case
    assert log_bounds(1+q)[0] > F(1,2)
    assert log_bounds(200)[0] > 2 and log_bounds(200)[1] < 6
    assert 2*q*(HALF-F(6,200)) > F(36,200)

# Exp upper bound in units of S for the exponent n/S.
# Use e^x <= (1-x/M)^(-M) and round up at each squaring.
M = 2**25
def exp_up(n):
    n = max(n, -40*S)
    assert n < 100*S
    x = ceildiv(M*S*S,M*S-n)
    for _ in range(25):
        x = (x*x+S-1)//S
    return x

def aux(a,t,m,d):
    # Return the upper A, the lower g(a)-aB, and bounds on g'(a)-B.
    if not a:
        return ZERO,ZERO,(ZERO,ZERO)
    A = log_bounds(1+m*a*d/t)[1] if t else ZERO
    bl,bh = log_bounds(1+t/(m*a*d)) if t else (ZERO,ZERO)
    if a == 1:
        return A,-bh,(ZERO,ZERO)
    hl,hh = ent(a*a)
    ul,uh = log_bounds((1-a*a)/(a*a))
    return A,hl/a-a*bh,(2*ul-hh/(a*a)-bh,2*uh-hl/(a*a)-bl)

def row_data(x,y):
    t = x*y
    m = 1-t
    if not m:
        return None
    a,b = x*(1-y)/m, y*(1-x)/m
    d = (a+b)/2
    A,ga,da = aux(a,t,m,d)
    C,gb,db = aux(b,t,m,d)
    G = (ga+gb)/2
    D = lcm(a.denominator,b.denominator)
    weights = (int(D*a),int(D*b),int(D*(1-a-b)))
    assert min(weights) >= 0 and sum(weights)==D
    base = (w*t*(A+C)/2-ent(t)[0])/(w*m)
    return m,a,b,d,G,da,db,D,weights,base

def check_pair(row,k,P,tag):
    if row is None:
        assert P <= 0,tag
        return
    m,a,b,d,G,da,db,D,weights,base = row
    r0 = min(HALF,max(ZERO,F(1,4)+d/2-G/(2*k)))
    # Required exponent numerator for each outcome is bounded above
    # by c0 + c1*r - k*r^2 + slope_j*(r-r0).
    c0 = base+P/(w*m)+k/(16*J*J)-k*d/2
    c1 = k*(HALF+d)-G
    fixed = ceil_scaled(c0)
    linear = ceil_scaled(c1)
    slopes = []
    for j,p in enumerate(weights):
        if not p:
            continue
        u,v = a-(j==0),b-(j==1)
        la,ha = [u*(z-k)/2 for z in da]
        lb,hb = [v*(z-k)/2 for z in db]
        low,high = min(la,ha)+min(lb,hb),max(la,ha)+max(lb,hb)
        slopes.append((p,-ceil_scaled(-low),ceil_scaled(high)))
    den = 2*J
    rn,rd = r0.numerator,r0.denominator
    ks = int(k*S)
    assert ks == k*S
    for i in range(J+1):
        poly = (fixed*den+linear*i)*den-ks*i*i
        diff = i*rd-rn*den
        # tau = 9/8 - 2r
        tau_num = 9*den-16*i
        total = 0
        for p,sl,sh in slopes:
            q = poly*rd+(sl if diff<0 else sh)*diff*den
            e = ceildiv(8*q,den*rd*tau_num)
            total += p*exp_up(e)
        assert total <= S*D,(tag,i,total,S*D)

def read_data():
    raw,coeff = json.loads(DATA)
    assert len(coeff) == len(bins) and all(type(v) is int for v in raw)
    x = [F(v,N) for v in raw]
    check_grid(x)
    assert lam == F(9,8)
    tables = []
    for rows in coeff:
        assert len(rows)==len(x)
        assert all(len(rr)==3 and all(type(v) is int and v>=0 for v in rr)
                   for rr in rows)
        tables.append([[F(v,N) for v in rr] for rr in rows])
    return x,tables

def certificate():
    x,tables = read_data()
    h = [ent(v) for v in x]
    n = len(x)
    worked = 0
    for i,j in combinations_with_replacement(range(n),2):
        row = row_data(x[i],x[j])
        for (k,l,u),table in zip(bins,tables):
            def potential(u_idx,v_idx):
                A,B,C = table[u_idx]
                return A*(x[v_idx]-s)+B*(h[v_idx][1]-l)+C*(u-h[v_idx][0])
            P = (h[i][1]+h[j][1])/2+slack+potential(i,j)+potential(j,i)
            check_pair(row,k,P,(k,i,j))
            worked += 1
    print("Certificate OK.",worked,"unordered rows including all bins.")

# Independent checks on examples. They do not enter the proof.
def closed(fam):
    return all(a|b in fam for a in fam for b in fam)

def max_count(fam,n):
    return max(sum((a>>i)&1 for a in fam) for i in range(n))

def closure(seeds):
    out = set()
    for x in seeds:
        out |= {x}|{x|y for y in out}
    return out

def add(a,b):
    return a[0]+b[0],a[1]+b[1]

def neg(a):
    return -a[1],-a[0]

def mul(c,a):
    assert c >= 0
    return c*a[0], c*a[1]

def diff(a,b):
    return add(a,neg(b))

def check_sign(a):
    # A zero-containing enclosure is only a consistency check.
    assert a[1] >= 0 and a[1]-a[0] < F(1,10**14)

def binary(table,total):
    out = (ZERO,ZERO)
    for n,z in table.values():
        out = add(out,mul(F(n,total),ent(F(z,n))))
    return out

def tally(table,key,n,z):
    if key not in table:
        table[key] = [n,z]
    else:
        table[key][0] += n
        table[key][1] += z

def direct(dist,n):
    # Integer input weights. Enumerate decompositions by their common union.
    W0 = sum(dist.values())
    W2 = W0*W0
    by_z = {}
    for a,v in dist.items():
        for b,u in dist.items():
            by_z.setdefault(a|b,[]).append((a,b,v*u))
    size = {z:sum(v for a,b,v in pairs) for z,pairs in by_z.items()}
    mult = lcm(*size.values())
    T = W2*mult
    hz = (ZERO,ZERO)
    for mass in size.values():
        hz = add(hz,mul(F(mass,W2),log_bounds(F(W2,mass))))
    loss = usum = fsum = (ZERO,ZERO)
    used = 0
    for i in range(n):
        bit = 1<<i
        pre = bit-1
        e0,u0,oo,jz,ju,pen = {},{},{},{},{},{}
        for a,v in dist.items():
            tally(e0,a&pre,v,v if not a&bit else 0)
        e = binary(e0,W0)
        gain = post = (ZERO,ZERO)
        for z,pairs in by_z.items():
            group = {}
            rz = 0
            for x,y,v in pairs:
                key = (x&pre,y&pre)
                aa = 0 if x&bit else v
                bb = 0 if y&bit else v
                group.setdefault(key,[0,0,0])
                t = group[key]
                t[0] += v
                t[1] += aa
                t[2] += bb
                rz += aa
                tally(u0,key,v,0 if z&bit else v)
                tally(oo,(key,bool(z&bit)),v,aa)
                tally(oo,(key,2,bool(x&bit),bool(z&bit)),v,bb)
            for key,(v,va,vb) in group.items():
                a = F(va,v)
                if z&bit and a:
                    gain = add(gain,mul(F(v*rz,W2*size[z])/a,ent(a*a)))
                if z&bit:
                    assert 2*rz <= size[z] and va+vb <= v
                    post = add(post,mul(F(v,W2),ent(a)))
                    if v>va:
                        post = add(post,mul(F(v-va,W2),ent(F(vb,v-va))))
                for key2,(v2,va2,_) in group.items():
                    scale = mult//size[z]
                    joint = v*v2*scale
                    om = va*va2*scale
                    zero = joint if not z&bit else 0
                    tally(jz,(key,key2),joint,zero)
                    tally(ju,(key,key2),joint,om)
                    if om:
                        tally(pen,key,om,zero)
        u = binary(u0,W2)
        future = diff(binary(oo,W2),post)
        check_sign(future)
        hj = binary(jz,T)
        hu = binary(ju,T)
        pay = diff(gain,binary(pen,T))
        check_sign(diff(hu,add(hj,pay)))
        check_sign(diff(hu,mul(F(3,4),hj)))
        loss = add(loss,diff(u,hj))
        usum = add(usum,u)
        fsum = add(fsum,future)
        if sum(v for a,v in dist.items() if not a&bit) >= s*W0 and e[0]>0:
            score = add(u,mul(w,add(pay,mul(lam,future))))
            if e[1] <= bins[-1][1]+gap:
                score = mul(1-w/4,u)
            assert score[0]>e[1]
            used += 1
    g0 = diff(hz,usum)
    check_sign(diff(g0,loss))
    check_sign(diff(g0,fsum))
    check_sign(diff(fsum,g0))
    return used

def examples():
    # Exhaustive labeled subfamilies. Extra unused coordinates are allowed.
    counts = []
    tests = eligible = 0
    for n in range(1,5):
        tot = full = exact_half = 0
        for mask in range(2,1<<(1<<n)):
            fam = {i for i in range(1<<n) if (mask>>i)&1}
            if not closed(fam):
                continue
            tot += 1
            full += ((1<<n)-1 in fam)
            m = max_count(fam,n)
            assert 2*m >= len(fam)
            exact_half += 2*m==len(fam)
            eligible += direct(dict.fromkeys(fam,1),n)
            tests += 1
        counts.append((tot,full,exact_half))
    print("Nontrivial, full support, maximum exactly half by ground size:",counts)
    state = 1081
    def rand(modulus):
        nonlocal state
        state = (state*48271)%2147483647
        return state%modulus
    extra = []
    for n in range(2,8):
        top = (1<<n)-1
        for k in range(n+1):
            upper = {a for a in range(top+1) if a.bit_count()>=k}
            extra.extend([(n,upper),(n,upper|{0})])
        extra.append((n,{(1<<i)-1 for i in range(n+1)}))
        extra.append((n,{0,top}))
        extra.append((n,{0,1,2,3,top}))
        extra.append((n,{a for a in range(top+1) if (a&3) in (0,3)}))
        for p in (1,3,4,7):
            for _ in range(4):
                seeds = [sum(1<<i for i in range(n) if rand(10)<p)
                         for _ in range(7)]
                extra.append((n,closure(seeds+[top])))
    for n,fam in extra:
        assert closed(fam) and 2*max_count(fam,n)>=len(fam)
        if len(fam)<=18 and n<=6:
            eligible += direct(dict.fromkeys(fam,1),n)
            tests += 1
    print("Additional family tests:",len(extra))
    for n in (2,3,4,5):
        for p in (1,3,5,7):
            weights = {x:p**x.bit_count()*(10-p)**(n-x.bit_count())
                       for x in range(1<<n)}
            eligible += direct(weights,n)
            tests += 1
        for _ in range(10):
            weights = {x:rand(20)+1 for x in range(1<<n) if rand(3)>0}
            if weights:
                eligible += direct(weights,n)
                tests += 1
    print("Direct entropy audits:",tests,"eligible coordinate checks:",eligible)

def targeted():
    # Graph-generated examples and products of dependent two-bit chains.
    count = 0
    for n in range(3,8):
        path = [3<<j for j in range(n-1)]
        cycle = path+[1+(1<<(n-1))]
        star = [1+(1<<j) for j in range(1,n)]
        for edges in (path,cycle,star):
            for seed in ([],[0]):
                a = closure(edges+seed)
                assert closed(a) and 2*max_count(a,n)>=len(a)
                count += 1
    a = {0}
    for b in range(1,5):
        a = {4*x+y for x in a for y in (0,1,3)}
        assert closed(a) and 2*max_count(a,2*b)>=len(a)
        count += 1

    def entropy(dist):
        total = sum(dist.values())
        ans = (ZERO,ZERO)
        for mass in dist.values():
            ans = add(ans,mul(F(mass,total),log_bounds(F(total,mass))))
        return ans

    def actual(dist):
        # Construct U directly, without an entropy chain or forecasts.
        total = sum(dist.values())
        spl = {}
        for a,v in dist.items():
            for b,u in dist.items():
                z = a|b
                tab = spl.setdefault(z,{})
                tab[a] = tab.get(a,0)+u*v
        zlaw = {z:sum(tab.values()) for z,tab in spl.items()}
        ulaw = {}
        for z,tab in spl.items():
            for a,v in tab.items():
                for b,u in tab.items():
                    ulaw[a|b] = ulaw.get(a|b,0)+F(v*u,zlaw[z])
        assert sum(ulaw.values()) == sum(zlaw.values()) == total**2
        for i in range(max(dist).bit_length()):
            assert sum(v for a,v in dist.items() if not (a>>i)&1) >= s*total
        hx,hz,hu = map(entropy,(dist,zlaw,ulaw))
        assert (1-w)*hz[0]+w*hu[0] > F(20001,20000)*hx[1]
        return hz[1] < hx[0]

    tested = 0
    for n in range(1,6):
        # At the claimed endpoint the independent union alone loses entropy.
        product = {x:781**x.bit_count()*1219**(n-x.bit_count())
                   for x in range(1<<n)}
        assert actual(product)
        tested += 1
        for q in (610,650,707,800,900,995,999):
            # With probability 1-s/(q/1000) force the all-ones word.
            dist = {x:1219*(1000-q)**x.bit_count()*q**(n-x.bit_count())
                    for x in range(1<<n)}
            dist[(1<<n)-1] += (2*q-1219)*1000**n
            actual(dist)
            tested += 1
    print("Graph and product families:",count,"direct whole-law checks:",tested)


# Integer nodes, then one array of three nonnegative multipliers per bin.
# All inputs are in units of 1/N. The verifier trusts no optimization output.
DATA = """[
[
0,1713,6852,15413,27391,42776,61558,83725,
109262,138150,170371,205901,244717,286793,332098,380602,
432273,487074,544967,605914,669873,736799,806647,879369,
954915,1033233,1114270,1197970,1284276,1373128,1464466,1558227,
1654347,1752760,1853398,1956193,2061074,2167969,2276805,2387507,
2500000,2614206,2730048,2847445,2966317,3086583,3208160,3330966,
3454915,3579923,3705905,3832773,3960442,4088822,4217828,4347369,
4477358,4607705,4738320,4869115,5000000,5130885,5261680,5392295,
5522642,5652631,5782172,5911178,6039558,6167227,6294095,6420077,
6545085,6669034,6791840,6913417,7033683,7152555,7269952,7385794,
7500000,7612493,7723195,7832031,7938926,8043807,8146602,8247240,
8345653,8441773,8535534,8626872,8715724,8802030,8885730,8966767,
9045085,9120631,9193353,9263201,9330127,9394086,9455033,9512926,
9567727,9619398,9667902,9713207,9755283,9794099,9829629,9861850,
9890738,9916275,9938442,9957224,9972609,9984587,9993148,9998287,
10000000
],
[
[
[700029,7017,2492],[714095,7118,2506],[747938,7349,2539],[796735,7672,2585],
[857872,8069,2640],[929484,8526,2701],[1010124,9035,2767],[1098599,9591,2835],
[1193891,10188,2906],[1295111,10822,2976],[1401480,11489,3046],[1512288,12185,3115],
[1626903,12907,3182],[1744750,13650,3247],[1865289,14411,3309],[1988034,15185,3368],
[2112501,15966,3424],[2238252,16748,3476],[2364884,17525,3525],[2492026,18289,3570],
[2619323,19033,3612],[2746436,19750,3650],[2873051,20430,3684],[2998859,21066,3714],
[3123561,21648,3740],[3246564,22151,3761],[3367732,22575,3777],[3486999,22913,3789],
[3604140,23160,3798],[3718949,23311,3802],[3831267,23367,3803],[3940878,23318,3801],
[4047605,23172,3795],[4151266,22926,3786],[4251690,22582,3774],[4348700,22143,3758],
[4442177,21613,3739],[4531983,21002,3717],[4617984,20316,3691],[4700081,19565,3662],
[4778031,18753,3630],[4851705,17890,3595],[4920976,16986,3557],[4985714,16049,3517],
[5045793,15087,3474],[5101130,14115,3428],[5151634,13141,3379],[5197168,12174,3328],
[5237682,11220,3274],[5273239,10292,3216],[5303778,9392,3153],[5328976,8523,3087],
[5348685,7686,3018],[5362835,6887,2946],[5371285,6126,2869],[5373939,5407,2788],
[5370723,4732,2702],[5361668,4099,2608],[5346415,3510,2507],[5324545,2965,2397],
[5295741,2462,2277],[5259653,2004,2145],[5215700,1587,1996],[5163577,1214,1824],
[5102334,884,1622],[5030772,590,1376],[4947277,334,1058],[4845214,111,564],
[4731975,0,1],[4672001,0,1],[4633660,68,349],[4587475,137,504],
[4528316,196,567],[4468855,274,625],[4407317,372,672],[4342083,493,708],
[4271531,630,727],[4197677,790,742],[4120968,993,755],[4041084,1253,759],
[3957472,1588,755],[3870556,2045,749],[3780517,2721,739],[3687238,3819,727],
[3591218,5880,709],[3491965,10669,692],[3388553,23021,689],[3281341,45251,708],
[3172844,72525,744],[3064611,102636,791],[2956942,134270,850],[2850124,167301,919],
[2744396,201704,999],[2640043,237590,1087],[2537415,275389,1183],[2436568,314696,1289],
[2337722,355578,1403],[2241121,398033,1526],[2147028,442086,1656],[2055743,487858,1794],
[1967368,535059,1940],[1882100,583597,2092],[1800175,633415,2252],[1721822,684446,2418],
[1647275,736595,2591],[1576796,789769,2770],[1510485,843591,2954],[1448506,897757,3143],
[1391034,951937,3337],[1338239,1005754,3535],[1290272,1058788,3735],[1247274,1110572,3936],
[1209386,1160603,4136],[1176695,1208294,4333],[1149196,1252890,4526],[1126906,1293651,4711],
[1109791,1329741,4885],[1097733,1360205,5042],[1090477,1383924,5177],[1087498,1399571,5279],
[1087448,1405421,5326]
],
[
[295396,243,301],[307678,445,369],[337347,787,498],[380602,1138,654],
[435505,1467,829],[500688,1768,1017],[575092,2043,1216],[657877,2297,1421],
[748052,2531,1637],[844826,2748,1863],[947558,2948,2099],[1055653,3134,2346],
[1168571,3307,2602],[1285813,3469,2867],[1406925,3621,3138],[1531378,3763,3419],
[1658684,3894,3713],[1788431,4015,4018],[1920220,4127,4336],[2053599,4226,4667],
[2188213,4314,5012],[2323742,4391,5370],[2459819,4457,5747],[2596084,4514,6144],
[2732224,4561,6564],[2867938,4599,7008],[3002928,4628,7481],[3136899,4649,7983],
[3269558,4662,8520],[3400636,4668,9093],[3529856,4666,9709],[3656948,4657,10375],
[3781610,4640,11100],[3903625,4617,11892],[4022746,4588,12765],[4138698,4552,13733],
[4251289,4509,14815],[4360285,4461,16035],[4465413,4408,17420],[4566527,4349,19017],
[4663380,4286,20875],[4755746,4218,23061],[4843471,4146,25671],[4926325,4071,28825],
[5004107,3994,32679],[5076657,3916,37428],[5143803,3837,43303],[5205375,3760,50536],
[5261268,3685,59328],[5311418,3612,69777],[5355757,3542,81861],[5394182,3473,95442],
[5426734,3406,110275],[5453431,3340,126021],[5474238,3273,142509],[5489190,3205,159423],
[5498332,3135,176552],[5501663,3062,193787],[5499210,2988,210904],[5490879,2910,227831],
[5476720,2831,244446],[5456880,2748,260414],[5431339,2662,275747],[5400258,2572,290235],
[5363502,2480,303884],[5321126,2385,316574],[5273284,2286,328023],[5220153,2183,337975],
[5161761,2076,346375],[5097999,1966,353269],[5029052,1854,358364],[4955213,1736,361103],
[4876517,1615,361546],[4792867,1492,359621],[4704472,1367,355186],[4611698,1237,347325],
[4514470,1106,336433],[4412930,975,322480],[4307573,842,305649],[4198591,707,285015],
[4085924,575,261263],[3970020,452,234752],[3851049,332,204499],[3730186,224,172983],
[3610425,150,145326],[3494650,131,125498],[3380973,163,110179],[3268006,230,98055],
[3153826,311,85636],[3038678,392,71231],[2922857,481,56160],[2806727,579,40382],
[2691030,685,24195],[2576695,809,12079],[2463413,957,6718],[2349776,1124,4516],
[2235293,1308,3380],[2119858,1517,2679],[2003804,1760,2175],[1887717,2061,1756],
[1771585,2477,1393],[1655794,3185,1056],[1541069,5306,711],[1424612,30738,460],
[1306517,84643,431],[1193481,130528,446],[1085537,171172,480],[982046,207713,525],
[882927,241538,575],[788212,273675,625],[698379,305733,671],[613563,336884,715],
[534086,367033,757],[460357,396164,794],[392890,424226,828],[332422,451433,856],
[279479,476909,879],[234796,499765,897],[199514,519035,910],[175390,533017,919],
[165789,538476,925]
],
[
[89431,184120,269],[102345,177792,309],[133610,162047,391],[179025,138595,497],
[236578,109159,622],[304668,73878,770],[382186,33949,966],[469569,7150,1686],
[566898,4383,3644],[671627,3973,6857],[782804,3945,11932],[899414,4056,19713],
[1020861,4245,30194],[1146553,4478,43069],[1276217,4737,57420],[1409385,5014,72939],
[1545773,5300,89063],[1684889,5594,105802],[1826441,5891,122799],[1969935,6192,140202],
[2115110,6495,157703],[2261472,6798,175539],[2408766,7100,193422],[2556534,7402,211608],
[2704521,7702,229864],[2852304,8001,248402],[2999591,8296,267129],[3146051,8590,286112],
[3291305,8880,305497],[3435122,9167,325128],[3577003,9452,345525],[3716655,9732,366717],
[3853847,10009,388613],[3988316,10281,411208],[4119846,10550,434424],[4248188,10812,458263],
[4373119,11069,482688],[4494458,11320,507600],[4611976,11564,532999],[4725488,11801,558823],
[4834816,12031,585013],[4939771,12253,611544],[5040192,12467,638357],[5135921,12673,665389],
[5226801,12870,692604],[5312697,13058,719930],[5393469,13237,747334],[5468988,13406,774769],
[5539143,13566,802159],[5603829,13716,829445],[5662931,13856,856609],[5716359,13985,883593],
[5764033,14104,910340],[5805874,14211,936800],[5841813,14308,962928],[5871788,14394,988680],
[5895753,14468,1013999],[5913665,14531,1038830],[5925481,14583,1063153],[5931185,14623,1086896],
[5930760,14651,1110007],[5924184,14667,1132488],[5911470,14672,1154247],[5892620,14665,1175263],
[5867656,14647,1195476],[5836597,14616,1214864],[5799478,14574,1233384],[5756339,14520,1250999],
[5707235,14455,1267660],[5652224,14377,1283332],[5591373,14289,1297987],[5524754,14188,1311598],
[5452454,14076,1324126],[5374536,13945,1335859],[5291039,13770,1347761],[5202205,13575,1358771],
[5108412,13369,1367833],[5009977,13148,1374652],[4906900,12912,1379491],[4799573,12660,1381721],
[4687970,12397,1381693],[4572467,12119,1378877],[4453139,11829,1373423],[4330208,11526,1365214],
[4203989,11210,1353879],[4074442,10883,1339951],[3942188,10540,1322368],[3807064,10186,1301999],
[3669508,9817,1278245],[3529731,9434,1251085],[3387829,9038,1220817],[3244328,8624,1186656],
[3099279,8196,1149070],[2953244,7749,1107179],[2806794,7278,1059994],[2659313,6796,1010003],
[2511165,6305,957069],[2362730,5810,901078],[2214415,5315,842000],[2066661,4826,779985],
[1919962,4349,715394],[1774864,3892,648836],[1631976,3463,581187],[1491963,3069,513559],
[1355527,2719,447257],[1223395,2422,383676],[1096256,2185,324082],[974870,2005,268316],
[859441,1888,217704],[750134,1826,171840],[647022,1803,129675],[550145,1804,90362],
[459680,1817,53317],[375725,1857,20260],[297527,2213,3416],[224970,37413,554],
[162432,117385,428],[110327,180082,335],[69514,229890,244],[41471,265545,163],
[29854,282146,118]
],
[
[20332,250967,1],[32981,236835,33],[63945,202071,88],[109320,153211,168],
[167256,99489,261],[236498,49005,358],[316142,10239,503],[405786,2774,1224],
[504038,2936,1270],[610315,14922,557],[724090,54922,464],[843643,91753,409],
[968334,123527,350],[1097589,149402,278],[1230864,168629,181],[1367658,180570,47],
[1507519,186971,6],[1650007,189217,161],[1794664,183740,306],[1941085,170314,439],
[2088881,149009,571],[2237674,119893,708],[2387107,83091,862],[2536839,39214,1074],
[2686752,6596,2862],[2836745,4819,10749],[2985838,4778,24416],[3133755,4946,42138],
[3280317,5176,62628],[3425290,5433,85353],[3568425,5707,110065],[3709470,5993,136613],
[3848174,6286,164900],[3984299,6586,194816],[4117608,6892,226276],[4247877,7201,259194],
[4374890,7514,293471],[4498435,7829,329019],[4618314,8145,365739],[4734331,8460,403541],
[4846304,8775,442322],[4954057,9090,481976],[5057420,9401,522411],[5156233,9710,563516],
[5250344,10015,605184],[5339610,10316,647317],[5423895,10611,689802],[5503073,10901,732534],
[5577021,11184,775405],[5645631,11460,818308],[5708800,11730,861132],[5766430,11990,903783],
[5818437,12241,946146],[5864742,12485,988109],[5905276,12718,1029576],[5939975,12940,1070456],
[5968786,13152,1110643],[5991665,13354,1150016],[6008575,13544,1188499],[6019485,13722,1225999],
[6024376,13887,1262426],[6023237,14041,1297674],[6016064,14182,1331659],[6002862,14311,1364305],
[5983643,14425,1395533],[5958429,14526,1425263],[5927252,14614,1453409],[5890149,14689,1479907],
[5847168,14750,1504692],[5798363,14796,1527700],[5743799,14829,1548867],[5683549,14848,1568132],
[5617693,14853,1585451],[5546322,14843,1600777],[5469533,14820,1614058],[5387433,14783,1625261],
[5300137,14731,1634357],[5207770,14666,1641308],[5110464,14587,1646089],[5008359,14493,1648690],
[4901607,14386,1649092],[4790366,14264,1647289],[4674800,14124,1643318],[4555051,13926,1637546],
[4431318,13682,1629864],[4303809,13410,1620123],[4172741,13122,1608232],[4038329,12822,1594180],
[3900801,12516,1577946],[3760394,12210,1559514],[3617354,11910,1538873],[3471936,11623,1516029],
[3324402,11348,1491039],[3175017,11078,1464026],[3024058,10803,1435160],[2871812,10513,1404614],
[2718584,10204,1372502],[2564693,9875,1338918],[2410474,9530,1303943],[2256276,9170,1267659],
[2102462,8796,1230150],[1949412,8411,1191493],[1797551,8013,1151625],[1656215,7333,1053724],
[1518231,6609,946327],[1382069,5892,842155],[1244673,5305,763578],[1100169,5105,750868],
[962101,4811,721180],[830876,4426,674906],[706821,3950,612163],[590140,3396,532053],
[481111,2834,433975],[380959,2386,326941],[291383,2106,225681],[213264,1981,137065],
[146648,1944,59751],[91579,2277,2471],[47804,207193,206],[19016,338655,79],
[7332,391927,1]
]
]]"""

if __name__ == '__main__':
    certificate()
    examples()
    targeted()
