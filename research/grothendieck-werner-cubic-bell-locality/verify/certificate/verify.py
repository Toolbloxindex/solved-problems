"""Directed integer and rational comparisons."""
import multiprocessing
from fractions import Fraction as F
import hopf
import sphere

D = 10**40
UNIT = 10**15
LIMIT = 14501
TINY = F(1,10**24)
EPS = F(1,10**11)
PROJ = F(69197438,10**8)
FOUR = F(65837189,10**8)


def ring(d,x):
    assert -UNIT <= x <= UNIT
    p,q = D,D*x//UNIT
    for n in range(1,LIMIT+1):
        if n%2:
            yield q
        p,q = q,((2*n+d-2)*x*q-n*UNIT*p)//((n+d-2)*UNIT)


def law(d,n):
    with open('law%d.txt'%d,encoding='ascii') as f:
        M,N = map(int,next(f).split())
        weights = list(map(int,next(f).split()))
        rings = [tuple(map(int,row.split())) for row in f]
    assert N == n and M > LIMIT and all(w > 0 for w in weights)
    mass = sum(w for x,w in rings)
    assert mass > 0
    values = [0]*((LIMIT+1)//2)
    for x,w in rings:
        assert w > 0
        for i,z in enumerate(ring(d,x)):
            values[i] += w*z
    k = D
    multipliers = []
    for j in range(1,LIMIT+1):
        k = k*(M+1-j)//(M+d-2+j)
        if j%2:
            multipliers.append(F(values[j//2]*k,D*D*mass))
    tail = max([F(k,D)]+list(map(abs,multipliers[(n+1)//2:])))+TINY
    return weights,multipliers,tail


def combine(d,table):
    n = sphere.N if d==3 else hopf.N
    weights,mult,tail = law(d,n)
    size = len(weights)
    assert len(table)==(n+1)//2 and all(len(row)==2*size for row in table)
    scale = (sphere.W*sphere.FINE*sphere.S**3)**2 if d==3 else sphere.S**2
    den = scale*sum(weights)
    energy,high = F(0),F(0)
    for j,row in enumerate(table):
        cross = F(sum(row[2*i]*w for i,w in enumerate(weights)),den)
        e = F(sum(row[2*i+1]*w for i,w in enumerate(weights)),(2 if d==3 else 1)*den)
        a = mult[j]*cross
        energy += e-EPS
        if j==0:
            main = a-EPS
        else:
            high += abs(a)+EPS
    assert 0 < energy <= 1
    norm = F(1)
    if d==3:
        profiles = sphere.read_profiles()
        g = sphere.FINE
        loss = sum(weights[i//2]*(abs(z)%g)*(g-abs(z)%g)
                   for i,row in enumerate(profiles) for z in row)
        norm -= F(loss,g*g*sphere.H*sphere.W*sum(weights))
    assert energy <= norm
    rem = (norm-energy)*tail
    bound = main-high-rem
    print('Order',d,'in trillionths. Lower first, upper cost, upper tail, lower result')
    print(main*10**12//1,-((-high)*10**12//1),-((-rem)*10**12//1),bound*10**12//1,flush=True)
    if d==3:
        assert bound > PROJ and 1/PROJ < F(144514021,10**8)
    else:
        assert bound > FOUR and 1/FOUR < F(15188984,10**7)


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    assert sphere.N==851 and sphere.H==320 and sphere.Z==130
    assert 5**961 > 32*sphere.U and 2*sphere.U < 5**950
    assert 10**8*LIMIT*100 < D*TINY
    import povm
    assert PROJ>povm.cubic.R
    povm.verify()
    workers = 4
    for d,func,inputs in ((3,sphere,sphere.read_profiles()),(4,hopf,hopf.read_angles())):
        print('Checking order',d,'through degree',func.N,flush=True)
        with multiprocessing.get_context('fork').Pool(workers) as pool:
            parts = pool.starmap(func.part,[(i,workers,inputs) for i in range(workers)])
        combine(d,[[sum(z) for z in zip(*rows)] for rows in zip(*parts)])
    print('PASS')


if __name__=='__main__':
    main()
