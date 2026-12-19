"""Spherical projections of pairs of sector signs, in scaled integers."""
from math import isqrt, factorial
from functools import lru_cache
from operator import mul
from fractions import Fraction

N = 851
H = 320
W = 512
B = 52
S = 1 << B
T = 2*N + 110
U = 1 << T
Z = 130
FINE = 1 << 26
PACK = 2*B + 42
MASK = (1 << PACK) - 1
HALF = 1 << (PACK-1)


def arctan(q):
    return sum(Fraction((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(480))


def constants():
    pi = 16*arctan(5) - 4*arctan(239)
    margin = Fraction(1, U)
    assert Fraction(314159, 100000)+margin < pi < Fraction(314160, 100000)-margin
    return int(pi*U)


PI = constants()


def trig():
    # The angle step is pi/1024. Halve the argument from pi.
    c = [U, -U]
    for _ in range(10):
        old = c
        c = [isqrt(((U+v)*U)//2) for v in old]
        c.extend(-isqrt(((U+v)*U)//2) for v in old[-2::-1])
    c = c[:-1] + [-v for v in c[:-1]]
    assert len(c) == 2048
    return c


def start_table():
    out = []
    for z in range(Z+1):
        a = H*H-z*z
        h = isqrt(a*U*U//(H*H))
        # asin(z/H) by integrating the binomial series
        term = z*U//H
        angle = 0
        for j in range(950):
            angle += term//(2*j+1)
            term = term*(2*j+1)*z*z//((2*j+2)*H*H)
        integ = [PI//2-angle, U-z*U//H]
        powers = [U, h]
        for j in range(2, N+3):
            powers.append(powers[-2]*a//(H*H))
            integ.append(((j-1)*H*integ[-2]-z*powers[j-1])//(j*H))
        out.append((z,a,powers,integ))
    return out


cached_factorial = lru_cache(None)(factorial)


def radial(m, starts):
    # Return the column for each odd n, indexed by nonnegative height.
    fac = cached_factorial
    d = fac(2*m)//(fac(m) << m)
    norms = [isqrt(((2*n+1)*fac(n-m)*d*d << (2*(N+100)))//fac(n+m))
             for n in range(m | 1, N+1, 2)]
    shift = T+N+100-B
    rows = [[] for _ in norms]
    coeff = [(2*n-1, n+m-1, (n-m)*H, (n+1)*(n-m)*H*H,
              (n-2)*(n+m-1)*H*H, rows[(n-m)//2] if n%2 else None,
              norms[(n-m)//2] if n%2 else 0)
             for n in range(m+2, N+1)]
    for z,a,powers,integ in starts:
        p0 = powers[m]
        p1 = p0*((2*m+1)*z)//H
        i0 = integ[m+1]
        i1 = powers[m+2]*(2*m+1)//(m+2)
        rows[0].append(((i0 if m%2 else i1)*norms[0]) >> shift)
        for t,b,c,den,e,row,norm in coeff:
            i0,i1 = i1, (i0*e+p1*(a*t))//den
            p0,p1 = p1, (p1*(z*t)-p0*(b*H))//c
            if row is not None:
                row.append((i1*norm) >> shift)
    if m%2:
        for row in rows:
            v = row[0]
            row[:] = [x-v for x in row]
    return rows


def fourier(m, profiles, cosines):
    # Pack the two real dot products in separate bit ranges.
    weights = [(cosines[2*m*j%2048] >> (T-B)) +
               ((cosines[(512-2*m*j)%2048] >> (T-B)) << PACK) for j in range(W)]
    data = []
    for profile in profiles:
        a = [0]*(Z+1)
        for z,w in zip(profile, weights):
            if z < 0 and m%2:
                w = -w
            h,r = divmod(abs(z), FINE)
            a[h] += w*(FINE-r)
            if r:
                a[h+1] += w*r
        while a and a[-1] == 0:
            a.pop()
        data.append(a)
    return data


def part(index, workers, profiles):
    starts = start_table()
    cosines = trig()
    totals = [[0]*len(profiles) for _ in range((N+1)//2)]
    for m in range(index, N+1, workers):
        vecs = fourier(m, profiles, cosines)
        sinc = S if m == 0 else (cosines[512-m]*1024*S)//(m*PI)
        factor = sinc*sinc*(2 if m else 1)
        for n,row in zip(range(m | 1,N+1,2), radial(m, starts)):
            scores = totals[n//2]
            prev = 0
            for j,vec in enumerate(vecs):
                v = sum(map(mul, row, vec))
                x = ((v+HALF) & MASK)-HALF
                y = (v+HALF) >> PACK
                if j%2:
                    scores[j-1] += factor*(px*x+py*y)
                    scores[j] += factor*(prev+x*x+y*y)
                else:
                    px,py,prev = x,y,x*x+y*y
    return totals


def read_profiles():
    with open('profiles.txt', encoding='ascii') as source:
        profiles = [list(map(int, row.split())) for row in source]
    assert len(profiles) == 30 and all(len(row) == W and max(map(abs,row)) <= Z*FINE for row in profiles)
    return profiles
