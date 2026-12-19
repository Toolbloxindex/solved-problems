"""Odd harmonics in coordinates on the three-sphere."""
from math import isqrt, comb
from operator import mul
from sphere import PI, T, B, S, trig

N = 381
HEIGHT = 64
WIDTH = 64
SIZE = 12
P = 2*N+120
U = 1 << P
Q = 90
V = 1 << Q
F = 10**13


def read_angles():
    with open('hopf.txt', encoding='ascii') as f:
        angles = [int(a) for line in f for a in line.split()]
    assert len(angles) == HEIGHT*WIDTH*SIZE and max(map(abs, angles))*2 <= 3*F
    return angles


def phase(a):
    x,y = V,0
    v = V
    for j in range(1,38):
        v = (v*a)//(F*j)
        if j%2:
            y += v if j%4 == 1 else -v
        else:
            x += v if j%4 == 0 else -v
    return x,y


def times(x,y):
    a,b = x
    c,d = y
    return (a*c-b*d)>>Q,(a*d+b*c)>>Q


def angular():
    co = trig()
    out = []
    for j in range(N//2+1):
        sinc = V if not j else (co[512-4*j]*256*V)//(PI*j)
        vals = [co[((512 if j%2 else 0)-4*j*(2*r+1))%2048] for r in range(WIDTH)]
        out.append([sinc*t >> (T+Q-B) for t in vals])
    return out


def advance(m,l,wt,it):
    for i in range(1,HEIGHT+1):
        wt[i] = wt[i]*(HEIGHT-i)//HEIGHT
        it[i] = ((l+2)*it[i]*HEIGHT+2*i*wt[i])//((l+4+m)*HEIGHT)


def radial(m,l,wt,it):
    h = m+l
    H = HEIGHT
    fac = [isqrt(((n+1)*comb(k+h,l) << (2*Q))//comb(k+l,l))
           for k,n in enumerate(range(h,N+1,2))]
    rows = [[] for _ in fac]
    rec = []
    ep,ei = 2**24,2**24
    for k,g in enumerate(range(h,N,2)):
        den = g*(k+1)*(k+h+1)
        slope = (g+2)*(g+1)*g
        offset = (g+1)*(g*(g+2)+m*m-l*l)//2
        old = (k+l)*(k+m)*(g+2)
        a = (l-m)*h*(g+1)
        b = old*(g-2)
        c = 2*g*(g+1)*(g+2)
        oldp,oldi = ep,ei
        ep,ei = (ep*(max(offset,slope-offset)+old)//den+2,
                 (ei*(abs(a)+abs(b))+c*ep)//(den*(g+4))+2)
        ep,ei = max(ep,oldp),max(ei,oldi)
        rec.append((slope,offset*H,old*H,den*H,a*H*H,b*H*H,c,den*(g+4)*H*H,fac[k+1],rows[k+1]))
    assert max(ep,ei)*max(fac) < (U << (Q-B-4))
    shift = P+Q-B
    for i in range(1,H+1):
        p0,p1 = 0,wt[i]
        i0,i1 = 0,it[i]
        w = i*(H-i)
        rows[0].append(i1*fac[0] >> shift)
        for t,d,r,f,a,b,c,g,norm,row in rec:
            i0,i1 = i1,(a*i1+b*i0-c*w*p1)//g
            p0,p1 = p1,((i*t-d)*p1-r*p0)//f
            row.append(i1*norm >> shift)
    return rows


def part(index, workers, angles):
    assert workers == 4 and N == 381 and HEIGHT == WIDTH == 64
    steps = [phase(a) for a in angles]
    current = steps
    for j in range(3):
        if index & (1<<j):
            current = list(map(times,current, list(map(times,steps,steps))))
        steps = list(map(times,steps,steps))
    weights = angular()
    out = [[0]*(2*SIZE) for _ in range((N+1)//2)]
    H = HEIGHT
    for m in range(1+2*index,N+1,2*workers):
        anglesets = [[[pair[b] >> (Q-B) for pair in current[i:i+WIDTH]]
                       for i in range(0,len(current),WIDTH)] for b in (0,1)]
        current = list(map(times,current,steps))
        wt = [isqrt((i**m << (2*P))//H**m) for i in range(H+1)]
        it = [2*i*v//((m+2)*H) for i,v in enumerate(wt)]
        for j in range((N-m)//2+1):
            vec = [sum(map(mul,x,weights[j])) for x in anglesets[j%2]]
            vecs = [vec[i:i+H] for i in range(0,len(vec),H)]
            m2 = (8 if j == 0 else 16)
            for k,row in enumerate(radial(m,2*j,wt,it)):
                scores = out[m//2+j+k]
                diff = [row[0]]+[x-y for x,y in zip(row[1:],row)]
                for r,v in enumerate(vecs):
                    raw = sum(map(mul,v,diff))
                    z = ((m2*raw*raw) << (2*Q))//((m*(PI >> (T-Q))*WIDTH*S*S)**2)
                    scores[2*r] += -z if j%2 else z
                    scores[2*r+1] += z
            advance(m,2*j,wt,it)
    return out
