"""Finite dimension-free checks for the degree 25 game."""
from exact import num,exp,cos,gauss,SIG,PI,S
from fibres import U,unpack,rate

R = 10**14
X = 10**8
pivots = 0


def positive(matrix):
    # Bound the true scaled matrix below, then eliminate on the lower triangle.
    global pivots
    n = len(matrix)
    a = []
    for i,row in enumerate(matrix):
        v = []
        for x in row[:i+1]:
            y = x.l >> 158
            assert x.h <= (y+2)<<158
            v.append(y)
        v[i] -= 2*n
        a.append(v)
    for j in range(n):
        p = a[j][j]
        assert p>0
        pivots += 1
        for i in range(j+1,n):
            v = a[i]
            w = v[j]
            if w:
                for k in range(j+1,i+1):
                    v[k] -= w*a[k][j]//p
            v[i] -= n-j-1


def circle(n,weights):
    best = None
    for mask in range(1<<(n-1)):
        a = [1]+[1-2*((mask>>j)&1) for j in range(n-1)]
        a += [-x for x in a]
        y = sum(v*sum(a[r]*a[r+j] for r in range(n))
                for j,v in enumerate(weights,1))
        if best is None or y>best:
            best = y
    assert best == {7: 4, 9: 9}[n]
    ts = [cos(PI*j/n) for j in range(1,len(weights)+1)]
    return [sum(w*t**m for w,t in zip(weights,ts))*n/best for m in range(1,26,2)]


G7 = circle(7,[1,0,-1])
G9 = circle(9,[2,-1])


def factor(key):
    return num(rate(key),20)


def segment(q,caps,config,goal):
    lo,hi,z,t,l,cut,*rest = config
    weights = rest[:len(caps)]
    v,w,mu,e,c,p = rest[len(caps):]
    assert 0<=lo<hi<=X and 0<=z<t<=2*X and l>0 and min(rest)>=0
    assert cut>=0
    u = num(cut,X)
    tail = 1-SIG*gauss(u)
    price1 = u*u*(1-num(lo,X))+SIG*u*exp(-u*u/2)+(1-u*u)*tail
    price2 = num(X-lo+t,X)
    price = num(min(price1.h,price2.h),S)
    assert price.l>=0
    active = [(i,y,unpack(i)) for i,y in zip(caps,weights) if y]
    den = R*U
    base = num(sum(y*caps[i] for i,y,_ in active),R*10**12)+num(v+w+mu+e,R)
    gamma = [(v*x+w*y)/R for x,y in zip(G7,G9)]
    h = [num(sum(y*data[0][j] for _,y,data in active),den) for j in range(13)]
    mats = [[[num(sum(y*data[1][s][j][k] for _,y,data in active),den)
              for k in range(n)] for j in range(n)] for s,n in enumerate((13,13,14,13))]
    extra = [(num(y,den)/(1+factor(i)*price),data[1][4]) for i,y,data in active]
    means = []
    for side in range(2):
        for r in range(26):
            s = 2*side + 1-r%2
            a = [list(row) for row in mats[s]]
            for j in range(13):
                a[j][j] += num(e,R)
                m = j+r//2
                if m<13:
                    a[j][j] += gamma[m]+(q[m] if side else -q[m])
            if r==0:
                means.append(a)
                continue
            if s==2:
                a[13][13] += mu*G7[r//2]/R
                a[0][0] += num(c,R)
                if r==1:
                    for j in range(14):
                        for k in range(j+1):
                            a[j][k] += sum(y*N[j][k] for y,N in extra)
            if s==1:
                a[0][0] += num(c,3*R)
                if r==2:
                    a[0][0] -= num(p,R)
            if side==0 and r==1:
                a = [row[1:] for row in a[1:]]
            positive(a)
    a,b = means
    assert a[0][0].h < 0
    positive(b)
    length = num(l,X)
    u = exp(-length*length/2)
    y = SIG*gauss(length)
    for endpoint in (lo,hi):
        x = num(endpoint,X)
        m = SIG*x
        slope = SIG*(u-x)/length
        price = c*(y*y+2*y*slope)/R
        credit = p*(SIG*num(z,X))**2/(2*R)
        constant = goal-base-price+credit+a[0][0]*m*m-2*h[0]*m
        mat = [s[1:]+[num(0)] for s in a[1:]]
        lin = [a[j][0]*m-h[j] for j in range(1,13)]
        mat.append(lin+[constant])
        positive(mat)


def verify(caps,goal):
    end = count = z = 0
    with open('cover.txt') as f:
        q = list(map(int,f.readline().split()))
        assert len(q)==13 and q[0]==10**7 and max(map(abs,q))==10**7
        q = [num(x,10**7) for x in q]
        assert f.readline().split()==list(caps)
        for line in f:
            config = list(map(int,line.split()))
            if z==0:
                right = config[1]
            assert config[:3]==[end,right,z]
            segment(q,caps,config,goal)
            z = config[3]
            if z==2*X:
                end,z = right,0
            count += 1
    assert end==X and z==0
    print("Continuum rectangles checked",count)
    print("Positive pivots checked",pivots)
    return q
