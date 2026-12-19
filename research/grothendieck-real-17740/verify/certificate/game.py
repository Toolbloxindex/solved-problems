"""Finite dimension-free checks for the degree 27 game."""
from exact import num,exp,cos,gauss,SIG,PI,S
from fibres import U,unpack,W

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
    return [sum(w*t**m for w,t in zip(weights,ts))*n/best for m in range(1,28,2)]


G7 = circle(7,[1,0,-1])
G9 = circle(9,[2,-1])


GH = [(5*cos(PI/7)**j-cos(3*PI/7)**j)/4 for j in range(0,28,2)]


def segment(q,caps,config,goal):
    lo,hi,z,t,l,cut,target,*rest = config
    weights = rest[:len(caps)]
    v,w,mu,e,c,p = rest[len(caps):]
    assert 0<=lo<hi<=X and 0<=z<t<=2*X and l>0 and min(rest)>=0
    assert cut>=0 and target>=0
    u = num(cut,X)
    tail = 1-SIG*gauss(u)
    price1 = u*u*(1-num(lo,X))+SIG*u*exp(-u*u/2)+(1-u*u)*tail
    price2 = num(X-lo+t,X)
    price = num(min(price1.h,price2.h),S)
    assert price.l>=0
    length = num(l,X)
    u = exp(-length*length/2)
    y = SIG*gauss(length)
    cap = y*y+2*y*SIG*(u-num(lo,X))/length
    assert cap.l>0
    ca = num(target,X)
    active = [(i,y,unpack(i)) for i,y in zip(caps,weights) if y]
    den = R*U
    base = num(sum(y*caps[i] for i,y,_ in active),R*10**12)+num(v+w+mu+e,R)
    gamma = [(v*x+w*y)/R for x,y in zip(G7,G9)]
    h = [num(sum(y*data[0][j] if j<len(data[0]) else 0 for _,y,data in active),den) for j in range(15)]
    mats = [[[num(sum(y*data[1][s][j][k] if max(j,k)<len(data[1][s]) else 0 for _,y,data in active),den)
              for k in range(n)] for j in range(n)] for s,n in enumerate((14,15,15,14))]
    extra = []
    cubic = num(0)
    for i,mult,form in active:
        rot,alpha,M,lam,A,cub = form[2]
        if alpha:
            extra.append((num(mult,den)/(1+alpha*price),form[1][4]))
        if cub:
            m,r,a = num(M,W),num(lam,W),num(A,W)
            weight = num(mult*cub,den)
            bound = num(max(cap.h,m.h),S)
            beta = m/bound
            cubic += weight*(1+beta*r*(2*ca-(bound-m)))
            base += weight*r*(beta*ca*ca-a*a)
    means = []
    for side in range(2):
        for r in range(28):
            s = 2*side + 1-r%2
            a = [list(row) for row in mats[s]]
            for j in range(14):
                a[j][j] += num(e,R)
                m = j+r//2
                if m<14:
                    a[j][j] += gamma[m]+(q[m] if side else -q[m])
            if s==1:
                a[14][14] += mu*GH[r//2]/R
            if r==0:
                means.append(a)
                continue
            if s==2:
                a[14][14] += mu*G7[r//2]/R
                a[0][0] += num(c,R)
                if r==3:
                    a[0][0] += cubic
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
    for endpoint in (lo,hi):
        x = num(endpoint,X)
        m = SIG*x
        slope = SIG*(u-x)/length
        price = c*(y*y+2*y*slope)/R
        credit = p*(SIG*num(z,X))**2/(2*R)
        constant = goal-base-price+credit+a[0][0]*m*m-2*h[0]*m
        mat = [s[1:]+[num(0)] for s in a[1:]]
        lin = [a[j][0]*m-h[j] for j in range(1,15)]
        mat.append(lin+[constant])
        positive(mat)


def verify(caps,goal):
    boxes = []
    with open('cover.txt') as f:
        q = list(map(int,f.readline().split()))
        assert len(q)==14 and q[0]==10**7 and max(map(abs,q))==10**7
        q = [num(x,10**7) for x in q]
        assert f.readline().split()==list(caps)
        for line in f:
            config = list(map(int,line.split()))
            segment(q,caps,config,goal)
            boxes.append(config[:4])
    edges = sorted({x for a,b,_,_ in boxes for x in (a,b)})
    assert edges[0]==0 and edges[-1]==X
    for a,b in zip(edges,edges[1:]):
        z = 0
        for c,d in sorted((c,d) for l,r,c,d in boxes if l<=a and b<=r):
            assert c==z
            z = d
        assert z==2*X
    print("Continuum rectangles checked",len(boxes))
    print("Positive pivots checked",pivots)
    return q
