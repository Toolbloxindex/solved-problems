"""Finite dimension-free tests for the sign norm of the degree 21 game."""
from exact import num,exp,cos,gauss,SIG,PI,S
from fibres import U,unpack
from rows import ROWS

R = 10**12
X = 10**7


def positive(matrix):
    # Symmetric elimination, stored in the lower triangle.
    a = [list(r) for r in matrix]
    for j in range(len(a)):
        assert a[j][j].l > 0
        for i in range(j+1,len(a)):
            q = a[i][j]/a[j][j]
            for k in range(j+1,i+1):
                a[i][k] -= q*a[k][j]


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
    gamma = [sum(w*t**m for w,t in zip(weights,ts)) for m in range(1,22,2)]
    return num(best,n),gamma


B7,G7 = circle(7,[1,0,-1])
B9,G9 = circle(9,[2,-1])


def segment(q,caps,config,goal):
    lo,hi,l,cut,*rest = config
    weights = rest[:len(ROWS)]
    v,w,e,c = rest[len(ROWS):]
    assert 0<=lo<hi<=X and l>0 and min(rest)>=0
    assert cut>=0
    z = num(cut,X)
    tail = 1-SIG*gauss(z)
    price1 = z*z*(1-num(lo,X))+SIG*z*exp(-z*z/2)+(1-z*z)*tail
    assert price1.l>=0
    active = [(i,y,unpack(i)) for i,y in zip(ROWS,weights) if y]
    den = R*U
    base = num(sum(y*caps[i] for i,y,_ in active),R*R)+(v*B7+w*B9+e)/R
    gamma = [(v*x+w*y)/R for x,y in zip(G7,G9)]
    h = [num(sum(y*data[1][j] for _,y,data in active),den) for j in range(11)]
    h[0] -= num(sum(y*data[0] for _,y,data in active),2*den)
    mats = [[[num(sum(y*data[3][p][j][k] for _,y,data in active),den)
              for k in range(11)] for j in range(11)] for p in range(4)]
    extra = [[num(sum(y*data[3][4][j][k] for i,y,data in active if i>=4),den)
              for k in range(11)] for j in range(11)]
    for m in mats:
        positive(m)
    means = []
    for side in range(2):
        for r in range(22):
            p = 2*side + 1-r%2
            a = [list(row) for row in mats[p]]
            for j in range(11):
                a[j][j] += num(e,R)
                m = j+r//2
                if m<11:
                    a[j][j] += gamma[m]+(q[m] if side else -q[m])
            if r==0:
                means.append(a)
                continue
            if side==1 and r==1:
                for j in range(11):
                    for k in range(j+1):
                        a[j][k] += 2*extra[j][k]/(2+price1)
            if p==1:
                a[0][0] += num(c,3*R)
            if p==2:
                a[0][0] += num(c,R)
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
        constant = goal-base-price+a[0][0]*m*m-2*h[0]*m
        mat = [s[1:]+[num(0)] for s in a[1:]]
        lin = [a[j][0]*m-h[j] for j in range(1,11)]
        mat.append(lin+[constant])
        positive(mat)


def verify(caps,goal):
    end,count = 0,0
    with open('cover.txt') as f:
        q = list(map(int,f.readline().split()))
        assert len(q)==11 and q[0]==R and max(map(abs,q))==R
        q = [num(x,R) for x in q]
        for line in f:
            config = list(map(int,line.split()))
            assert end == config[0]
            segment(q,caps,config,goal)
            end = config[1]
            count += 1
    assert end==X
    assert count==197
    print("Continuum intervals checked",count)
