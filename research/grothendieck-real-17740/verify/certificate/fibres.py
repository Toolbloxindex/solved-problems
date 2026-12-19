"""One dimensional certificates with a piecewise affine disagreement weight."""
import zlib
import multiprocessing
from functools import lru_cache
from exact import S,num,SIG,exp,gauss
from grid import D,panel,mesh

U = 10**14
L = 4*49*U
W = 10**8
T = 10**9


@lru_cache(None)
def data(key):
    with open('f'+key+'.z','rb') as f:
        return zlib.decompress(f.read()).splitlines()


@lru_cache(None)
def unpack(key):
    a=iter(map(int,data(key)[0].split()))
    rot,alpha,M,lam,A,cub=[next(a) for _ in range(6)]
    assert rot in (0,1) and min(alpha,M,lam,A,cub)>=0
    assert (not rot or not (alpha or cub))
    assert 92*M*lam+2*lam*W<W**2 and M<=W
    n=14+rot
    lin=[next(a) for _ in range(n)]
    blocks=[]
    for d in (14,n,n,14,n):
        m=[[0]*d for _ in range(d)]
        for j in range(d):
            for r in range(j+1):
                m[j][r]=m[r][j]=next(a)
        blocks.append(m)
    assert next(a,None) is None
    return lin,blocks,(rot,alpha,M,lam,A,cub)


def forms(key,left):
    lin,(H,A,B,K,N),(rot,alpha,_,_,_,cub)=unpack(key)
    # Maps from the mean of the two moment lists, in units of 1/7.
    chain=[]
    for j in range(28):
        t=[(j%2,j//2,7 if j%2 else -7)]
        if j==0 and left:
            t.extend([(1,14,20),(0,14,-20)])
        chain.append(t)
    h=int(left)
    k=rot-h
    def entry(j,r):
        return sum(a*b*(A if p else B)[u][v]
                   for p,u,a in chain[j] for q,v,b in chain[r] if p==q)
    def line(j):
        return 28*sum(a*((h*A[-1][u]-lin[u]) if p else k*B[-1][u])
                      for p,u,a in chain[j])
    r=[[entry(j,i)+(49*cub if j==i==0 else 0) for i in range(28)] for j in range(28)]
    def other(i,j):
        if i%2!=j%2:
            return 0
        return 49*(K if i%2 else H)[i//2][j//2]
    base=[[[r[j][i]+s*other(i,j) for i in range(28)] for j in range(28)] for s in (1,-1)]
    add=[[49*N[i//2][j//2] if i%2==j%2==0 else 0 for i in range(28)] for j in range(28)]
    const=196*(k*B[-1][-1]+h*(A[-1][-1]-2*lin[-1]))
    return base+[add],[[line(j) for j in range(28)],[0]*28],(const,0)


@lru_cache(None)
def tangent(t):
    x=num(t,W)
    return 1-exp(-x*x/2)-x*gauss(x),x/SIG


def plans(key):
    rot,alpha,*_=unpack(key)[2]
    lines=iter(data(key)[1:])
    for lo,hi in ([(0,35*W//100),(35*W//100,W)] if rot else [(0,W)]):
        prev=None
        rows=[]
        while True:
            u,d,t,p,b,k,*a=map(int,next(lines).split())
            assert 0<=d<=W and 0<=t<=9*W and 0<=p<=20*W and k>=2
            pts=a[:k]
            z=a[k:]
            assert len(z)==7*(k-1)+1
            if prev is None:
                assert u==lo
            else:
                x,y=prev
                assert x<u<=hi
                if alpha:
                    c,s=tangent(t)
                    for q,r in ((x,y),(u,d)):
                        assert (y==0 and d==0) or (c+s*num(q,W)).l*W>=r*S,(key,q,r,t)
            prev=u,d
            rows.append((pts,u,d,p,b,z))
            if u==hi:
                break
        yield bool(rot and lo==0),rows
    assert next(lines,None) is None


def makepanels(keys):
    args=sorted({pair for key in keys
            for _,rows in plans(key) for pts,*_ in rows for pair in zip(pts,pts[1:])})
    with multiprocessing.get_context("fork").Pool(9) as pool:
        return dict(zip(args,pool.starmap(panel,args,chunksize=32)))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def error(forms,e):
    mats,ell,_=forms
    a,b,extra=mats
    total=2*sum(v.h*(abs(x)+abs(y)) for v,x,y in zip(e,*ell))
    for j in range(28):
        for k in range(28):
            factor=abs(a[j][k])+abs(b[j][k])+2*abs(extra[j][k])
            total+=2*factor*e[j].h*(2*S+e[k].h)//S+2
    return (total*D)//(L*S)+1


def matrices(forms,cols,active):
    # Base 2^256 packing. The offset is added once per output slot.
    n = len(cols)
    offset = 1 << 250
    assert max(abs(x) for m in forms[0] for row in m for x in row) < 1<<90
    assert max(abs(x) for col in cols for x in col) < 1<<66
    # Sorted by window membership. Pack only pairs which occur together.
    blocks = [[[None]*n for _ in cols] for _ in forms[0]]
    start = 0
    while start < n:
        end = start+1
        while end < n and active[end] == active[start]:
            end += 1
        ids = [r for r in range(end) if active[r]&active[start]]
        count = len(ids)
        bias = int.from_bytes(offset.to_bytes(32,'little')*count,'little')
        vectors = []
        for row in zip(*(cols[r] for r in ids)):
            pos = int.from_bytes(b''.join(max(x,0).to_bytes(32,'little') for x in row),'little')
            neg = int.from_bytes(b''.join(max(-x,0).to_bytes(32,'little') for x in row),'little')
            vectors.append(pos-neg)
        for k in range(start,end):
            for m,block in zip(forms[0],blocks):
                out = bias+sum(dot(r,cols[k])*vec for r,vec in zip(m,vectors))
                buf = out.to_bytes(32*count,'little')
                for ix,j in enumerate(ids):
                    if j>k:
                        break
                    lo = 32*ix
                    a = int.from_bytes(buf[lo:lo+32],'little')-offset
                    block[k][j] = block[j][k] = a//(D*L)
        start = end
    linear = [[dot(b,v)//L for v in cols] for b in forms[1]]
    return blocks,linear[0],[-v[0]//2 for v in cols],forms[2][0]


def slopes(tables,idx,c,p,rate,tilt,prices):
    blocks,lin,weights,const=tables
    den=W+rate
    u=[weights[j] for j in idx]
    val=0
    d=[0]*len(idx)
    for i,k in enumerate(idx):
        ai=p*u[i]
        t=prices[i]
        b=lin[k]+(2*c*ai+tilt*W*u[i])//(W*W)
        di=d[i]+T*b
        row,col,more=blocks[0][k],blocks[1][k],blocks[2][k]
        for j in range(i+1):
            m=idx[j]
            inc=more[m]*W//den-((ai*u[j]//W)>>64)
            a,both=row[m]+inc,col[m]+inc
            pos=(a if a>0 else 0)+(both if both>0 else 0)
            neg=pos-a-both
            if i==j:
                val+=pos+neg
                di-=2*neg*min(T,max(-T,2*t))
            else:
                val+=2*(pos+neg)
                v=t-prices[j]
                w=t+prices[j]
                x=2*pos*(T if v>T else -T if v< -T else v)
                y=2*neg*(T if w>T else -T if w< -T else w)
                di-=x+y
                d[j]+=x-y
        d[i]=di
    constant=D*const//L-D*(p*c*c+tilt*c*W)//(W**3)
    return 2*val+constant+(2*sum(map(abs,d))+T-1)//T


@lru_cache(None)
def bonus(u,M,lam,A):
    # Upper bound on the two branches of the cubic projection cost.
    x,m,r,a=(num(v,W) for v in (u,M,lam,A))
    h=1-92*m*r
    assert h.l>2*r.h and h.l>(r*(1+m)).h
    lo,hi=0,S
    for _ in range(60):
        k=(lo+hi)//2
        t=num(k,S)
        g=h*(x-t)+2*r*t**3/3
        if g.l>=0:
            lo=k
        elif g.h<=0:
            hi=k
        else:
            break
    t=num(lo,S)
    # Concave tangent at t, valid also if the derivative interval contains zero.
    g=2*h*(x-t)+4*r*t**3/3
    inside=r*t**4/3-h*(x-t)**2+num(max(g.h*(hi-lo),-g.l*lo,0),S*S)
    z=(h*x-r/3)/(h-r*(1+m))
    t=num(max(S,z.l),S)
    outside=r*(t*(t-num(2,3))+m*(t*t-1))-h*(x-t)**2
    g=2*((h*x-r/3)-(h-r*(1+m))*t)
    outside+=num(max(0,g.h)*max(0,z.h-t.l),S*S)
    return num(max(inside.h,outside.h),S)+r*a*a


def part(f,panels,rows,params):
    _,alpha,M,lam,A,cub=params
    grids=[mesh(row[0],panels) for row in rows]
    masks={}
    for j,(g,e) in enumerate(grids):
        for x in g:
            masks[x]=masks.get(x,0) | (1<<j)
    cols=sorted(masks,key=masks.get)
    keys={x:j for j,x in enumerate(cols)}
    tables=matrices(f,cols,[masks[x] for x in cols])
    for (g,e),(_,u,d,p,b,t) in zip(grids,rows):
        idx=[keys[x] for x in g]
        cost=error(f,e)
        n=2*len(idx)
        du=e[0].h+n*(S//D)
        assert du<S
        raw=slopes(tables,idx,u,p,alpha*d,b,t)
        top=raw+4*n*n+4*n+2+cost+(5*p+abs(b))*du*D//(W*S)+1
        value=num(top,D)
        if cub:
            value+=num(cub,U)*bonus(u,M,lam,A)
        yield u,p,b,value.h


def fibre(key,panels):
    maximum=0
    for left,rows in plans(key):
        f=forms(key,left)
        out=[]
        for i in range(0,len(rows),18):
            out.extend(part(f,panels,rows[i:i+18],unpack(key)[2]))
        for (u,p,b,x),(v,q,c,y) in zip(out,out[1:]):
            inc=max(0,(max(p,q)*(v-u)+(c-b)*W)*(v-u))
            z=num(inc,W**3).h
            top=max(x,y)
            if z>abs(y-x):
                top=x+((y-x+z)**2+4*z-1)//(4*z)
            maximum=max(maximum,-(-top*10**12//S))
    return maximum
