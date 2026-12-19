"""One-dimensional conditional quadratic bounds."""
import zlib
from functools import lru_cache
from exact import S,num,SIG,exp,gauss
from grid import D,panel,mesh

U = 10**16
L = 4*U
W = 10**6
T = 10**10
R2 = num(2).root()


@lru_cache(None)
def level(lo,h,z):
    assert 0<=h<W and z>=0
    if not h:
        return
    t = num(z,W)
    r = (4*t*t-3).root()
    a,b = 2*t-r,2*t+r
    assert a.l>0
    def g(x):
        return SIG*(gauss(x)+(t-x/4)*exp(-x*x/2))
    gb = g(b) if b.h<=9*S else 1-SIG*exp(num(-32))/8
    if b.h>9*S:
        assert b.l>=8*S
    rhs = 1-t*SIG+g(a)-gb+t*SIG*h/W
    assert rhs.h*W < lo*S


@lru_cache(None)
def data(key):
    with open('f'+key+'.z','rb') as f:
        return zlib.decompress(f.read()).splitlines()


@lru_cache(None)
def unpack(key):
    a=iter(map(int,data(key)[0].split()))
    lin=[next(a) for _ in range(13)]
    blocks=[]
    for n in (13,13,14,13,14):
        m=[[0]*n for _ in range(n)]
        for j in range(n):
            for r in range(j+1):
                m[j][r]=m[r][j]=next(a)
        blocks.append(m)
    assert next(a,None) is None
    return lin,blocks


def forms(key):
    lin,(H,A,B,K,N)=unpack(key)
    def mat(cross):
        def entry(m,n):
            p=m%2
            if n%2!=p:
                return 0
            x=(A if p else H)[m//2][n//2]
            y=(K if p else B)[m//2][n//2]
            return (x-y)*(2*p-1) if cross else x+y
        return [[entry(m,n) for n in range(26)] for m in range(26)]
    base=[-4*(lin[m//2] if m%2 else B[-1][m//2]) for m in range(26)]
    extra=[0 if m%2 else -4*N[-1][m//2] for m in range(26)]
    add=[[N[m//2][n//2] if m%2==n%2==0 else 0
          for n in range(26)] for m in range(26)]
    return [mat(False),mat(True),add],[base,extra],(4*B[-1][-1],4*N[-1][-1])


def plans(key):
    stop=0
    for line in data(key)[1:]:
        lo,hi,c,p,h,z,m,*a=map(int,line.split())
        assert stop==lo<hi<=W and 0<=c<=W and 0<p<=4*W
        stop=hi
        level(lo,h,z)
        k=abs(m)
        assert k>=2
        n=7*(k-1)+1
        pts=a[:k]
        s,t=(a[k:k+n],a[k+n:]) if m>0 else (None,a[k:])
        assert len(t)==n and (s is None or all(abs(x)==1 for x in s))
        yield pts,lo,hi,c,p,h,s,t
    assert stop==W


def makepanels(keys):
    return {ab:panel(*ab) for ab in sorted({pair for key in keys
            for pts,*_ in plans(key) for pair in zip(pts,pts[1:])})}


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def error(forms,e):
    mats,ell,_=forms
    a,b,extra=mats
    total=2*sum(v.h*(abs(x)+abs(y)) for v,x,y in zip(e,*ell))
    for j in range(26):
        for k in range(26):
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
    # u is the mean of k weighted by (3+s^2)/4.
    us = [(-4*v[0]-R2*v[2])/8 for v in cols]
    return blocks,linear,[x.scaled(1) for x in us],forms[2]


def mirror(tables,idx,c,p,level,sgns,prices):
    # The two diagonal blocks match. Both halves have the same prices.
    blocks,(lin,extra),weights,(const,plus)=tables
    n=len(idx)
    u=[weights[j] for j in idx]
    den=20*W+level
    val=0
    residual=[0]*n
    half=T//2
    for i,k in enumerate(idx):
        sg=sgns[i]
        t=prices[i]
        ai=p*u[i]
        b=(lin[k]+extra[k]*(20*W)//den+2*c*ai//(W*W))*sg
        row,col,more=blocks[0][k],blocks[1][k],blocks[2][k]
        inc=more[k]*(20*W)//den-(ai*u[i])//(W*D)
        diag,cross=row[k]+inc,col[k]+inc
        val+=b+diag+cross
        di=residual[i]-(b+2*min(diag,0)+2*min(cross,0))*T
        for j in range(i):
            m=idx[j]
            inc=more[m]*(20*W)//den-((ai*u[j]//W)>>64)
            a,both=row[m]+inc,col[m]+inc
            if sg!=sgns[j]:
                a,both=-a,-both
            val+=2*(a+both)
            gain=max(a,0)+max(both,0)
            loss=2*(gain-a-both)*T
            f=t-prices[j]
            x=4*gain*(half if f>=half else -half if f<=-half else f)
            di+=loss+x
            residual[j]+=loss-x
        residual[i]=di
    over=sum(max(0,x) for x in residual)
    constant=D*(const*den+plus*(20*W))//(L*den)-D*p*c*c//(W**3)
    return 2*val+constant+(4*over+T-1)//T


def slopes(tables,idx,c,p,level,prices):
    blocks,(lin,extra),weights,(const,plus)=tables
    den=20*W+level
    u=[weights[j] for j in idx]
    val=0
    d=[0]*len(idx)
    for i,k in enumerate(idx):
        ai=p*u[i]
        t=prices[i]
        b=lin[k]+extra[k]*(20*W)//den+2*c*ai//(W*W)
        di=d[i]+T*b
        row,col,more=blocks[0][k],blocks[1][k],blocks[2][k]
        for j in range(i+1):
            m=idx[j]
            inc=more[m]*(20*W)//den-((ai*u[j]//W)>>64)
            a,both=row[m]+inc,col[m]+inc
            pos=max(a,0)+max(both,0)
            neg=pos-a-both
            if i==j:
                val+=pos+neg
                di-=2*neg*min(T,max(-T,2*t))
            else:
                val+=2*(pos+neg)
                x=2*pos*min(T,max(-T,t-prices[j]))
                y=2*neg*min(T,max(-T,t+prices[j]))
                di-=x+y
                d[j]+=x-y
        d[i]=di
    constant=D*(const*den+plus*(20*W))//(L*den)-D*p*c*c//(W**3)
    return 2*val+constant+(2*sum(map(abs,d))+T-1)//T


def rate(key):
    return {"p":120, "v":60, "w":60, "z":70, "x":70, "h":45}.get(key[0],33)


def fibre(key,panels):
    data=list(plans(key))
    f=forms(key)
    grids=[mesh(a[0],panels) for a in data]
    masks={}
    for j,(g,e) in enumerate(grids):
        for x in g:
            masks[x]=masks.get(x,0) | (1<<j)
    cols=sorted(masks,key=masks.get)
    keys={x:j for j,x in enumerate(cols)}
    tables=matrices(f,cols,[masks[x] for x in cols])
    maximum=0
    for (g,e),(_,lo,hi,c,p,h,s,t) in zip(grids,data):
        idx=[keys[x] for x in g]
        cost=error(f,e)
        h*=rate(key)
        n=2*len(idx)
        du=e[0].h+(e[2].h+1)//2+n*(S//D)+2
        assert du<S
        if s is None:
            raw=slopes(tables,idx,c,p,h,t)
        else:
            raw=mirror(tables,idx,c,p,h,s,t)
        top=raw+4*n*n+4*n+2+cost+3*p*du*D//(W*S)+1
        debit=p*max(abs(lo-c),abs(hi-c))**2
        total=(top*W**3+D*debit)*10**12
        maximum=max(maximum,-(-total//(D*W**3)))
    return maximum
