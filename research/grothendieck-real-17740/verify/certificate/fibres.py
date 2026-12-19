"""Integer bounds on the two one-variable functions."""
import zlib
from math import isqrt
from exact import S,num,SIG,exp,gauss
from grid import D,panel,mesh
from rows import ROWS

U = 10**24
L = 4*U
W = 10**6
T = 10**10
R2 = num(2).root()


def unpack(i):
    data = ROWS[i]
    t,h,k = data[0],data[1:12],data[12:23]
    a = iter(data[23:])
    blocks = []
    for _ in range(4 if i<4 else 5):
        m = [[0]*11 for j in range(11)]
        for j in range(11):
            for r in range(j+1):
                m[j][r] = m[r][j] = next(a)
        blocks.append(m)
    assert next(a,None) is None
    return t,h,k,blocks


EDGES = [0,460,540,620,700,760,810,860,900,940,970,990,1000]
LEVELS = [0,273,366,467,573,656,727,798,855,913,956,985]


def check_levels():
    multipliers = [114020,103045,96238,91992,89842,88546,
                   87630,87121,86787,86649,86608]
    assert len(EDGES)==len(LEVELS)+1==len(multipliers)+2
    assert EDGES[0]==LEVELS[0]==0 and EDGES[-1]==1000
    assert EDGES==sorted(set(EDGES)) and all(0<=t<=1000 for t in LEVELS)
    for u,h,a in zip(EDGES[1:],LEVELS[1:],multipliers):
        t = num(a,100000)
        r = (4*t*t-3).root()
        def g(x):
            return SIG*(gauss(x)+(t-x/4)*exp(-x*x/2))
        rhs = 1-t*SIG+g(2*t-r)-g(2*t+r)+t*SIG*h/1000
        assert rhs.h*1000 < u*S


def forms(i):
    t,h,k,blocks = unpack(i)
    if i>=4:
        blocks[2] = [[x+y for x,y in zip(a,b)] for a,b in zip(blocks[2],blocks[4])]
    # First function is -f(-s). Second is g(s). Denominator L.
    def mat(cross):
        def entry(m,n):
            p = m%2
            if n%2 != p:
                return 0
            x = blocks[p][m//2][n//2]
            y = blocks[p+2][m//2][n//2]
            return (x-y)*(2*p-1) if cross else x+y
        return [[entry(m,n) for n in range(22)] for m in range(22)]
    linear = [[0 if j%2==0 else (2*t if j==1 else 0)-4*h[j//2]+sg*4*k[j//2]
               for j in range(22)] for sg in (-1,1)]
    mats = [mat(False),mat(True)]
    if i>=4:
        mats.append([[blocks[4][m//2][n//2] if m%2==n%2==0 else 0
                      for n in range(22)] for m in range(22)])
    return mats,linear


def plans(i):
    with open('w'+str(i)+'.z','rb') as f:
        data = zlib.decompress(f.read())
    for line in data.splitlines():
        if i<4:
            c,p,z,k,*a = map(int,line.split())
            rect = None
        else:
            lo,hi,vl,vh,c,p,d,r,z,k,*a = map(int,line.split())
            assert 0<=lo<hi<=W and -W<=vl<vh<=W
            assert -W<=d<=W and 0<=r<=W and z==0
            rect = (lo,hi,vl,vh,d,r)
        assert k>=2 and z in (0,14)
        n = (2 if i<4 else 1)*(7*(k-1)+1)
        pts,s,t = a[:k],a[k:k+n],a[k+n:]
        assert len(t)==len(s)==n and all(abs(x)==1 for x in s)
        assert 0<=c<=W and 0<p<=4*W
        yield c,p,z,pts,s,t,rect


def makepanels():
    return {ab:panel(*ab) for ab in sorted({pair for i in ROWS
            for _,_,_,pts,_,_,_ in plans(i) for pair in zip(pts,pts[1:])})}


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def error(forms,e):
    mats,ell = forms
    a,b = mats[:2]
    # True moments have magnitude at most one.
    total = sum(v.h*(abs(x)+abs(y)) for v,x,y in zip(e,*ell))
    for j in range(22):
        for k in range(22):
            factor = abs(a[j][k])+abs(b[j][k])
            if len(mats)==3:
                factor += 2*abs(mats[2][j][k])
            total += 2*factor*e[j].h*(2*S+e[k].h)//S+2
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
    return blocks,linear,[x.scaled(1) for x in us],[-v[0]//2 for v in cols]


def bound(tables,idx,c,p,z,sign,prices):
    # h denotes the base-10 charge denominator. K and the objective use D.
    blocks,lin,weights,_ = tables
    n = len(idx)
    u = [weights[j] for j in idx]*2
    v = [p*x for x in u]
    val = -(D*p*c*c//(W**3))
    h,half = T,T//2
    shift = half-z*h
    d = [0]*(2*n)
    charge = 0
    for i in range(2*n):
        side = i//n
        k = idx[i%n]
        sg = sign[i]
        t = prices[i]
        ai = v[i]
        b = (lin[side][k]+(2*c*ai)//(W*W))*sg
        diagonal = blocks[0][k][k]-(ai*u[i]//(D*W))
        val += b+diagonal
        w = b+2*min(diagonal,0)
        di = d[i]
        for side2 in range(side+1):
            row = blocks[side^side2][k]
            first = side2*n
            for j in range(first,min(i,first+n)):
                a = row[idx[j-first]]-((ai*u[j]//W)>>64)
                if sg!=sign[j]:
                    a = -a
                val += 2*a
                # Add the two shares minus the linear budgets 2a.
                if a>0:
                    f = t-prices[j]
                    x = 4*a*(half if f>=half else -half if f<=-half else f)
                    di += x
                    d[j] -= x
                elif a<0:
                    f = shift-t-prices[j] if z else 0
                    paid = 4*a*(h if f>=h else f) if f>0 else 0
                    x = paid-2*a*h
                    di += x
                    d[j] += x
                    charge -= paid
        d[i] = di-w*h
    over = charge+sum(max(0,x) for x in d)
    # One unit per rounding of each base and penalty entry.
    return val+(2*over+h-1)//h+2*(2*n)**2+4*n+1


def mirror(tables,idx,c,p,d,r,sign,prices,level):
    # Both sides have the same prices and signs. Accumulate half the value.
    blocks,lin,weights,plain = tables
    assert lin[0]==lin[1]
    n = len(idx)
    u = [weights[j] for j in idx]
    v = [plain[j] for j in idx]
    val = 0
    residual = [0]*n
    half = T//2
    for i,k in enumerate(idx):
        sg = sign[i]
        t = prices[i]
        ai,bi = p*u[i],r*v[i]
        b = (lin[0][k]+2*(c*ai+d*bi)//(W*W))*sg
        row,col = blocks[0][k],blocks[1][k]
        sub = (ai*u[i]+bi*v[i])//(W*D)
        extra = blocks[2][k]
        sub += (extra[k]*level)//(2000+level)
        diag,cross = row[k]-sub,col[k]-sub
        val += b+diag+cross
        di = residual[i]-(b+2*min(diag,0)+2*min(cross,0))*T
        for j in range(i):
            m = idx[j]
            sub = ((ai*u[j]+bi*v[j])//W)>>64
            if level:
                sub += (extra[m]*level)//(2000+level)
            a,both = row[m]-sub,col[m]-sub
            if sg!=sign[j]:
                a,both = -a,-both
            val += 2*(a+both)
            gain = max(a,0)+max(both,0)
            loss = 2*(gain-a-both)*T
            f = t-prices[j]
            x = 4*gain*(half if f>=half else -half if f<=-half else f)
            di += loss+x
            residual[j] += loss-x
        residual[i] = di
    over = sum(max(0,x) for x in residual)
    constant = -(D*(p*c*c+r*d*d)//(W**3))
    return 2*val+constant+(4*over+T-1)//T+4*(2*n)**2+4*n+1


def rectangles(pieces):
    for x,y in zip(EDGES,EDGES[1:]):
        left,right = x*1000,y*1000
        zones = [(-W,W)] if left<940000 else [(920000,970000),(970000,W)]
        for a,b in zones:
            stop = left
            for lo,hi,vl,vh in pieces:
                if left<=lo<=stop and hi<=right and vl<=a and b<=vh:
                    stop = max(stop,hi)
            assert stop==right


def fibre(i,panels):
    data = list(plans(i))
    forms_i = forms(i)
    grids = [mesh(a[3],panels) for a in data]
    masks = {}
    for j,(g,e) in enumerate(grids):
        for x in g:
            masks[x] = masks.get(x,0) | (1<<j)
    cols = sorted(masks,key=masks.get)
    keys = {x:j for j,x in enumerate(cols)}
    tables = matrices(forms_i,cols,[masks[x] for x in cols])
    curves,pieces = [],[]
    maximum = 0
    for (g,e),(c,p,z,pts,s,t,rect) in zip(grids,data):
        idx = [keys[x] for x in g]
        cost = error(forms_i,e)
        du = e[0].h+(e[2].h+1)//2+2*S*len(idx)//D+2
        assert du < S
        if rect is None:
            raw = bound(tables,idx,c,p,z,s,t)
            top = raw+cost+3*p*du*D//(W*S)+1
            curves.append((c,p,top))
        else:
            lo,hi,vl,vh,d,r = rect
            level = next(h for x,y,h in zip(EDGES,EDGES[1:],LEVELS)
                         if x*1000<=lo<hi<=y*1000)
            raw = mirror(tables,idx,c,p,d,r,s,t,level)
            top = raw+cost+(3*p+5*r)*du*D//(W*S)+1
            debit = p*max(abs(lo-c),abs(hi-c))**2+r*max(abs(vl-d),abs(vh-d))**2
            total = (top*W**3+D*debit)*10**12
            cap = -(-total//(D*W**3))
            maximum = max(maximum,cap)
            pieces.append(rect[:4])
    if i>=4:
        rectangles(pieces)
        return maximum
    def covers(cap):
        stop = 0
        for c,p,v in curves:
            gain = cap*D-v*10**12
            if gain>=0:
                radius = isqrt(gain*W**3//(p*10**12*D))
                if c-radius <= stop:
                    stop = max(stop,c+radius)
        return stop>=W
    l,r = 0,10**13
    assert covers(r)
    while r-l>1:
        mid = (l+r)//2
        if covers(mid):
            r = mid
        else:
            l = mid
    assert covers(r)
    return r
