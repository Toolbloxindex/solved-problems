"""Small exact checks for local shores, split demands and packing."""
from itertools import combinations



def member(U,v):
    return U>>v&1


def boundaries(n,E):
    adj = [[0]*n for _ in range(n)]
    div = [0]*n
    for a,b in E:
        adj[a][b] += 1
        adj[b][a] += 1
        div[a] += 1
        div[b] -= 1
    deg = [sum(z) for z in adj]
    links = [[(1<<j,d+d) for j,d in enumerate(z) if d and j>i] for i,z in enumerate(adj)]
    size = [0]*(1<<n)
    net = [0]*(1<<n)
    for U in range(1,(1<<n)-1):
        bit = U&-U
        v = bit.bit_length()-1
        W = U^bit
        net[U] = net[W]+div[v]
        size[U] = size[W]+deg[v]-sum(d for b,d in links[v] if b&W)
        yield U,size[U],net[U]


def inspect(G,t):
    n,E,h,x,y = G
    if n<2 or any(a==b for a,b in E):
        return None
    tags = set()
    ideals = []
    terms = [h,x,y]
    for U,d,net in boundaries(n,E):
        H,X,Y = [member(U,v) for v in terms]
        if d<2 or d+H+X+Y<3+int(U.bit_count()>1):
            return None
        if d==net:
            if not H and d<t-int(X or Y):
                return None
            if H and X and Y and d<t:
                return None
            C = tuple(i for i,(a,b) in enumerate(E) if member(U,a)!=member(U,b))
            assert len(C)==d
            ideals.append((U,C))
            if H and not X*Y and d==3:
                tags.add("low3")
            if not H and X!=Y and d==t-1:
                tags.add("tight_exit")
        if d==3 and U.bit_count()>1 and not H:
            tags.add("boundary_xy" if X and Y else "boundary_one")
        if U.bit_count()==1 and d==2:
            tags.add("mixed" if not net else ("source" if net>0 else "sink"))
    deg = [sum(a==v or b==v for a,b in E) for v in range(n)]
    if sum(deg[u]==3 for u in set(range(n)).difference(terms))>=3:
        tags.add("cubic")
    tags.add("degree2_%d"%deg.count(2))
    if x==y:
        tags.add("equal_exits")
    if h in (x,y):
        tags.add("head_exit")
    return ideals,tags


def demands(pattern,k):
    H,X,Y = pattern
    if H and not X*Y:
        return 1-X,1
    if H:
        return 0,k
    return k-X-Y,X+Y


def sat_split(G,ideals,k,new):
    from pysat.solvers import Cadical195
    from pysat.formula import IDPool
    from pysat.card import CardEnc
    n,E,h,x,y = G
    checks = []
    with Cadical195() as solver:
        pool = IDPool(start_from=len(E)+1)
        for U,c in ideals:
            H,X,Y = [member(U,v) for v in [h,x,y]]
            r,b = demands((H,X,Y),k) if new else ((0, k if X*Y else 2) if H else (k,0))
            if r+b>len(c):
                return None
            for sign,j in [(1,r),(-1,b)]:
                if j:
                    checks.append((sign,c,j))
                    solver.append_formula(CardEnc.atleast([sign*(i+1) for i in c],j,vpool=pool).clauses)
        if not solver.solve():
            return None
        positive = {u-1 for u in (solver.get_model() or []) if 1<=u<=len(E)}
    assert all(sum((e in positive)==(sign==1) for e in c)>=j for sign,c,j in checks)
    return positive


def sat_full(G,ideals,k):
    from pysat.solvers import Cadical195
    n,E,h,x,y = G
    def var(i,j):
        return i*k+1+j
    with Cadical195() as solver:
        for i in range(len(E)):
            solver.add_clause([var(i,j) for j in range(k)])
            for j,l in combinations(range(k),2):
                solver.add_clause([-var(i,j),-var(i,l)])
        for U,c in ideals:
            count = 2 if member(U,h) and not member(U,x)*member(U,y) else k
            for j in range(count):
                solver.add_clause([var(i,j) for i in c])
        if not solver.solve():
            return None
        vals = set(solver.get_model())
        colors = [next(j for j in range(k) if var(i,j) in vals) for i in range(len(E))]
    for j in range(k):
        assert len(reach(n,E,colors,j,[h],False))==n
        end = [h] if j<2 else [h,x,y]
        assert len(reach(n,E,colors,j,end,True))==n
    return colors


def reach(n,E,colors,j,start,inward):
    U = set(start)
    for _ in range(n):
        for i,(a,b) in enumerate(E):
            if inward:
                a,b = b,a
            if a in U:
                U.add(b)
            if b in U and colors[i]==j:
                U.add(a)
    return U


def auxiliary(G,k,red,inward):
    # For exact construction, use the same forward bundles for all k.
    # An artificial arc is usable only by its designated tree.
    n,E,h,x,y = G
    roots = [x,h,y]+[h]*(k-3)
    arcs = []
    def add(a,b,resource=None,who=None):
        if a!=b:
            arcs.append((b if inward else a,a if inward else b,resource,who))
    for i,(a,b) in enumerate(E):
        for _ in range(k):
            add(a,b)
        if (i in red)!=inward:
            add(b,a,i)
    for j in range(k):
        if j>=2 or (j==0 and inward):
            for v in set([x,y]):
                add(v,h,None,j)
    return roots,arcs


def construct_sat(G,ideals,k,red):
    from pysat.solvers import Cadical195
    # Check the conclusion directly by selecting the allowed reverse
    # copies per tree. A path closure check is independent of SAT.
    n,E,h,x,y = G
    assign = [-1]*len(E)
    for inward in [False,True]:
        roots,A = auxiliary(G,k,red,inward)
        def var(i,j):
            return i*k+1+j
        with Cadical195() as s:
            for i in range(len(E)):
                for j,l in combinations(range(k),2):
                    s.add_clause([-var(i,j),-var(i,l)])
            for I,C in ideals:
                for j,o in enumerate(roots):
                    if bool(member(I,o))!=inward:
                        continue
                    if member(I,h) and not member(I,x)*member(I,y) and (j>=2 or (j==0 and inward)):
                        continue
                    s.add_clause([var(i,j) for i in C if (i in red)!=inward])
            if not s.solve():
                return None
            model = set(s.get_model() or [])
        for j,o in enumerate(roots):
            U = {o}
            for _ in range(n):
                for a,b,i,who in A:
                    if a in U and who in [None,j] and (i is None or var(i,j) in model):
                        U.add(b)
                        if i is not None:
                            assert assign[i] in [-1,j]
                            assign[i] = j
            assert len(U)==n
    for I,C in ideals:
        H,X,Y = (member(I,v) for v in [h,x,y])
        wanted = set(range(k)) if not H or X*Y else ({1} if X else {0,1})
        assert wanted<={assign[i] for i in C}
    return assign
