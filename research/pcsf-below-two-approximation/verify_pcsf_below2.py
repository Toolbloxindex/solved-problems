#!/usr/bin/env python3
"""Exact finite checks and executable PCSF algorithm. No input files."""
import ast
import hashlib
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

checks, events = Counter(), Counter()
case = "constants"
zero, one = F(0), F(1)
p, beta, h, a, b = F(24,1000), F(4,5), F(116,1000), F(1095,10000), F(117,1000)
w = {2:F(21,1000), 3:F(11,1000)}
rho = sum(w.values())
K = (1 << 232)+1
r, A, R = F(85,43), F(199989,100000), F(19999,10000)
q0, T, half, eps = 1-F(1,A), F(497,500), F(1,2), F(1,10**6)
kap = F(1,2*q0)
mass = F(9,5)
d0 = 2-p
coeff = (d0+F(7,2)*p, 7*rho, 2*rho, 2*rho)


def check(test, name, *data):
    checks[name] += 1
    if not test:
        raise RuntimeError((case, name, data))


def constants():
    with open(__file__, encoding="utf-8") as file:
        source = file.read()
    tree = ast.parse(source)
    for node in ast.walk(tree):
        bad = isinstance(node, (ast.Assert,ast.Div))
        bad |= isinstance(node, ast.Constant) and type(node.value).__name__ in ("float","complex")
        bad |= isinstance(node, ast.Name) and node.id == "float"
        check(not bad, "AST")
    check(chr(8212) not in source and "-"*3 not in source, "punctuation")
    check(0 < h < 1 and h-F(h*h,2)+F(h**3,6)-F(h**4,24) >= a > 0, "Taylor")
    check(K == 2**232+1 and h*(1+F(2,232)) == b, "pieces")
    check(rho == F(32,1000) and all(t > 0 for t in w.values()), "packing weights")
    for q in range(2,10):
        bonus = 2*q*sum(w[j] for j in w if q <= j)
        margin = 2*a*(q-1)-(b+p)*q+bonus-sum(w[j]*min(q,j*(j-1)) for j in w)
        check(bonus <= F(128,1000) and margin >= 0, "row profile", q)
        if q <= 4:
            check(margin*1000 == (1,6,7)[q-2], "exact margins")
    check(2*a-b-w[3]-p > 0 and 2*a <= F(256,1000) <= 2*(b+rho)
          and b+rho == F(149,1000), "tail and mixed")
    mult = F(2+beta,beta)
    D,Z,J0 = mult*2*(b+rho)+2*rho, mult*(b+rho)+F(2+beta,2), mult*(b+rho)
    check(mult == F(7,2) and (1000*D,10000*Z,10000*J0) == (1107,19215,5215)
          and max(D,Z,J0) <= d0, "closed growth")
    check(d0+2*rho == (1+rho)*r and r < 2 and F(2*p,beta) == F(6,100), "mixture")
    check(sum(x*y for x,y in zip(coeff,(1,5,3,2*(1+F(p,beta))))) <= mass*(1+rho)*r,
          "miss coefficients")
    check(0 < q0 == F(99989,199989) < half < T < 1 and A*(1-q0) == 1
          and 2*q0*kap == 1, "thresholds")
    check(2-mass >= 2*mass*(1-T), "upper interval product")
    J = T-half+kap*(half-q0)
    check(kap*(half-q0) < half and r*T*T > 2*J, "positive density")
    check(1-2*J-r*(1-T)*(2-T) == F(2873383,214976350000) > 0, "total density")
    check(A*(2+4*kap+2*mass*(1+2*(1-T))) < 100 and A+2*eps <= R < 2, "update")
    check(4000*F(1,beta)*p % 1 == 0
          and 4000*F(rho,beta) % 1 == 0 and 4000*F(1,beta) % 1 == 0, "grid and denominators")
    for N in (2,3,7,10000,10001,10**12):
        l,g = 2-F(2,N),2-F(1,N)
        check(l+g+F(1,N) == 2*g and 2-g == F(1,N) and 2-l == F(2,N), "IPCSF average")


def bits(x):
    while x:
        k = x & -x
        yield k.bit_length()-1
        x -= k


def first(x):
    return (x & -x).bit_length()-1


def union(xs):
    z = 0
    for x in xs:
        z |= x
    return z


def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y-1) & x


def pair(i,j):
    return (1 << i) | (1 << j)


def cross(W, e):
    return bool(W & e and e & ~W)


class Parts:
    def __init__(self,n,links=()):
        self.at = [1 << i for i in range(n)]
        for x in links:
            self.join(x)

    def join(self,x):
        if not x:
            return False
        W = union(self.at[i] for i in bits(x))
        if self.at[first(x)] == W:
            return False
        for i in bits(W):
            self.at[i] = W
        return True

    def parts(self):
        return sorted(set(self.at))

    def spans(self,x):
        return not (x & ~self.at[first(x)])


class Graph:
    def __init__(self,n,edges,demands):
        self.n = n
        self.e = [pair(u,v) for u,v,c in edges if u != v]
        self.c = [F(c) for u,v,c in edges if u != v]
        self.d = [pair(u,v) for u,v,pv in demands if u != v and pv]
        self.pi = [F(pv) for u,v,pv in demands if u != v and pv]
        self.all = (1 << len(self.d))-1
        self.full = (1 << len(self.e))-1
        self.order = sorted(range(len(self.e)),key=lambda i:(self.c[i],i))
        self.cuts, self.seps, self.trees = {}, {}, {}
        self.small = len(self.e) <= 14 and len(self.d) <= 12 and n <= 10
        self.oracles = {}

    def cut(self,W):
        if W not in self.cuts:
            self.cuts[W] = sum(1 << i for i,x in enumerate(self.e) if cross(W,x))
        return self.cuts[W]

    def sep(self,W):
        if W not in self.seps:
            self.seps[W] = sum(1 << i for i,x in enumerate(self.d) if cross(W,x))
        return self.seps[W]

    def parts(self,E,links=()):
        P = Parts(self.n,links)
        for i in bits(E):
            P.join(self.e[i])
        return P

    def served(self,E,links=()):
        P = self.parts(E,links)
        return sum(1 << i for i,d in enumerate(self.d) if P.spans(d))

    def cost(self,E):
        return sum((self.c[i] for i in bits(E)),zero)

    def pen(self,D):
        return sum((self.pi[i] for i in bits(D)),zero)

    def val(self,E,D=None):
        return self.cost(E)+self.pen((self.all if D is None else D) & ~self.served(E))

    def prune(self,E):
        P,B = Parts(self.n),0
        for i in self.order:
            if E >> i & 1 and P.join(self.e[i]):
                B |= 1 << i
        check(self.served(E) == self.served(B) and self.cost(B) <= self.cost(E), "cycle deletion")
        return B

    def trim(self,E,I):
        return sum(1 << i for i in bits(E) if I & ~self.served(E ^ (1 << i)))

    def brute(self,D):
        if D not in self.oracles:
            best = (self.pen(D),0,0)
            for E in subsets(self.full):
                c = self.cost(E)
                if c <= best[0]:
                    best = min(best,(c+self.pen(D & ~self.served(E)),E.bit_count(),E))
            self.oracles[D] = (best[0],best[2])
        return self.oracles[D]

    def tree(self,S):
        if S in self.trees:
            return self.trees[S]
        # Metric oracle by enumerating the possible branch vertices.
        n = self.n
        if not hasattr(self,"dist"):
            M = [[None]*n for _ in range(n)]
            for i in range(n):
                M[i][i] = (zero,0)
            for i in self.order:
                u,v = bits(self.e[i])
                if M[u][v] is None:
                    M[u][v] = M[v][u] = (self.c[i],1 << i)
            for k in range(n):
                for i in range(n):
                    for j in range(n):
                        if M[i][k] and M[k][j]:
                            L = M[i][k][0]+M[k][j][0]
                            if not M[i][j] or L < M[i][j][0]:
                                M[i][j] = L,M[i][k][1] | M[k][j][1]
            self.dist = M
        other = self.parts(self.full).at[first(S)] & ~S
        best = (sum(self.c)+1,0)
        for k in range(min(other.bit_count(),max(0,S.bit_count()-2))+1):
            for extra in combinations(bits(other),k):
                V = list(bits(S))+list(extra)
                P,B = Parts(n),0
                for (_,path),i,j in sorted((self.dist[i][j],i,j) for i,j in combinations(V,2)):
                    if P.join(pair(i,j)):
                        B |= path
                B = self.prune(B)
                best = min(best,(self.cost(B),B))
        check(self.parts(best[1]).spans(S), "Steiner oracle spans")
        if self.full <= 255:
            check(best[0] == min(self.cost(B) for B in subsets(self.full) if self.parts(B).spans(S)),
                  "Steiner exhaustive price")
        self.trees[S] = best
        return best


class Growth:
    def __init__(self,g,links=()):
        self.g,self.links = g,links
        self.P,self.load = Parts(g.n,links),[zero]*len(g.e)
        self.hist,self.seq = [],[]
        self.merge()

    def merge(self):
        for i,e in enumerate(self.g.e):
            if self.load[i] == self.g.c[i] and self.P.join(e):
                self.seq.append(i)

    def step(self,active,limit=None):
        g = self.g
        rates = Counter(i for U in active for i in bits(g.cut(U)))
        dt = min([F(g.c[i]-self.load[i],v) for i,v in rates.items()]
                 + ([] if limit is None else [limit]))
        check(dt > 0 and all(v in (1,2) for v in rates.values()), "positive event")
        if limit == dt and any(self.load[i]+dt*v == g.c[i] for i,v in rates.items()):
            events["ties"] += 1
        self.hist.append((dt,self.P.parts(),tuple(active),len(self.seq)))
        for i,v in rates.items():
            self.load[i] += dt*v
        check(all(x <= y for x,y in zip(self.load,g.c)), "loads")
        self.merge()
        check(len(self.hist) <= 2*g.n, "phase count")
        return dt

    def replay(self,D,extra=()):
        g = self.g
        links = list(self.links)+list(extra)
        P,E = Parts(g.n,links),0
        for i in self.seq:
            if P.join(g.e[i]):
                E |= 1 << i
        # On a forest, reverse deletion keeps exactly the union of required paths.
        pathmask = 0
        Q0 = Parts(g.n,links)
        adj = {W:[] for W in Q0.parts()}
        for i in bits(E):
            u,v = (Q0.at[u] for u in bits(g.e[i]))
            adj[u].append((v,1 << i))
            adj[v].append((u,1 << i))
        paths = {}
        for root in adj:
            if root in paths:
                continue
            paths[root] = 0
            stack = [root]
            while stack:
                u = stack.pop()
                for v,edge in adj[u]:
                    if v not in paths:
                        paths[v] = paths[u] | edge
                        stack.append(v)
        for j in bits(D):
            u,v = (Q0.at[u] for u in bits(g.d[j]))
            pathmask |= paths[u] ^ paths[v]
        for i in reversed(self.seq):
            if not E >> i & 1:
                continue
            if g.n <= 20:
                check(bool(pathmask >> i & 1) == bool(D & ~g.served(E ^ (1 << i),links)),
                      "reverse deletion path")
            if not pathmask >> i & 1:
                E ^= 1 << i
        check(not (D & ~g.served(E,links)), "replay feasible")
        paid = zero
        for dt,parts,active,prefix in self.hist:
            Q = Parts(g.n,links+parts)
            counted = {Q.at[first(U)] for U in active}
            check(all(not (D & g.sep(U)) for U in parts if U not in active), "inactive closed")
            deg = Counter()
            H = Parts(g.n,links+parts)
            for i in self.seq[prefix:]:
                if E >> i & 1:
                    check(H.join(g.e[i]), "suffix forest")
                    for u in bits(g.e[i]):
                        deg[Q.at[u]] += 1
            check(all(x in counted or deg[x] >= 2 for x in deg), "no inactive leaf")
            total = sum((g.cut(U) & E).bit_count() for U in active)
            check(total <= sum(deg[x] for x in counted) <= max(0,2*len(counted)-2),
                  "replay degree")
            paid += total*dt
        check(paid == g.cost(E), "tight replay")
        return E


def basic(g,D,z=None,links=()):
    run = Growth(g,links)
    y = [zero]*len(g.d)
    while True:
        active = [U for U in run.P.parts() if g.sep(U) & D]
        if not active:
            break
        dt = run.step(active)
        for U in active:
            opts = g.sep(U) & D
            i = first(opts) if z is None else max(bits(opts),key=lambda j:z[j])
            y[i] += dt
    E = run.replay(D)
    check(g.cost(E) <= (2-F(2,g.n))*sum(y), "basic dual")
    return E,y,run


def flow(g,D,y):
    # Source, sink, row nodes, then one node per demand identity.
    U = list(y)
    off = 2+len(U)
    G = [{} for _ in range(off+len(g.d))]
    inf = sum(y.values())+g.pen(D)+1

    def arc(u,v,c):
        G[u][v] = c
        G[v][u] = zero

    for j,W in enumerate(U,2):
        arc(0,j,y[W])
        for i in bits(D & g.sep(W)):
            arc(j,off+i,inf)
    for i in bits(D):
        arc(off+i,1,g.pi[i])
    value = zero
    while True:
        prev = {0:0}
        queue = deque([0])
        while queue and 1 not in prev:
            u = queue.popleft()
            for v,c in G[u].items():
                if c and v not in prev:
                    prev[v] = u
                    queue.append(v)
        if 1 not in prev:
            break
        v,delta = 1,inf
        while v:
            u = prev[v]
            delta = min(delta,G[u][v])
            v = u
        value += delta
        v = 1
        while v:
            u = prev[v]
            G[u][v] -= delta
            G[v][u] += delta
            v = u
    # Complement of nodes reaching the sink is the largest minimum source side.
    seen,queue = {1},deque([1])
    while queue:
        v = queue.popleft()
        for u in G[v]:
            if G[u][v] and u not in seen:
                seen.add(u)
                queue.append(u)
    I = {W for j,W in enumerate(U,2) if j not in seen}
    x = {(W,i):G[off+i][j] for j,W in enumerate(U,2) for i in bits(D & g.sep(W))}
    check(value == sum(y[W] for W in U if W not in I)+g.pen(D & union(g.sep(W) for W in I))
          == sum(x.values()), "max flow min cut")
    return value == sum(y.values()), I, x


def find_delta_p(g,D,y,J):
    def ratio(I):
        return F(g.pen(D & union(g.sep(W) for W in I))-sum(y[W] for W in I),len(I & J))
    dt = ratio(set(y))
    last = len(J)+1
    while True:
        ok,I,_ = flow(g,D,{W:v+(dt if W in J else 0) for W,v in y.items()})
        if ok:
            break
        check(0 < len(I & J) < last and 0 < ratio(I) < dt, "FindDeltaP descent")
        events["cut revisions"] += 1
        last,dt = len(I & J),ratio(I)
    if len(y) <= 7:
        rows = list(y)
        check(dt == min(ratio(S) for S in ({rows[i] for i in bits(B)}
                                           for B in subsets((1 << len(y))-1)) if S & J),
              "Hall exhaustive increment")
    return dt


def pcsf3(g,D):
    y,tight,run = {},set(),Growth(g)
    while True:
        for W in run.P.parts():
            y.setdefault(W,zero)
        ok,I,x = flow(g,D,y)
        check(ok and tight <= I, "tight family permanence")
        tight = I
        J = set(run.P.parts())-I
        if not J:
            break
        dt = run.step(sorted(J),find_delta_p(g,D,y,J))
        for W in J:
            y[W] += dt
    totals = [sum((v for (W,i),v in x.items() if i == j),zero) for j in range(len(g.d))]
    while True:
        Q = sum(1 << i for i in bits(D) if totals[i] == g.pi[i])
        move = next(((W,i,first(g.sep(W) & D & ~Q)) for (W,i),v in x.items()
                     if v and Q >> i & 1 and g.sep(W) & D & ~Q),None)
        if move is None:
            break
        W,i,j = move
        dt = F(min(x[W,i],g.pi[j]-totals[j]),2)
        x[W,i] -= dt
        x[W,j] += dt
        totals[i] -= dt
        totals[j] += dt
        events["color transfers"] += 1
        check(totals[i] < g.pi[i] and totals[j] < g.pi[j], "transfer")
    check(all(sum(x[W,i] for i in bits(g.sep(W) & D)) == v for W,v in y.items())
          and all(sum(v for (W,j),v in x.items() if j == i) == totals[i] <= g.pi[i]
                  for i in bits(D)), "dynamic coloring")
    check(all(not (g.sep(W) & D & ~Q) for (W,i),v in x.items() if v and Q >> i & 1),
          "tight ownership")
    E = run.replay(D & ~Q)
    check(g.cost(E)+g.pen(Q) <= 3*sum(y.values()), "PCSF3 bound")
    return E,Q,x


def ipc(g,D,depth=0):
    events["initializer levels"] += 1
    events["maximum initializer depth"] = max(depth,events["maximum initializer depth"])
    if not D:
        return 0
    E,Q,x = pcsf3(g,D)
    B = ipc(g,D & ~Q,depth+1) if Q else E
    out = min((E,B),key=lambda S:g.val(S,D))
    if g.small:
        opt,O = g.brute(D)
        good = g.served(O)
        cc = pc = cp1 = cp2 = pp = zero
        removed = 0
        for (W,i),v in x.items():
            if not v:
                continue
            if good >> i & 1:
                cut = g.cut(W) & O
                check(cut, "served cut")
                if not Q >> i & 1:
                    cc += v
                elif cut.bit_count() == 1:
                    cp1 += v
                    removed |= cut
                else:
                    cp2 += v
            elif Q >> i & 1:
                pp += v
            else:
                pc += v
        if cp1 == cp2 and cp1:
            events["balanced cp"] += 1
        check(g.cost(O) >= cc+cp1+2*cp2 and g.pen(D & ~good) >= pc+pp
              and g.pen(Q) == cp1+cp2+pp, "ownership lower bounds")
        check(g.cost(removed) >= cp1 and not (D & good & ~Q & ~g.served(O & ~removed)),
              "single edge deletion")
        l,al = 2-F(2,g.n),2-F(1,g.n)
        check(g.val(E,D) <= l*opt+cp1-(l-1)*cp2+pp, "initializer first")
        if Q:
            check(g.brute(D & ~Q)[0] <= opt-cp1-pp and
                  g.val(B,D) <= al*opt-(al-1)*(cp1+pp)+cp2, "initializer recursion")
        check(g.val(out,D) <= al*opt, "initializer guarantee")
    return out


def dot(y,D):
    return sum((y[i] for i in bits(D)),zero)


def greedy(g,L,rows):
    opts = []
    for k in range(2,min(K,L.bit_count())+1):
        for marks in combinations(bits(L),k):
            S = sum(1 << i for i in marks)
            cost,E = g.tree(S)
            opts.append((S,cost,E))
    parts = [(dt,Parts(g.n,M)) for dt,M,N in rows]
    profit,choices = zero,[]
    prev = {}
    while True:
        top,price,best = zero,one,None
        for S,c,E in opts:
            diff = sum((2*dt*(len({P.at[i] for i in bits(S)})-1) for dt,P in parts),zero)
            check(0 <= diff <= prev.get(S,diff), "diminishing returns")
            prev[S] = diff
            if diff and (best is None or diff*price > top*c):
                top,price,best = diff,c,(S,c,E)
        if best is None or top <= price:
            break
        profit += top-price
        choices.append(best)
        for dt,P in parts:
            P.join(best[0])
    return profit,choices


def blocks(g,D,rows):
    # Each row gets witnesses, plus records (size, scope, representatives, moats).
    prev,info,cert = [],[],[]
    for dt,M,N in rows:
        at = Parts(g.n,M)
        P = Parts(g.n,M)
        for i in bits(union(g.sep(U) & D for U in N)):
            P.join(g.d[i])
        row,Wit = [],{}
        for V in P.parts():
            moats = [U for U in N if U & V]
            if not moats:
                continue
            H = union(g.sep(U) & D for U in moats)
            size = len(moats)
            check(size >= 2 and not (g.sep(V) & D), "demand block")
            reps = 0
            if size <= 3:
                for U,W in combinations(moats,2):
                    group = g.sep(U) & g.sep(W) & H
                    if group:
                        reps |= 1 << first(group)
                extra = 0
                for earlier in reversed(prev):
                    pieces = [B & H for B in earlier if B & H]
                    check(union(pieces) == H, "block history")
                    if len(pieces) >= 2:
                        extra = pair(first(pieces[0]),first(pieces[1]))
                        events["historical witnesses"] += 1
                        break
                for U in moats:
                    wit = reps | extra
                    Wit[U] = (first(reps & g.sep(U)),wit)
                    check(all(wit & ~B or not H & ~B for earlier in prev for B in earlier),
                          "witness implication")
            else:
                for U in moats:
                    reached,wit = U,0
                    for k in range(3):
                        i = first(H & g.sep(reached))
                        wit |= 1 << i
                        reached |= union(at.at[v] for v in bits(g.d[i]))
                    Wit[U] = (first(wit & g.sep(U)),wit)
            row.append((size,H,reps,moats))
        check(set(Wit) == set(N) and all(0 <= i and wit.bit_count() <= 5 and wit >> i & 1
                                         for i,wit in Wit.values()), "witness counts")
        prev.append([H for size,H,reps,moats in row])
        info.append(row)
        cert.append(Wit)
    return info,cert


def pack(g,D,rows,info,j):
    opts = []
    for t,blockrow in enumerate(info):
        for size,H,reps,moats in blockrow:
            if size > j:
                continue
            S = union(g.d[i] for i in bits(reps))
            c,E = g.tree(S)
            cover = [(l,U) for l in range(t,len(rows)) for U in rows[l][2]
                     if not (g.sep(U) & D & ~H)]
            v = sum(rows[l][0] for l,U in cover)
            opts.append((2*v-c,H,reps,S,E,cover,v,t))
    residual = [o[0] for o in opts]
    stack = []
    for i,op in enumerate(opts):
        val = residual[i]
        if val > 0:
            stack.append(i)
            for k in range(i,len(opts)):
                if opts[k][1] & op[1]:
                    residual[k] -= val
    taken,used = [],0
    for i in reversed(stack):
        if not opts[i][1] & used:
            used |= opts[i][1]
            taken.append(opts[i])
    profit = sum((o[0] for o in taken),zero)
    if len(opts) <= 16:
        values = {0:zero}
        for val,H,*rest in opts:
            for U,c in list(values.items()):
                if not H & U:
                    values[U | H] = max(values.get(U | H,zero),c+val)
        check(profit == max(values.values()), "exact packing by enumeration")
    check(profit >= 0 and all(v <= 0 for v in residual), "packing residuals")
    return profit,taken


def test_history(g,D,run,L):
    rows = []
    for dt,parts,active,prefix in run.hist:
        M = [U for U in parts if U & L]
        N = [U for U in M if g.sep(U) & D]
        check(all(U in active for U in M) and
              all(not (g.d[i] & ~L) for U in N for i in bits(g.sep(U) & D)), "history live")
        rows.append((dt,M,N))
    Y = sum((dt*len(N) for dt,M,N in rows),zero)
    B = sum((dt*(len(M)-len(N)) for dt,M,N in rows),zero)
    G,buy = greedy(g,L,rows)
    info,cert = blocks(g,D,rows)
    packs = {j:pack(g,D,rows,info,j) for j in w}
    ap,taken = max(packs.values(),key=lambda x:x[0])
    P = G+rho*ap
    return dict(L=L,rows=rows,Y=Y,B=B,G=G,buy=buy,info=info,cert=cert,packs=packs,
                ap=ap,taken=taken,P=P)


def partial_checks(g,D,run,tests,selected,links,charges,Y,B,CG,CA,C,e):
    if not g.small:
        return
    full = g.prune(g.full)
    compare = {(D,g.trim(full,D)),(0,0)}
    opt = g.brute(g.all)[1]
    compare.add((D & g.served(opt),g.trim(opt,D & g.served(opt))))
    if D.bit_count() <= 5:
        for I in subsets(D):
            compare.add((I,g.trim(full,I)))
    if g.n <= 4 and len(g.e) <= 6:
        for E in subsets(g.full):
            if E.bit_count() != g.n-len(g.parts(E).parts()):
                continue
            for I in subsets(g.served(E) & D):
                compare.add((I,g.trim(E,I)))
    for E in (g.full & 85,g.full & 170,g.full & 119,g.full & 238):
        O = g.prune(E)
        I = D & g.served(O)
        compare.add((I,g.trim(O,I)))
    for I,O in sorted(compare):
        events["partial comparisons"] += 1
        check(not (I & ~g.served(O)) and O == g.trim(O,I), "comparison union")
        missing = D & ~I
        W1,W5,Ws,Wq = [dot(v,missing) for v in charges]
        X = g.cost(O)
        sep,closed = [],[]
        for dt,parts,active,prefix in run.hist:
            for U in active:
                (sep if g.sep(U) & D else closed).append((dt,U))
        M = sum((dt for dt,U in sep if not g.sep(U) & I),zero)
        excess = sum((dt*((g.cut(U) & O).bit_count()-bool(g.sep(U) & I)) for dt,U in sep),zero)
        Z = sum((dt*(g.cut(U) & O).bit_count() for dt,U in closed),zero)
        B0 = sum((dt for dt,U in closed if not g.cut(U) & O),zero)
        slack = sum((g.c[i]-run.load[i] for i in bits(O)),zero)
        check(M <= W1 and X == Y-M+excess+Z+slack and min(excess,Z,slack) >= 0,
              "partial identity")
        check(2*(B-B0) <= Z and beta*B0 <= p*M+2*rho*W5+2*(b+rho)*excess+(b+rho)*(Z+slack),
              "disjoint closed charging")
        if B0:
            events["uncrossed extensions"] += 1
        if B > B0:
            events["crossed extensions"] += 1
        J,v = 0,zero
        for test,op in selected:
            val,H,reps,S,E,cover,weight,t = op
            v += weight
            if reps & missing:
                events["missing representative"] += 1
                continue
            for l,U in cover:
                cut = g.cut(U) & O
                check(cut and g.sep(U) & reps, "surviving representative")
                if cut.bit_count() == 1:
                    J |= cut
        check(g.cost(J) >= v-Ws-excess and not (I & ~g.served(O & ~J,links)), "deletion lift")
        ap = sum(op[0] for test,op in selected)
        check(CA <= 2*(X+excess+Ws+Wq)-ap, "quotient comparison")
        check(C-dot(e,missing) <= r*X, "affine certificate")
        check(CG+rho*CA <= (d0+2*rho)*X+sum(x*y for x,y in zip(coeff,(W1,W5,Ws,Wq))),
              "raw comparison")
        trees = {V:sum(1 << i for i in bits(O) if g.e[i] & V)
                 for V in g.parts(O).parts() if V.bit_count() >= 2}
        data = {}
        for V,E in trees.items():
            ds = sum((dt*max(0,(g.cut(U) & E).bit_count()-1) for dt,U in sep),zero)
            zs = sum((dt*(g.cut(U) & E).bit_count() for dt,U in closed),zero)
            us = sum((g.c[i]-run.load[i] for i in bits(E)),zero)
            own = sum(1 << i for i in bits(I) if g.d[i] & V)
            data[V] = (ds,zs+us,own)
        for test in tests:
            L = test["L"]
            rows,cert = test["rows"],test["cert"]
            fam = [V for V in trees if V & L]
            err = sum(2*data[V][0]+data[V][1] for V in fam)
            DL = sum((data[V][0] for V in fam),zero)
            JL = sum((data[V][1] for V in fam),zero)
            base = bad = gm = zero
            pm = {j:zero for j in w}
            profile = {V:[] for V in fam}
            scopes = {j:{} for j in w}
            for l,(dt,parts,N) in enumerate(rows):
                qsets = {V:{U for U in N if data[V][2] & g.sep(U)} for V in fam}
                Np = set().union(*qsets.values())
                base += dt*len(Np)
                bad += dt*sum(bool(mask & missing) for i,mask in cert[l].values())
                mult = sum(len(S) for S in qsets.values())
                DL += dt*(mult-len(Np))
                P = Parts(g.n,parts)
                for V,S in qsets.items():
                    P.join(union(S))
                rank = len(Np)-len({P.at[first(U)] for U in Np})
                gm += dt*(2*a*rank-b*mult)
                for V,S in qsets.items():
                    q = len(S)
                    check(q != 1, "two sides in history")
                    profile[V].append((dt,q))
                    good = q and all(not S & S2 for V2,S2 in qsets.items() if V != V2)
                    for j in w:
                        pm[j] -= dt*min(q,j*(j-1))
                        if good and q <= j:
                            pm[j] += 2*dt*q
                            if any(not (cert[l][U][1] & missing) for U in S):
                                W = next(iter(S))
                                size,H,reps,moats = next(x for x in test["info"][l] if W in x[3])
                                check(S == set(moats) and not (reps & ~data[V][2]), "certified exact block")
                                old = scopes[j].setdefault(V,H)
                                check(not H & ~old and all(not (old & other) for V2,other
                                                          in scopes[j].items() if V2 != V),
                                      "coverage and disjointness")
            for V in fam:
                marks = V & L
                bound = 2*data[V][0]+data[V][1]
                for S in subsets(marks):
                    if S.bit_count() < 2:
                        continue
                    length = sum((g.c[i] for i in bits(trees[V])
                                  if not g.parts(trees[V] ^ (1 << i)).spans(S)),zero)
                    check(length <= bound+sum(dt*min(q,S.bit_count()) for dt,q in profile[V]),
                          "subtree bound")
            check(test["G"] >= gm-b*err, "greedy witness")
            for j in w:
                check(test["packs"][j][0] >= pm[j]-err-2*bad, "packing witness")
            check(test["P"] >= p*base-2*rho*bad-2*(b+rho)*DL-(b+rho)*JL, "local certificate")


def adaptive(g,D):
    events["adaptive calls"] += 1
    run = Growth(g)
    live = union(g.d[i] for i in bits(D))
    tests,final = [],[]
    while live:
        active,limit = [],None
        for U in run.P.parts():
            L = live & U
            if g.sep(U) & D:
                check(L, "live separating")
                active.append(U)
            elif L:
                test = test_history(g,D,run,L)
                check(all(not (L & t["L"]) or not t["L"] & ~L for t in tests), "nested tests")
                tests.append(test)
                rem = p*test["Y"]-beta*test["B"]
                check(rem >= 0, "test budget")
                if test["P"] >= rem:
                    final.append(test)
                    live &= ~L
                else:
                    active.append(U)
                    t = F(rem-test["P"],beta)
                    limit = t if limit is None else min(t,limit)
        if active:
            run.step(active,limit)
        else:
            check(not live, "adaptive stop")
    Y,B,G,ap = (sum((t[k] for t in final),zero) for k in ("Y","B","G","ap"))
    check(Y+B == sum(dt*len(active) for dt,parts,active,prefix in run.hist)
          and beta*B <= p*Y <= G+rho*ap+beta*B, "global stop")
    buy = [item for t in final for item in t["buy"]]
    selected = [(t,op) for t in final for op in t["taken"]]
    events["greedy buys"] += len(buy)
    events["selected blocks"] += len(selected)
    events["triple connectors"] += sum(op[2].bit_count() >= 2 for t,op in selected)
    FG = g.prune(run.replay(D,[S for S,c,E in buy]) | union(E for S,c,E in buy))
    links = [op[3] for t,op in selected]
    quotient,yq,_ = basic(g,D,links=links)
    FA = g.prune(quotient | union(op[4] for t,op in selected))
    CG,CA = g.cost(FG),g.cost(FA)
    check(CG <= 2*(Y+B)-G and sum(yq) <= CG and D & g.served(FA) & g.served(FG) == D,
          "two candidates")
    chosen = FG if CG <= CA else FA
    C = min(CG,CA)
    W1,W5,Ws = ([zero]*len(g.d) for j in range(3))
    for t in final:
        for l,(dt,M,N) in enumerate(t["rows"]):
            for U in N:
                i,mask = t["cert"][l][U]
                W1[i] += dt
                for j in bits(mask):
                    W5[j] += dt
    used = 0
    for t,op in selected:
        check(not (used & op[1]), "global disjoint packing")
        used |= op[1]
        for j in bits(op[2]):
            Ws[j] += op[6]
    charges = W1,W5,Ws,yq
    check(sum(W1) == Y and sum(W5) <= 5*Y and sum(Ws) <= 3*Y, "charge support")
    e = [F(sum(x*y for x,y in zip(coeff,terms)),1+rho) for terms in zip(*charges)]
    if sum(e) > mass*C:
        check(C < r*Y, "fallback condition")
        e = [F(C*x,Y) for x in W1]
        events["scaled prices"] += 1
    elif Y:
        events["full mass branch"] += 1
    check(sum(e) <= mass*C and all(t >= 0 for t in e), "charge mass")
    partial_checks(g,D,run,tests,selected,links,charges,Y,B,CG,CA,C,e)
    return chosen,e


def upper(g,D):
    if not D:
        return 0,[zero]*len(g.d)
    if g.n > 8:
        E,y,_ = basic(g,D)
        Y = sum(y)
        if g.cost(E) <= r*Y:
            events["basic shortcuts"] += 1
            return E,[F(g.cost(E)*x,Y) if Y else zero for x in y]
    return adaptive(g,D)


def query(g,z,comparisons):
    # Return an affine intercept and gradient as well as an actual forest.
    events["queries"] += 1
    grid = sorted({q0,half,T,one} | {x for x in z if x > q0})
    const = sum(g.pi)
    grad = [-x for x in g.pi]
    best,Ebest = None,None
    lower_runs = {}
    high_runs = {}
    included = [zero]*len(z)
    for lo,hi in zip(grid,grid[1:]):
        dt = hi-lo
        D = sum(1 << i for i,x in enumerate(z) if x >= hi)
        for i in bits(D):
            included[i] += dt
        if hi <= T:
            if D not in lower_runs:
                lower_runs[D] = basic(g,D,z)
            E,y,run = lower_runs[D]
            k = kap if hi <= half else one
            if D and hi <= half:
                events["clamped intervals"] += 1
            L = [F(x,max(score,half)) for x,score in zip(y,z)]
            check(g.cost(E) <= 2*k*sum(x*s for x,s in zip(L,z)), "lower query")
            for i in bits(D):
                grad[i] += 2*k*dt*L[i]
            for O in comparisons:
                served = g.served(O)
                Oq = g.trim(O,served & D)
                X = g.cost(Oq)
                Yo = dot(y,served)
                check(Yo <= X, "served priority dual")
                bq = max(hi,half)
                sub = zero
                subgrid = sorted({bq,one} | {x for x in z if x > bq})
                for t0,t1 in zip(subgrid,subgrid[1:]):
                    high = sum(1 << i for i,x in enumerate(z) if x >= t1)
                    Xt = g.cost(g.trim(O,served & high))
                    low = dot(y,served & ~high)
                    check(Yo+low+Xt <= 2*X, "single crossing")
                    sub += Xt*(F(1,t0)-F(1,t1))
                    if low:
                        events["lower priority mass"] += 1
                check(dot(L,served) <= F(X,bq)-sub, "reciprocal integral")
        else:
            if D not in high_runs:
                high_runs[D] = upper(g,D)
            E,e = high_runs[D]
            C = g.cost(E)
            scale = dt*(3-hi-lo)
            check(C*dt <= scale*(C-sum(v*(1-s) for v,s in zip(e,z))), "upper query")
            for O in comparisons:
                I = g.served(O) & D
                check(C-dot(e,D & ~I) <= r*g.cost(g.trim(O,I)), "threshold affine charge")
            const += scale*(C-sum(e))
            for i in bits(D):
                grad[i] += scale*e[i]
        val = g.val(E)
        check(not (D & ~g.served(E)) and val <= g.cost(E)+g.pen(g.all & ~D), "threshold cost")
        if best is None or val < best:
            best,Ebest = val,E
    check(all(1-q0-v <= 1-s for v,s in zip(included,z)), "penalty integration")
    const *= A
    grad = [d*A for d in grad]
    check(best <= const+sum(s*d for s,d in zip(z,grad)), "query upper")
    for O in comparisons:
        check(const+dot(grad,g.served(O)) <= A*g.val(O), "query comparison")
    return Ebest,const,grad


def solve(g,stress=False):
    if not g.all:
        return 0
    init = min((ipc(g,g.all),0),key=g.val)
    U = g.val(init)
    if not U:
        events["zero optima"] += 1
        return init
    keep = list(i for i,c in enumerate(g.c) if c <= U)
    reachable = g.served(sum(1 << i for i in keep))
    K0 = g.pen(g.all & ~reachable)
    if not reachable:
        events["forced only"] += 1
        return 0
    def tup(e,v):
        i,j = bits(e)
        return i,j,v
    reduced = Graph(g.n,[tup(g.e[i],g.c[i]) for i in keep],
                    [tup(g.d[i],min(g.pi[i],2*U)) for i in bits(reachable)])
    events["capped penalties"] += sum(g.pi[i] > 2*U for i in bits(reachable))
    m,H = len(reduced.d),100*max(g.n,2)
    gamma = F(eps,m*H*H*U)
    grid = 8*m*m*H*H*10**12
    check(eps**2*grid == 8*m*m*H*H and 2*gamma*eps*U-gamma**2*m*H**2*U**2-F(2*m,grid)
          > F(eps**2,2*m*H*H), "distance constants")
    check((grid//4+1)*F(eps**2,2*m*H*H) > m, "round budget")
    z = [one if g.n <= 8 or x >= U else half for x in reduced.pi]
    out = init
    compare = []
    if reduced.small:
        opt,O = reduced.brute(reduced.all)
        check(opt+K0 == g.brute(g.all)[0], "reduction exact")
        compare = list({O,0,reduced.prune(reduced.full),reduced.prune(reduced.full & 85)})
        target = reduced.served(O)
        if stress:
            pattern = (one,T,half,q0,F(4,5),F(999,1000),zero,F(2,3))
            scores = [pattern[i % len(pattern)] for i in range(m)]
            query(reduced,scores,compare)
            query(reduced,list(reversed(scores)),compare)
    for k in range(grid//4+1):
        E,const,grad = query(reduced,z,compare)
        events["actual rounds"] += 1
        lifted = sum(1 << keep[i] for i in bits(E))
        if reduced.val(E) < 2*U:
            check(g.val(lifted) == reduced.val(E)+K0, "penalty lift")
        out = min(out,lifted,key=g.val)
        check(all(abs(d) <= H*U for d in grad), "gradient bound")
        exact = [min(one,max(zero,x-gamma*d)) for x,d in zip(z,grad)]
        update = [F((v*grid)//1,grid) for v in exact]
        check(all(0 <= v-u < F(1,grid) for v,u in zip(exact,update)), "rounding")
        if compare:
            def distance(values):
                return sum((x-((target >> i) & 1))**2 for i,x in enumerate(values))
            check(distance(update) <= distance(exact)+F(2*m,grid), "rounding error")
            if reduced.val(E) > A*opt+eps*U:
                events["strict descent"] += 1
                check(distance(z)-distance(update) > F(eps**2,2*m*H*H), "projected descent")
        z = update
        box = K0+F(const+sum(min(zero,x) for x in grad),A)
        if compare:
            check(box <= opt+K0, "box bound")
        if k >= 1 and g.val(out) <= R*box:
            events["affine stops"] += 1
            break
        if k >= 1 and g.val(out)*(2-F(1,g.n)) <= R*U:
            events["initializer stops"] += 1
            break
    return out


def run(label,g,known=None,stress=False):
    global case
    case = label
    opt = g.brute(g.all)[0] if known is None else known
    events["instances"] += 1
    if known is None:
        events["edge enumeration"] += 1
    out = solve(g,stress)
    val = g.val(out)
    check(out.bit_count() == g.n-len(g.parts(out).parts()), "returned forest")
    check(opt <= val <= R*opt, "theorem",val,opt)
    if val != opt:
        events["nonoptimal outputs"] += 1
    trace.update(str((label,opt,val,out)).encode("ascii"))
    return val


trace = hashlib.sha256()


def random_cases():
    rng = Random(774731)
    for k in range(440):
        n = rng.randrange(2,8)
        pairs = list(combinations(range(n),2))
        rng.shuffle(pairs)
        def price():
            return F(rng.randrange(0,20),rng.choice((1,1,2,3,7)))
        edges = [(u,v,price()) for u,v in pairs[:rng.randrange(0,min(9,len(pairs))+1)]]
        if k % 5 == 0 and edges:
            edges.append((*edges[0][:2],price()))
        rng.shuffle(pairs)
        demands = [(u,v,price()) for u,v in pairs[:rng.randrange(1,min(9,len(pairs))+1)]]
        if k % 9 == 0:
            demands = [(u,v,1000) for u,v,pv in demands]
        if k % 11 == 0:
            demands = [(u,v,F(1,10000)) for u,v,pv in demands]
        g = Graph(n,edges,demands)
        run("random"+str(k),g,stress=k % 3 == 0)
        if k % 6 == 0 and g.served(g.full):
            adaptive(g,g.served(g.full))


def gap_graph(n,length,depth,pen):
    # K4 or the triangular prism. Each base edge has 'length' internal vertices.
    base = list(combinations(range(4),2)) if n == 4 else [
        (0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)]
    check(all(sum(cross(W,pair(i,j)) for i,j in base) >= 3 for W in range(1,(1 << n)-1)),
          "base 3-edge-connected")
    edges,strong,soft = [],[],[]
    size = 1

    def add(root,k):
        nonlocal size
        V = [root]+list(range(size,size+n-1))
        size += n-1
        strong.extend(combinations(V,2))
        for i,j in base:
            internal = list(range(size,size+length))
            size += length
            path = [V[i]]+internal+[V[j]]
            edges.extend((x,y,one) for x,y in zip(path,path[1:]))
            if k:
                for x in internal:
                    add(x,k-1)
            else:
                soft.extend(internal)

    add(0,depth)
    g = Graph(size,edges,[(i,j,len(edges)+1) for i,j in strong]+[(0,v,pen) for v in soft])
    # Exact enumeration of the path states in a copy, conditional on root service.
    # A missing edge on a non-full path separates two prefixes, allowing a gap.
    def optimum(on,off,rooted):
        best = None
        for B in range(1 << len(base)):
            P = Parts(n,[pair(*base[i]) for i in bits(B)])
            if len(P.parts()) != 1:
                continue
            val = zero
            for i in range(len(base)):
                if B >> i & 1:
                    val += length+1+length*(on if rooted else off)
                else:
                    val += min(x+y+(x+y)*(on if rooted else off)+(length-x-y)*off
                               for x in range(length+1) for y in range(length-x+1))
            if best is None or val < best:
                best = val
        return best
    on,off = zero,pen
    for level in range(depth+1):
        on,off = optimum(on,off,True),optimum(on,off,False)
    check(on <= len(edges) and len(soft) == (length*len(base))**(depth+1), "layer sizes")
    if len(edges) <= 12:
        check(on == g.brute(g.all)[0], "gap oracle crosscheck")
    events["gap family"] += 1
    return g,on


def gaps():
    for n,length,depth,pen in [(4,1,0,F(1,3)),(4,2,0,F(2,3)),(4,4,0,F(1,4)),
                              (4,4,0,F(3,4)),(6,6,0,F(2,3)),(4,1,1,F(2,3)),
                              (4,4,1,F(3,4))]:
        g,opt = gap_graph(n,length,depth,pen)
        val = run("gap"+str((n,length,depth,pen)),g,opt)
        print("gap base=%s subdivisions=%s depth=%s n=%s m=%s OPT=%s ALG=%s" %
              (n,length,depth,g.n,len(g.e),opt,val))


def tight_cases():
    # Path s,m,x,t with leaf u at x. Exact optimum adds the leaf.
    for delta in (F(1,2),F(1,7),F(1,10**18)):
        for t in (1,2,7):
            edges = [(0,1,2*t),(1,2,t),(2,3,t),(2,4,(1+delta)*t)]
            demands = [(0,3,100*t),(1,4,2*t)]
            g = Graph(5,edges,demands)
            E,Q,x = pcsf3(g,g.all)
            O = g.brute(g.all)[1]
            single = sum(v for (W,i),v in x.items() if i == 1 and (g.cut(W) & O).bit_count() == 1)
            check(single == t and Q == 2 and g.pen(Q) == 2*t and g.cost(E) == 4*t
                  and g.cost(O) == (5+delta)*t, "exact balanced cp")
            run("balanced"+str((delta,t)),g,stress=True)
    for k in (4,8,24,64,128):
        star = [(5+i,5+k,1) for i in range(k)]
        chain = [(5+i,6+i,2-F(1,k)) for i in range(k-1)]
        forced = [(5+i,6+i,1000) for i in range(k-1)]
        base = [(0,1,2),(1,2,1),(2,3,1),(2,4,F(3,2))]
        g = Graph(6+k,base+star+chain,[(0,3,1000),(1,4,2)]+forced)
        # Separate components. A tree spanning the k leaves either uses the
        # center and at least k unit-price edges, or takes the entire chain.
        opt = F(11,2)+min(k,(k-1)*(2-F(1,k)))
        init = g.val(ipc(g,g.all))
        check(init == 6+(k-1)*(2-F(1,k)), "tight star initializer")
        val = run("tight"+str(k),g,opt)
        if k == 128:
            print("balanced plus star k=%s OPT=%s IPCSF=%s ALG=%s" % (k,opt,init,val))


def split_tests():
    # Full binary trees encoded as (price, child) pairs, leaves as bit masks.
    global case
    case = "bounded pieces"
    rng = Random(26005)
    for size in (3,5,12,17,50,235,260):
        parts = [1 << i for i in range(size)]
        total = 0
        while len(parts) > 1:
            if size < 200:
                rng.shuffle(parts)
            x,y = parts.pop(),parts.pop()
            u,v = rng.randrange(41),rng.randrange(41)
            total += u+v
            parts.append(((u,x),(v,y)))
        root = parts[0]
        tags,used = {},set()

        def trace_tree(node,key):
            if isinstance(node,int):
                return node,0,set()
            branches = []
            for side,(price,child) in enumerate(node):
                path = key+(side,)
                tag,length,route = trace_tree(child,path)
                branches.append((tag,price+length,route | {path}))
            tag,length,route = branches[1]
            check(not (used & route), "tag path disjointness")
            used.update(route)
            tags[key] = (tag,length)
            return branches[0]

        trace_tree(root,())
        check(sum(v for tag,v in tags.values()) <= total, "path sum")
        for period in (1,2,4,232):
            prices = [0]*period
            for key,(tag,length) in tags.items():
                if key:
                    prices[len(key)%period] += length
            residue = prices.index(min(prices))
            pieces = []

            def split(node,key):
                if isinstance(node,int):
                    return node,0
                S,c = 0,0
                for side,(price,child) in enumerate(node):
                    T,cost = split(child,key+(side,))
                    S |= T
                    c += price+cost
                if key and len(key)%period == residue:
                    tag,length = tags[key]
                    pieces.append((S | tag,c+length))
                    return tag,length
                return S,c

            pieces.append(split(root,()))
            P = Parts(size)
            for S,c in pieces:
                check(S.bit_count() <= (1 << period)+1, "piece marks")
                P.join(S)
            check(len(P.parts()) == 1 and sum(c for S,c in pieces) == total+2*prices[residue]
                  and period*prices[residue] <= total, "piece cost and linkage")
            if len(pieces) > 1 and period == 232:
                events["actual period split"] += 1


def structured():
    check(2-F(1,10001) > R, "size crossover")
    run("size crossover",Graph(10001,[(0,1,1),(1,2,1)],[(0,2,100),(0,1,F(1,100))]))
    run("empty",Graph(0,[],[]))
    run("loops",Graph(1,[(0,0,0)],[(0,0,5)]))
    run("unreachable",Graph(4,[(0,1,0),(2,3,1)],[(0,2,2),(3,1,1)]))
    run("zeros",Graph(6,[(0,1,0),(0,1,1),(1,2,0),(3,4,0),(4,5,1)],
                      [(1,2,8),(2,3,0),(0,4,4),(3,5,4)]),stress=True)
    run("parallel types",Graph(6,[(0,1,0),(2,3,0),(4,5,0),(1,2,4),(3,4,5),(5,0,6)],
                               [(0,2,11),(1,3,8),(0,3,3),(2,5,8),(3,4,7),(0,4,11)]),stress=True)
    run("cascade",Graph(8,[(i,i+1,1 << i) for i in range(7)],
                        [(0,i,1 << (i-1)) for i in range(1,8)]+[(3,6,40),(2,4,5)]),stress=True)
    run("nested",Graph(8,[(0,1,2),(2,3,2),(4,5,2),(6,7,2),(1,2,F(201,100)),
                         (3,4,F(202,100)),(5,6,F(203,100))],
                       [(0,1,99),(2,3,99),(4,5,99),(6,7,99)]),stress=True)
    run("long bits",Graph(4,[(0,1,F(1,2**170+1)),(2,3,2**90),(1,2,F(3,10**80+7))],
                          [(0,2,F(1,2**169)),(1,2,F(1,10**88)),(0,3,2**92)]),stress=True)
    for k in range(3,8):
        cycle = [(i,(i+1)%k,2) for i in range(k)]
        for label,pi in (("sf",10000),("tiny",F(1,100)),("tie",1)):
            for mode in range(3):
                ds = [[(i,j,pi) for i,j,c in cycle],
                      [(0,i,pi) for i in range(1,k)],
                      [(i,(i+2)%k,pi) for i in range(k)]][mode]
                run(label+str((k,mode)),Graph(k,cycle,ds),stress=mode == 0)
    # Chains of optional pairs with disjoint budgets but intersecting paths.
    for k in range(1,13):
        run("shared"+str(k),Graph(6,[(i,i+1,F(k+i,5)) for i in range(5)]+[(0,5,4),(2,4,3)],
                                  [(0,2,2),(1,4,2),(3,5,F(5,4)),(0,4,2),(1,5,2),(4,5,1)]),
            stress=True)


def exhaustive_triangles():
    pairs = list(combinations(range(3),2))
    for states in product(range(3),repeat=6):
        edges = [(i,j,x-1) for (i,j),x in zip(pairs,states) if x]
        demands = [(i,j,x) for (i,j),x in zip(pairs,states[3:]) if x]
        run("triangle"+str(states),Graph(3,edges,demands))
        events["exhaustive triples"] += 1
    check(events["exhaustive triples"] == 3**6, "triangle enumeration")


def main():
    constants()
    split_tests()
    tight_cases()
    structured()
    exhaustive_triangles()
    random_cases()
    gaps()
    for name in ("strict descent","full mass branch","scaled prices","actual period split","balanced cp","historical witnesses",
                 "color transfers","cut revisions","triple connectors","greedy buys",
                 "crossed extensions","uncrossed extensions","missing representative",
                 "lower priority mass","ties","nonoptimal outputs","affine stops","initializer stops"):
        check(events[name] > 0, "test coverage", name)
    check(events["edge enumeration"] >= 500, "suite size")
    print("ratio",R,"query",A,"upper",r,"K",K)
    print("events",sorted(events.items()))
    print("checks",sum(checks.values()),"categories",len(checks))
    print("case digest",trace.hexdigest())
    print("PASS")


if __name__ == "__main__":
    main()

