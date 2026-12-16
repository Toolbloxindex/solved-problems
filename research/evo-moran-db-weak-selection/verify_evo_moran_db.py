#!/usr/bin/env python3
"""Exact certificates for Selection and Absorption in the Death-Birth Moran Process. Run with Python 3.10+ on Linux."""
import resource
CAP = min([235_000_000] + [x for x in resource.getrlimit(resource.RLIMIT_AS)
                          if x != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (CAP, CAP))

from fractions import Fraction as F
from collections import namedtuple
from itertools import combinations, permutations
from math import comb, gcd, lcm
from functools import cache

checks = 0


def check(ok, *info):
    global checks
    checks += 1
    if not ok:
        raise ArithmeticError(info)


def graph(n, edges):
    g = [0]*n
    for i, j in edges:
        g[i] |= 1 << j
        g[j] |= 1 << i
    return tuple(g)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b


def complete(n):
    return graph(n, combinations(range(n), 2))


def barbell(a, b, length):
    n = a+b+length-1
    return graph(n, [*combinations(range(a), 2),
                     *combinations(range(n-b, n), 2),
                     *((i, i+1) for i in range(a-1, n-b))])


def solve(rows):
    # Integer augmented system, row gcd cancellation, exact back substitution.
    n = len(rows)
    for k in range(n):
        pivot = rows[k]
        a = pivot[k]
        check(a != 0, 'zero pivot', k)
        for i in range(k+1, n):
            b = rows[i][k]
            if b:
                g = gcd(a, b)
                u, v = a//g, b//g
                w = [u*x-v*y for x,y in zip(rows[i][k+1:], pivot[k+1:])]
                h = gcd(*w)
                rows[i] = [0]*(k+1)+[x//h for x in w]
    ans = [F(0)]*n
    for i in reversed(range(n)):
        ans[i] = (rows[i][-1]-sum(rows[i][j]*ans[j] for j in range(i+1, n)))/F(rows[i][i])
    return ans


def weak(g):
    n = len(g)
    d = list(map(int.bit_count, g))
    M = sum(d)
    pairs = list(combinations(range(n), 2))
    loc = {p:i for i,p in enumerate(pairs)}
    rows = []
    for i,j in pairs:
        row = [0]*(len(pairs)+1)
        row[-1] = row[loc[i,j]] = 2*d[i]*d[j]
        for x,y in [(i,j), (j,i)]:
            for z in bits(g[x] & ~(1 << y)):
                row[loc[min(z,y), max(z,y)]] -= d[y]
        rows.append(row)
    meet = solve(rows)
    w = d.copy()
    for (i,j), t in zip(pairs, meet):
        if not (g[i] >> j) & 1:
            continue
        w[i] += t
        w[j] += t
    check(sum(x*y for x,y in zip(w,d)) == M*M, g, 'return')
    return sum(w)/M, max(meet)


def eleven(which):
    def end(base, kind):
        if kind == 'five':
            return [*( (base+i,base+j) for i,j in combinations(range(5), 2)
                       if (i,j) != (0,1)), (base,base+5), (base+1,base+5)]
        return [*((base+i,base+j) for i,j in combinations(range(4), 2)
                  if kind != 'diamond' or (i,j) != (0,1)),
                *((base+i,base+4) for i in range(3 if kind == 'cap3' else 2))]
    left = end(0, 'diamond')
    edges = {
        'a': [*end(0,'five'), (5,10), *end(6,'cap3')],
        'b': [*left,(4,5),(5,6),(6,7),*combinations(range(7,11),2)],
        'c': [*left,(4,5),(5,10),*end(6,'cap2')],
        'd': [*left,(4,5),(5,10),*end(6,'diamond')]}
    return graph(11, edges[which])


def connected(g):
    a = 1
    while True:
        b = a
        for i in bits(a):
            b |= g[i]
        if a == b:
            return a == (1 << len(g))-1
        a = b


def enumerate_graphs(n):
    # Every connected graph is obtained by adding a vertex to a connected graph.
    if n == 1:
        yield (0,)
        return
    seen = set()
    for old in enumerate_graphs(n-1):
        for a in range(1, 1 << (n-1)):
            g = tuple(x+((a >> i & 1) << (n-1)) for i,x in enumerate(old))+(a,)
            if g in seen:
                continue
            yield g
            for p in permutations(range(n)):
                inv = [p.index(j) for j in range(n)]
                seen.add(tuple(sum(1 << p[i] for i in bits(g[j])) for j in inv))


def orbits(g):
    # Compute the coarsest partition refining initial colors for the flip rates.
    n = len(g)
    top = (1 << n)-1
    tags = [(s.bit_count(), sum(g[i].bit_count() for i in bits(s))) for s in range(top+1)]
    def exits(s):
        for i,z in enumerate(g):
            k = (z & s).bit_count()
            b = z.bit_count()-k
            loss = (s >> i) & 1
            if (b if loss else k):
                h = gcd(k,b)
                yield (k//h, b//h, loss), s ^ (1 << i)
    while True:
        uniq = {}
        col = [uniq.setdefault(t, len(uniq)) for t in tags]
        tags = [(col[s], tuple(sorted((f,col[u]) for f,u in exits(s)))) for s in range(top+1)]
        if len(set(tags)) == len(uniq):
            break
    last = len(uniq)-1
    check(col[0] == 0 and col[top] == last, 'absorbing classes')
    reps = [col.index(i) for i in range(1,last)]
    # Transient ids 0,...,L-1, failure -1, success L.
    rows = [[(f,col[u]-1) for f,u in exits(s) if col[u] != col[s]] for s in reps]
    return rows, [col[1 << i]-1 for i in range(n)], reps


def poly_mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return v


def product(seq):
    p = [1]
    for f in seq:
        p = poly_mul(p,f)
    return p


def small_certificate(g):
    # r=1+y. Compare n*rho with (n-1)*r^(n-2) / sum r^j.
    # An augmented determinant has sign K_n - G. Interpolate at integer y.
    n = len(g)
    rows, start, _ = orbits(g)
    L = len(rows)
    # Simultaneous row/column permutation, removing low-degree rows first.
    adj = [{j for f,j in row if 0<=j<L} for row in rows]
    for i,ns in enumerate(adj):
        for j in ns:
            adj[j].add(i)
    order = []
    remaining = set(range(L))
    while remaining:
        k = min(remaining,key=lambda i:len(adj[i]))
        order.append(k)
        remaining.remove(k)
        for j in adj[k]:
            adj[j].update(adj[k])
            adj[j].difference_update((k,j))
    ix = {i:j for j,i in enumerate(order)}
    rows = [[(f,ix.get(j,j)) for f,j in rows[i]] for i in order]
    factors = [{(a,b) for (a,b,_),j in row if a*b} for row in rows]
    deg = sum(map(len, factors))+n-2
    border = [start.count(i) for i in order]
    def value(r):
        A = []
        for i,(f,row) in enumerate(zip(factors,rows)):
            den = 1
            for a,b in f:
                den *= a*r+b
            v = {}
            for (a,b,loss),j in row:
                t = (den//(a*r+b))*(b if loss else a*r) if a*b else den
                v[i] = v.get(i,0)+t
                if j>=0:
                    v[j] = v.get(j,0)+(t if j==L else -t)
            A.append(v)
        S = sum(r**i for i in range(n-1))
        A.append({j:x*S for j,x in enumerate(border) if x})
        A[-1][L] = (n-1)*r**(n-2)
        # Bareiss elimination, delaying scalar rescaling of untouched rows.
        scales = [1]*(L+1)
        prev = 1
        for i in range(L):
            p = A[i]
            if prev != scales[i]:
                p = {j:x*prev//scales[i] for j,x in p.items()}
            pivot = p.pop(i)
            for j in range(i+1,L+1):
                q = A[j]
                u = q.pop(i,0)
                if u:
                    den = scales[j]
                    for k in q.keys() | p.keys():
                        q[k] = (q.get(k,0)*pivot-u*p.get(k,0))//den
                    scales[j] = pivot
            prev = pivot
        return A[-1][L]*prev//scales[-1]
    # Convert the forward differences in y to monomials by Newton-Horner.
    v = [value(r) for r in range(1,deg+2)]
    dif = []
    fact = 1
    for i in range(deg+1):
        if i:
            fact *= i
        q,h = divmod(v[0],fact)
        check(h == 0, 'interpolation', g)
        dif.append(q)
        v = [y-x for x,y in zip(v,v[1:])]
    p = [dif[-1]]
    for i in reversed(range(deg)):
        p = poly_mul(p,[-i,1])
        p[0] += dif[i]
    check(p[0] == 0 and min(p) >= 0 and (max(p) > 0) == (g != complete(n)),
          'beneficial certificate',g,p[:6])
    if g != complete(n):
        q = [sum((-1)**j*v*comb(len(p)-1-j,k-j) for j,v in enumerate(p[:k+1]))
             for k in range(len(p))]
        signs = [v>0 for v in q if v]
        changes = sum(a!=b for a,b in zip(signs,signs[1:]))
        degrees = set(map(int.bit_count,g))
        check(signs[0] == (len(degrees)==1) and changes == int(
              len(degrees)==1 and degrees!={2}),g,'deleterious signs')
        if changes:
            check(n==6, 'regular crossing at unexpected order')
            d = min(degrees)
            triangles = sum((g[i]&g[j]).bit_count() for i in range(n) for j in bits(g[i]))//6
            lo = {(3,0):17727, (3,2):10382, (4,8):13992}[d,triangles]
            def evaluate(a):
                return sum(c*(a-100000)**j*100000**(len(p)-1-j) for j,c in enumerate(p))
            check(evaluate(lo)<0<evaluate(lo+1),g,'regular crossing')
    return p


def shift(p, a, h):
    # h^deg p((a+y)/h)
    return [sum(c*comb(i,j)*a**(i-j)*h**(len(p)-1-i)
                for i,c in enumerate(p) if i>=j) for j in range(len(p))]


def prepare(g):
    # x=1-1/r. A u=f where u(S)=(M p(S)-volume(S))/x.
    rows,start,reps = orbits(g)
    L = len(rows)
    M = sum(map(int.bit_count,g))
    vol = [sum(g[i].bit_count() for i in bits(s)) for s in reps]+[M,0]
    system = []
    for i,row in enumerate(rows):
        D = {(a,b):(a+b,-b) for (a,b,_),j in row if a*b}
        f = [0]*(len(D)+1)
        A = {i:f.copy()}
        for (a,b,loss),j in row:
            w = product(v for k,v in D.items() if k != (a,b))
            if a*b:
                w = poly_mul(w,[b,-b] if loss else [a,0])
            if 0 <= j < L:
                A.setdefault(j,[0]*len(f))
            for k,c in enumerate(w):
                A[i][k] += c
                if 0 <= j < L:
                    A[j][k] -= c
                f[k] += (vol[j]-vol[i])*c
        check(f[0]==0,'neutral',i)
        system.append((A, f[1:]+[0]))
    # Minimum degree ordering for sparse elimination.
    adj = [set(A)-{i} for i,(A,f) in enumerate(system)]
    for i,U in enumerate(adj):
        for j in U:
            adj[j].add(i)
    order = []
    active = set(range(L))
    while active:
        i = min(active,key=lambda j:len(adj[j]))
        active.remove(i)
        order.append(i)
        for j in adj[i]:
            adj[j].update(adj[i])
            adj[j].difference_update((i,j))
    ix = {j:i for i,j in enumerate(order)}
    return [({ix[j]:v for j,v in system[i][0].items()},system[i][1]) for i in order], [ix[i] for i in start], M


PREC = 210
UNIT = 1 << PREC


def proposals(mat):
    # Rounded integer LU is only a way of proposing polynomial coefficients.
    # No accuracy assumption on it is used in acceptance.
    n = len(mat)
    B = [{j:c*UNIT for j,c in row[0]} for row in mat]
    L = [[] for _ in B]
    U = []
    inv = []
    for i,row in enumerate(B):
        inv.append(UNIT**2//row.pop(i))
        U.append(list(row.items()))
        for j in range(i+1,n):
            v = B[j]
            a = v.pop(i,0)
            if a:
                t = (a*inv[i]) >> PREC
                L[j].append((i,t))
                for k,c in U[i]:
                    v[k] = v.get(k,0)-((c*t) >> PREC)
    def back(b):
        for i,row in enumerate(L):
            b[i] -= sum(t*b[j] for j,t in row) >> PREC
        for i in reversed(range(n)):
            b[i] -= sum(t*b[j] for j,t in U[i]) >> PREC
            b[i] = (b[i]*inv[i]) >> PREC
        return b
    return back


def certify_interval(data,a,h,order=22):
    # y in [-1,1]. Return +1,-1 for a fixed sign, -2 for strictly decreasing.
    system,start,M = data
    mat, rhs = [], []
    max_len = max(len(f) for A,f in system)
    for A,f in system:
        row = [[] for _ in f]
        scale = h**(max_len-len(f))
        for j,p in A.items():
            for k,c in enumerate(shift(p,a,h)):
                if c:
                    row[k].append((j,c*scale))
        mat.append(row)
        rhs.append([c*scale for c in shift(f,a,h)])
    L = len(mat)
    solver = proposals(mat)
    def approximate(N,aux):
        out = []
        for i in range(N+1):
            b = []
            for row,f in zip(mat,rhs):
                val = (int(i==0) if aux else (f[i] if i<len(f) else 0))*UNIT
                for k in range(1,min(i+1,len(row))):
                    z = out[i-k]
                    val -= sum(c*z[j] for j,c in row[k])
                b.append(val)
            out.append(solver(b))
        return out
    def error(out,aux):
        # Direct, exact integer coefficients of residual polynomials.
        e = 0
        for row,f in zip(mat,rhs):
            coeff = [0]*(len(out)+len(row)-1)
            if aux:
                coeff[0] = -UNIT
            else:
                for k,c in enumerate(f):
                    coeff[k] = -c*UNIT
            for k,r in enumerate(row):
                for i,v in enumerate(out):
                    coeff[k+i] += sum(t*v[j] for j,t in r)
            e = max(e,sum(map(abs,coeff)))
        return e
    v = approximate(order,True)
    if 2*error(v,True) > UNIT:
        return 0
    H = 2*max(sum(map(abs,col)) for col in zip(*v))
    u = approximate(order,False)
    res = error(u,False)
    degree = max(map(len,mat))-1+order
    eps = (H*res+UNIT-1)//UNIT
    # Compare S sum(u_singleton) - M(n-1-S)/x.
    S = [(-1)**j*comb(len(start)-1,j+1) for j in range(len(start)-1)]
    W = shift(S,a,h)
    p = poly_mul(W,[sum(v[j] for j in start) for v in u])
    for i,c in enumerate(shift(S[1:],a,h)):
        p[i] += h*c*M*UNIT
    b = len(start)*sum(map(abs,W))
    if abs(p[0]) > sum(map(abs,p[1:]))+b*eps:
        return 1 if p[0]>0 else -1
    norm = max(sum(k*abs(c) for k,r in enumerate(row) for j,c in r) for row in mat)
    de = (H*(degree*res+norm*eps)+UNIT-1)//UNIT
    if -p[1] > sum(i*abs(p[i]) for i in range(2,len(p)))+b*(de+9*eps):
        return -2
    return 0


def verify_eleven():
    values = (F(2668552698098,242579025123),
              F(2890154941667179019,262436329991601232),
              F(88175846355074579,8011935789939084),
              F(328435957,29601736))
    centers = [82271, 991938, 481226, 7125261]
    for w,expected,c in zip('abcd',values,centers):
        g = eleven(w)
        check(weak(g)[0] == expected > 11, w, 'effective size')
        data = prepare(g)
        check(len(data[0]) == dict(a=382, b=574, c=646, d=340)[w], w, 'classes')
        check(max(map(int.bit_count, g)) == (3 if w == 'd' else 4), w, 'maximum degree')
        check(0 < c-11 < c+11 < 10**8//(8 if w == 'a' else 4), w, 'root region')
        intervals = [(1,16),(3,16)] if w=='a' else [(1,8)]
        intervals.extend([(3,8),(3,4)])
        for a,h in intervals:
            flag = certify_interval(data,a,h)
            check(flag == (-2 if a==1 else -1),w,a,h,flag)
        for a,sign in [(c-10,1),(c+10,-1)]:
            check(certify_interval(data,a,10**8,4)==sign, w, a, 'root')
        print('Graph',w,'states',len(data[0]),'unique beneficial root bracket confirmed',flush=True)


def high(g):
    d = list(map(int.bit_count,g))
    top = (1 << len(g))-1

    def boundary(s):
        return [i for i in bits(top^s) if g[i] & s]

    @cache
    def extinction(s):
        if not s:
            return F(1)
        if any(g[i]&s for i in bits(s)):
            return F(0)
        return sum(extinction(s^(1<<i)) for i in bits(s))/(s.bit_count()+len(boundary(s)))

    @cache
    def correction(s):
        if s == top:
            return F(0)
        out = boundary(s)
        a = sum(correction(s|(1<<i)) for i in out)
        if s.bit_count()==1:
            return (a+sum(d[i]-1 for i in out)*extinction(s))/(1+len(out))
        for i in bits(s):
            k = (g[i]&s).bit_count()
            a += F(d[i]-k,k)*extinction(s^(1<<i))
        return a/len(out)
    return [(1-extinction(1<<i),-correction(1<<i)) for i in range(len(g))]


def chain(g,mode):
    # Independent first-step solve in the full subset space for value and slope.
    # In mode 'infty' the variable is 1/r. Otherwise it is r at neutrality.
    n = len(g)
    L = (1 << n)-2
    rows = []
    deriv = []
    scales = []
    for s in range(1,L+1):
        row = [F(0)]*(L+1)
        ds = []
        for i,z in enumerate(g):
            k = (z & s).bit_count()
            b = z.bit_count()-k
            loss = s >> i & 1
            if mode=='infty':
                p = F(int(k>0))
                dp = -F(b,k) if k else F(0)
            else:
                p = F(k,k+b)
                dp = p*(1-p)
            t = s ^ (1 << i)
            w = 1-p if loss else p
            row[s-1] += w
            if t:
                row[t-1] += w if t==L+1 else -w
            ds.append((t,-dp if loss else dp))
        h = lcm(*(x.denominator for x in row))
        rows.append([int(x*h) for x in row])
        scales.append(h)
        deriv.append(ds)
    p = [F(0)]+solve([r[:] for r in rows])+[F(1)]
    sec = []
    for i,ds in enumerate(deriv):
        f = sum(a*(p[t]-p[i+1]) for t,a in ds)*scales[i]
        sec.append([a*f.denominator for a in rows[i][:-1]]+[f.numerator])
    dp = [F(0)]+solve(sec)
    vals = [(p[1<<i],dp[1<<i]) for i in range(n)]
    if mode=='infty':
        return vals
    times = solve([v[:-1]+[h*n] for v,h in zip(rows,scales)])
    return vals, sum(times[(1<<i)-1] for i in range(n))/n


def low(g):
    # Compare a shortest path in the full state graph with connected covers.
    n = len(g)
    top = (1 << n)-1
    dist = [n+1]*(top+1)
    dist[top] = 0
    for _ in range(top+1):
        changed = False
        for s in range(1,top):
            for i,z in enumerate(g):
                loss = s >> i & 1
                k = (z&s).bit_count()
                if (loss and k<z.bit_count()) or (not loss and k):
                    val = dist[s^(1 << i)]+int(not loss and k<z.bit_count())
                    if dist[s]>val:
                        dist[s] = val
                        changed = True
        if not changed:
            break
    ans = [n]*n
    for s in range(1,top+1):
        if any(g[i] & (top^s) for i in bits(top^s)):
            continue
        a = s & -s
        for _ in range(n):
            for i in bits(a):
                a |= g[i]&s
        if a==s:
            for i in bits(s):
                ans[i] = min(ans[i],s.bit_count()-1)
    check(ans==[dist[1<<i] for i in range(n)],g,'cover')
    check((min(ans)==n-2)==(g==complete(n) or all(z.bit_count()==2 for z in g)),
          g,'extremal exponent')
    return 1+min(ans)


def verify_small():
    for n,count in enumerate((1,2,6,21,112),2):
        total = 0
        for g in enumerate_graphs(n):
            total += 1
            check(connected(g),g)
            d = sorted(x.bit_count() for x in g)
            star = d==[1]*(n-1)+[n-1]
            path = d==[1,1]+[2]*(n-2)
            kn = g==complete(n)
            ne,t = weak(g)
            check(F(4*(n-1),n)<=ne<=sum(d)/F(min(d)),g,'weak bounds')
            check((ne==F(4*(n-1),n))==star,g,'weak minimum')
            z,T = chain(g,'neutral')
            check(all(p==F(g[i].bit_count(),sum(d)) for i,(p,b) in enumerate(z)),g)
            check(sum(b for p,b in z)==(ne-2)/2,g,'slope')
            check(T>=max(t,n-1,ne**2/n-1),g,'time tradeoff')
            if star:
                H = sum(F(1,j) for j in range(1,n))
                check(T==F(n-1,n)*(n-1+2*H-F(1,n-1)),g,T,'star time')
                check(sum(b for p,b in z)/n == F(n-2,n*n),g,'star weak slope')
            u = high(g)
            check(u==chain(g,'infty'),g,'strong slope')
            check(all((-b>0)==(n>2) for p,b in u),g)
            un = sum(p for p,b in u)/n
            deg = sum(p*x.bit_count() for (p,b),x in zip(u,g))/sum(d)
            for x,lower,kind in [(un,F(n-1,2*n)+F(n-1,n*n),star),
                                 (deg,F(2,3)-F(1,6*(n-1)),path)]:
                check(lower<=x<=F(n-1,n) and (x==lower)==kind and
                      (x==F(n-1,n))==kn,g,'strong bounds')
            low(g)
            small_certificate(g)
        check(total==count,'enumeration',n,total)
        print('n =',n,'connected graphs =',total,'all checks passed',flush=True)


def finite_values(g, r):
    """Full transient system at a positive rational r, with cost one per update."""
    n = len(g)
    top = (1 << n)-1
    matrix, costs = [], []
    for s in range(1, top):
        row = [F(0)]*top
        for i, mask in enumerate(g):
            k = (s & mask).bit_count()
            b = mask.bit_count()-k
            loss = s >> i & 1
            rate = (b if loss else k*r)/(k*r+b)
            row[s-1] += rate
            dest = s ^ (1 << i)
            if dest:
                row[dest-1] += rate if dest == top else -rate
        scale = lcm(*(x.denominator for x in row))
        matrix.append([int(x*scale) for x in row])
        costs.append(matrix[-1][:-1] + [n*scale])
    p, t = solve(matrix), solve(costs)
    return ([p[(1 << i)-1] for i in range(n)], sum(t[(1 << i)-1] for i in range(n))/n)


def complete_rho(n, r):
    return F(n-1, n)/sum(r**(-j) for j in range(n-1))


def verify_finite_values():
    for n in range(3, 7):
        cycle = graph(n, ((i, (i+1) % n) for i in range(n)))
        harmonic = sum(F(1, j) for j in range(1, n))
        for r in (F(1, 5), F(1, 2), F(1), F(3, 2), F(5)):
            rk = complete_rho(n, r)
            rc = 1/(sum(r**(-j) for j in range(n-1)) + (1+r**(2-n))/2)
            for g, rho in ((complete(n), rk), (cycle, rc)):
                vals, T = finite_values(g, r)
                check(vals == [rho]*n, n, r, 'exact fixation')
                check(T >= n*harmonic*rho, n, r, 'time lower bound')
                if r > 1:
                    M = sum(map(int.bit_count, g))
                    check(T <= 1+2*n*(r+1)*M*(rho-F(1, n))/(r-1), n, r, 'time upper bound')
            check(rc <= rk and (rc == rk) == (r == 1 or n == 3), n, r, 'cycle')
        # Supplement the exact derivatives and limits in verify_small with
        # the referee's rational finite-fitness comparisons.
        star = graph(n, ((0, i) for i in range(1, n)))
        path = graph(n, ((i, i+1) for i in range(n-1)))
        eps = F(1, 10**6)
        diff = sum(finite_values(star, 1+eps)[0])-sum(finite_values(star, 1-eps)[0])
        check(abs(diff/(2*n*eps)-F(n-2, n*n)) < F(1, 10**10), n, 'central difference')
        star_p, _ = finite_values(star, 1/eps)
        path_p, _ = finite_values(path, 1/eps)
        path_pi = sum(p*z.bit_count() for p, z in zip(path_p, path))/(2*n-2)
        check(abs(sum(star_p)/n-F((n-1)*(n+2), 2*n*n)) < F(1, 10**4), n, 'star')
        check(abs(path_pi-(F(2, 3)-F(1, 6*(n-1)))) < F(1, 10**4), n, 'path')
    print('n = 3..6 closed forms, time bounds (19), star and path comparisons passed', flush=True)


def quotient_rho(g, r):
    rows, start, _ = orbits(g)
    count = len(rows)
    matrix = []
    for i, moves in enumerate(rows):
        row = [F(0)]*(count+1)
        for (a, b, loss), j in moves:
            rate = (b if loss else a*r)/(a*r+b)
            row[i] += rate
            if j >= 0:
                row[j] += rate if j == count else -rate
        scale = lcm(*(x.denominator for x in row))
        matrix.append([int(x*scale) for x in row])
    p = solve(matrix)
    return sum(p[i] for i in start)/len(g)


def verify_non_reducers():
    k33 = graph(6, ((i, j) for i in range(3) for j in range(3, 6)))
    cube = graph(8, ((i, i ^ (1 << j)) for i in range(8) for j in range(3)))
    petersen = graph(10, [(i, (i+1) % 5) for i in range(5)]
                     + [(i, i+5) for i in range(5)]
                     + [(i+5, 5+(i+2) % 5) for i in range(5)])
    r = F(1, 20)
    for name, g, c in (('K3,3', k33, 4), ('Q3', cube, 6), ('Petersen', petersen, 7)):
        check(connected(g) and set(map(int.bit_count, g)) == {3}, name, 'cubic')
        check(low(g) == c < len(g)-1, name, 'connected vertex cover')
        rho = quotient_rho(g, r)
        check(rho > complete_rho(len(g), r), name, 'non-reducer', r)
        if g == k33:
            check(rho == sum(finite_values(g, r)[0])/len(g), name, 'full states')
    print('Non-reducers at r = 1/20 confirmed, covers K3,3 = 4, Q3 = 6, Petersen = 7', flush=True)


# Section 2.2. Upper bounds are evaluated as exact rationals. The walk
# estimates giving the envelopes, including the stationary floor, are proved
# in the note. No matrix of order proportional to the constructed n is needed.
Level = namedtuple('Level', 'k L s t r D')
B = 6144                       # b in (7)
C8 = 8192*B**2 + 1
U = 256*8191*B//128            # error on one interval in (9)
DWELL = F(1, 4*48**2)
C_PATH = 18*65**2*(256*C8+64)
C_CLIQUE = 2*(8*B**2+24*U+1024*B+1024+4*C8)/DWELL
C_TOTAL = C_PATH+C_CLIQUE
K_PROOF = int(2*C_TOTAL)


def balanced_levels(K, J, R):
    levels = []
    for i in range(J+1):
        k, L = K*4**i, 32**(J-i)
        s, rem = divmod(R, 16**i)
        t, r, D = L*s*s, F(L, k), s*(s-1)+1
        ctx = (K, J, i)
        check(rem == 0 and s == 2**(5*J-4*i) >= 2**J >= 4, ctx, 's')
        check(1 <= L <= s <= R and L*32**i == R, ctx, 'paths')
        check(F(L, s*s) == F(8**i, R) <= F(1, 4**J) <= F(1, 16), ctx, 'L/s^2')
        check(s*s <= 2*D <= 2*s*s and D == (s-1)**2+s, ctx, 'clique degree sum')
        check(t*8192**i == R**3 and t == 2**(15*J-13*i) >= 4**J >= 16, ctx, 't')
        check(r == F(R, K*128**i) and r/t == F(1, k*s*s), ctx, 'R_i')
        check(r*r/t == F(1, K*K*R*2**i), ctx, 'core scale')
        if i:
            prev = levels[-1]
            check((k, 32*L, 16*s) == (4*prev.k, prev.L, prev.s), ctx, 'ratios')
            check(prev.t == 8192*t and prev.r == 128*r, ctx, 'time order')
        check(k*L == F(K*R, 8**i) and k*s == F(K*R, 4**i), ctx, 'counts')
        check(k*s*s == F(K*R*R, 64**i), ctx, 'mass')
        # Coefficients of the form bound before the resolvent substitution.
        check(F(3*(512+L+1), k) <= 1542*r <= 2048*r, ctx, 'energy in (7)')
        check(F(3, k*D) <= 6*r/t <= 2048*r/t, ctx, 'norm in (7)')
        # Crossing density, taper norm, and every factor in the dwell estimate.
        check(F(1, D)*F(1, L) == F(1, D*L) <= F(2, t), ctx, 'crossing density')
        check(2*L <= F(s*s, 8) <= D, ctx, 'path contribution to taper')
        taper = D + F((L-1)*(2*L-1), 3*L)
        check(D <= taper <= D+2*L <= 2*D, ctx, 'taper norm')
        u = F(L*D, 2)
        check(u/(2*L) == F(D, 4) and D*D/(4*taper) >= F(D, 8), ctx, 'semigroup')
        check(F(1, 3*s) >= F(s, 6*D) and F(1, 6*8) == F(1, 48), ctx, 'one jump')
        check(u >= F(t, 4) and 1+u <= 1+F(t, 2) <= t and u/48**2 >= DWELL*t,
              ctx, 'dwell')
        check(R**3+t <= 2*R**3, ctx, 'horizon')
        levels.append(Level(k, L, s, t, r, D))
    check(levels[0].t == R**3 and levels[-1].t == 4**J <= R, K, J, 'end times')
    check(levels[-1].L == 1 and levels[-1].s == 2**J, K, J, 'last branch')
    return levels


def global_integral(K, R, N, M_lo, M_hi, levels):
    """Enclose the true integral on [0,H] for every core in the degree range."""
    J = len(levels)-1
    t0, tJ = levels[0].t, levels[-1].t
    H = 2*t0
    scale = F(1, K*K*R)
    # List intervals in increasing time, using the bound at the LEFT endpoint.
    intervals = [(0, tJ, F(1, N))]
    for j in reversed(range(J)):
        left, right = levels[j+1], levels[j]
        intervals.append((left.t, right.t, B*left.r/left.t))
    intervals.append((t0, H, B*levels[0].r/t0))
    total = clipped = F(0)
    end, height = 0, F(1, N)
    for start, stop, upper in intervals:
        check(end == start < stop, K, J, N, 'partition', end, start, stop)
        height = min(height, upper)
        check(F(1, M_hi) <= F(1, M_lo) <= height, K, J, N, 'stationary mode', start)
        total += (stop-start)*upper**2
        clipped += (stop-start)*height**2
        end = stop
    check(end == H and len(intervals) == J+2, K, J, 'coverage')
    first = F(tJ, N*N)
    check(first <= F(R, (4*K*R)**2) == scale/16, K, J, 'initial interval')
    # Recompute the middle integral from the opposite traversal. The part
    # between t_i and t_0 consists of indices 0 through i-1, in that order.
    middle = F(0)
    for i in range(1, J+1):
        v = levels[i]
        slab = (levels[i-1].t-v.t)*(B*v.r/v.t)**2
        check(slab == 8191*B**2*scale/2**i, K, J, i, 'square integral slab')
        middle += slab
        check(middle == 8191*B**2*scale*(1-F(1, 2**i)), K, J, i, 'prefix')
        check(F(t0-v.t, M_lo**2) <= middle, K, J, i, 'prefix floor')
    last = (H-t0)*(B*levels[0].r/t0)**2
    check(last == B**2*scale and total == first+middle+last, K, J, 'through H')
    check(scale/162 < F(H, M_hi**2) <= F(H, M_lo**2) <= clipped <= total
          <= C8*scale, K, J, N, 'global integral (8)')
    return total


def error_scales(K, R, N, levels):
    # Compare squared bounds. The bound on the norm falls at least as fast
    # as (1/8)^j, so no rounded roots are used.
    J = len(levels)-1
    initial = F(256*levels[-1].t, N)
    check(initial <= F(64, K), K, J, 'initial error in (9)')
    for j in range(J):
        v, w = levels[j], levels[j+1]
        check((v.t-w.t)*256*B*w.r/w.t == U*v.r, K, J, j, 'error slab')
    for i, v in enumerate(levels):
        weight = F(0)
        for j in range(i, J):
            alpha = F(1, 8**(j-i))
            check(levels[j].r <= v.r*alpha**2, K, J, i, j, 'norm ratio')
            weight += alpha
        check(weight < F(8, 7) and 2*weight**2 < 3, K, J, i, 'norm series')
        check(2*initial+2*U*v.r*weight**2 <= F(128, K)+3*U*v.r, K, J, i, '(9)')


def clique_scales(K, R, levels, integral):
    J = len(levels)-1
    early = err = small = late = actual_mass_late = total = F(0)
    for i, (k, L, s, t, r, D) in enumerate(levels):
        ctx = (K, J, i)
        early_input = k*B**2*r**2 + 3*U*r + F(128, K)
        # First use the computed global envelope and the exact clique mass.
        raw = 4*D**2*(early_input/(D*L) + k*integral + 256*B*r/t)
        eq12 = D**2*(8*early_input/t + F(4*k*C8, K*K*R) + 1024*B*r/t)
        check(raw <= eq12, ctx, 'early and late convolution (12)')
        a = F(D**2*k, t*t)*r*r
        e = F(D**2, t*t)*r
        h = F(D**2, K*t*t)
        z = F(D**2*k, K*K*R*t)
        theta_sq = F(D, s*s)**2
        check(a == theta_sq/k <= F(1, k), ctx, 'early mean')
        check(e == theta_sq/(k*L) <= F(1, k*L) <= F(1, k), ctx, 'early and late error')
        check(h == theta_sq/(K*L*L) <= F(1, K*L*L), ctx, 'initial error')
        target = F(k*s*s, K*K*R*L)
        check(target == F(1, K*2**i), ctx, 'late mean exponent')
        check(target/4 <= z == theta_sq*target <= target, ctx, 'late exact mass')
        check(eq12/t == 8*B**2*a + (24*U+1024*B)*e + 1024*h + 4*C8*z,
              ctx, 'division by t_i')
        bound = (F(8*B**2+24*U+1024*B, k)+F(1024, K*L*L)+4*C8*target)/DWELL
        check(eq12/(DWELL*t) <= bound, ctx, 'meeting probability')
        early += F(1, k)
        err += F(1, k*L)
        small += F(1, K*L*L)
        late += target
        actual_mass_late += z
        total += bound
    check(err <= early == F(4, 3*K)*(1-F(1, 4**(J+1))) < F(4, 3*K) < F(2, K),
          K, J, 'early series')
    check(small == F(1024, 1023*K)*(1-F(1, 1024**(J+1))) < F(1024, 1023*K) < F(2, K),
          K, J, 'path series')
    check(late/4 <= actual_mass_late <= late == F(2, K)*(1-F(1, 2**(J+1)))
          < F(2, K), K, J, 'late series')
    check(total < C_CLIQUE/K, K, J, 'all cliques')
    return total


def construction_parameters():
    check(resource.getrlimit(resource.RLIMIT_AS) == (CAP, CAP) and CAP <= 235_000_000,
          'address space')
    # The series for exp(1) from 1/2! onward has ratios at most 1/3.
    e_upper = 2+F(1, 2)/(1-F(1, 3))
    check(e_upper < 3 and 1/e_upper**2 > F(1, 9), 'exponential bounds')
    check((2*e_upper)**2*(4*e_upper) < 24**2 and 32 > F(3, 2), 'expansion bracket')
    check(2*32 == 64 and 24*F(3, 4)**32 < F(1, 4)
          and F(1, 4)/(1-F(1, 4)) == F(1, 3) < 1, 'core expansion')
    check(4*2*64 == 512 and 512//2 == 256 and 3*2048 == B, 'constants (5)-(7)')
    check(C8 == 309237645313 and U == 100651008 and 2*F(8, 7)**2 < 3, '(8)-(9)')
    check(C_PATH == 6020485869074601600 and C_CLIQUE == 22849680159350784,
          'meeting constants')
    check(2*C_TOTAL == K_PROOF == 12086671098467904768, 'sufficient K')
    cases = levels_checked = 0
    for K in (10, 50, 100, K_PROOF):
        for J in range(2, 17):
            R = 32**J
            ctx = (K, J)
            check(R == 2**(5*J) >= 1024, ctx, 'R')
            levels = balanced_levels(K, J, R)
            cases += 1
            levels_checked += len(levels)
            ports = sum(x.k for x in levels)
            W = sum(x.k*x.L for x in levels)
            S = sum(x.k*x.s for x in levels)
            mass = sum(x.k*x.s**2 for x in levels)
            extra = sum(x.k*(x.s+x.L-1) for x in levels)
            check(ports == F(K*(4**(J+1)-1), 3) <= W < F(8*K*R, 7), ctx, 'ports')
            for value, ratio, base in ((W, 8, K*R), (S, 4, K*R), (mass, 64, K*R*R)):
                limit = F(base*ratio, ratio-1)
                check(value == limit*(1-F(1, ratio**(J+1))) < limit, ctx, 'counts', ratio)
            check(extra == S+W-ports < S+W < (F(4, 3)+F(8, 7))*K*R < 3*K*R,
                  ctx, 'off-core vertices')
            branches = sum(x.k*(x.s*(x.s-1)+2*x.L) for x in levels)
            check(branches == mass-S+2*W == sum(x.k*(1+2*(x.L-1)+x.D)
                                                for x in levels), ctx, 'branch degrees')
            check(sum(x.r**2/x.t for x in levels) < F(2, K*K*R), ctx, 'core series')
            # All n in the padding interval are covered by the same uniform
            # bounds. Check both endpoints and both extremes for 2|E(B)|.
            for n in (8*K*R, 256*K*R-1):
                N = n-extra
                check(n >= 8192*K and 8*K*R <= n < 8*K*32**(J+1), ctx, 'padding')
                check(n == N+S+W-ports and 4*K*R <= F(n, 2) < N <= n < 256*K*R,
                      ctx, 'order')
                check(ports < N and N >= 2 and 64+1 == 65, ctx, 'distinct ports')
                M_lo, M_hi = 2*(N-1)+branches, 64*N+branches
                M_bound = 64*N + F(64*K*R**2, 63) + F(16*K*R, 7)
                check(F(K*R**2, 2) <= K*R*(R-1) <= M_lo <= M_hi <= M_bound < 18*K*R**2,
                      ctx, 'degree sum')
                check(M_bound/(K*R**2) < F(64*256, 1024)+F(64, 63)+F(16, 7*1024) < 18,
                      ctx, 'uniform degree sum')
                check(M_hi <= n*(n-1) and M_lo > N, ctx, 'simple graph')
                integral = global_integral(K, R, N, M_lo, M_hi, levels)
                error_scales(K, R, N, levels)
                check(N+W-ports == n-S < 256*K*R and max(x.L for x in levels) == R,
                      ctx, 'path multiplicities')
                path = 2*65**2*((n-S)*integral+F(256*R, N))
                uniform = 2*65**2*(F(256*K*R*C8, K*K*R)+F(256*R, N))
                check(R**3+1 <= 2*R**3 and 9*path <= 9*uniform <= F(C_PATH, K), ctx, '(11)')
                cliques = clique_scales(K, R, levels, integral)
                check(9*path+cliques < C_TOTAL/K, ctx, 'all meetings')
                # The last step requires K large. For the small test K only
                # check the coefficients of the conditional implication.
                if K == K_PROOF:
                    check(9*path+cliques < C_TOTAL/K == F(1, 2), ctx, 'survival')
                mean_jumps = 2*R**3*F(1, 2)
                edges = N*N*mean_jumps/(2*512*N)
                check(edges == F(N*R**3, 1024), ctx, 'variance and meeting times')
                check(F(R**2, 2304) <= 2*edges/M_hi <= 2*edges/M_lo, ctx, 'effective size')
                check(F(R**2, 2304)-1 >= F(R**2, 4608), ctx, 'subtract one')
                check(F(R**2, 9216*n) > F(n, 9216*(256*K)**2), ctx, 'slope')
    check(cases == 60 and levels_checked == 600, 'scale coverage')
    print('Section 2.2 passed for J = 2..16, K = 10, 50, 100 and', K_PROOF,
          '('+str(cases), 'schedules,', levels_checked, 'levels)', flush=True)
    print('Global integral through H = 2 t_0 enclosed between H/M^2 and', C8,
          '/ (K^2 R), late clique sum < 2/K', flush=True)


if __name__ == '__main__':
    construction_parameters()
    verify_small()
    verify_finite_values()
    verify_non_reducers()
    verify_eleven()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    check(peak*1024 < 235_000_000, 'peak RSS in KiB', peak)
    print(checks, 'checks, 0 failures. Address-space cap', CAP, 'bytes.',
          'Peak RSS (Linux KiB)', peak)
