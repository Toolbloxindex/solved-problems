"""Exact constructive checks for the four-type argument."""
from collections import Counter, deque
from itertools import permutations

visits = Counter()


def fill(rank, fixed, source, times):
    """Shortest exchange paths in a matroid partition with frozen prefixes."""
    sources = list(source) * times
    sets = [[] for _ in fixed]
    n = len(source)
    assert sum(n - len(f) for f in fixed) == len(sources)
    assert all(rank(f) == len(f) for f in fixed)

    for x in range(len(sources)):
        direct = next((bag for i,bag in enumerate(sets) if len(fixed[i])+len(bag)<n and rank(list(fixed[i])+[sources[y] for y in bag]+[sources[x]])==len(fixed[i])+len(bag)+1), None)
        if direct is not None:
            direct.append(x)
            continue
        paths = {x: None}
        queue = deque([x])
        done = False
        while queue and not done:
            y = queue.popleft()
            for i, bag in enumerate(sets):
                if y in bag:
                    continue
                test = list(fixed[i]) + [sources[u] for u in bag] + [sources[y]]
                if len(test) <= n and rank(test) == len(test):
                    while True:
                        sets[i].append(y)
                        if paths[y] is None:
                            break
                        i, prev = paths[y]
                        sets[i].remove(y)
                        y = prev
                    done = True
                    break
                for j, u in enumerate(bag, len(fixed[i])):
                    if u not in paths and rank(test[:j]+test[j+1:]) == len(test)-1:
                        paths[u] = (i, y)
                        queue.append(u)
        assert done, (x, fixed, source, times)
    out = [list(f)+[sources[u] for u in bag] for f, bag in zip(fixed, sets)]
    assert all(len(f) == n == rank(f) for f in out)
    return out


def matching_layers(rows, count):
    """Each label total must be divisible by count. Split into regular layers."""
    if not count:
        assert not any(rows)
        return []
    assert all(len(row) == count for row in rows)
    copies = Counter()
    adj = []
    for row in rows:
        adj.append([])
        for value in row:
            adj[-1].append((value, copies[value] // count))
            copies[value] += 1
    assert all(v % count == 0 for v in copies.values())
    ans = []
    for _ in range(count):
        match = {}
        def grow(x):
            for y in adj[x]:
                if y in seen:
                    continue
                seen.add(y)
                if y not in match or grow(match[y]):
                    match[y] = x
                    return True
            return False
        for x in range(len(rows)):
            seen = set()
            assert grow(x)
        res = [None]*len(rows)
        for y, x in match.items():
            adj[x].remove(y)
            res[x] = y[0]
        ans.append(res)
    return ans


def graph_layers(records, H):
    """Two free tickets per active symbol. Split by Euler orientation."""
    m = len(records)
    edges = []
    sizes = Counter()
    for i, (r, u, v) in enumerate(records):
        assert 0 <= r <= H and r <= u <= v <= 3*r
        edges.extend([(i, i)]*(H-r))
        for label, amount in enumerate((u-r, v-u, 3*r-v)):
            for _ in range(amount):
                edges.append((i, (label, sizes[label]//(2*H))))
                sizes[label] += 1
    assert all(k % (2*H) == 0 for k in sizes.values())
    names = list(range(m)) + sorted(set(y for x,y in edges if type(y) is tuple))
    idx = {x: i for i, x in enumerate(names)}
    adj = [[] for _ in names]
    for e, (x,y) in enumerate(edges):
        adj[idx[x]].append((idx[y],e))
        adj[idx[y]].append((idx[x],e))
    out = [[] for _ in names]
    used = set()
    for start in range(len(names)):
        cur = start
        while adj[cur]:
            y,e = adj[cur].pop()
            if e not in used:
                used.add(e)
                out[cur].append(y)
                cur = y
        assert cur == start
    for layer in matching_layers(out, H):
        codes = [[] for _ in records]
        for x,y in enumerate(layer):
            if x == y:
                continue
            i, node = sorted((x,y))
            codes[i].append(names[node][0])
        yield [(1+t.count(0),3-t.count(2)) if t else (0,0) for t in codes]


def divide(rank, base, size, others):
    u,v = base[:size], base[size:]
    first, second = [], []
    for x in others:
        p,q = fill(rank,[v,u],x,1)
        first.append(p[len(v):])
        second.append(q[len(u):])
    return u,v,first,second


def three(rank, bases, mult, scale, last=False):
    """Width L, rank scale times L, quotas scale times each weight."""
    data = sorted(((m,list(b)) for m,b in zip(mult,bases) if m),key=lambda p:p[0])
    L = sum(mult)
    if len(data) == 1:
        return [data[0][1]]*L
    if len(data) == 2:
        (a,P),(b,Q) = data
        fixed = [[P[(scale*i+j) % len(P)] for j in range(scale*a)] for i in range(L)]
        return fill(rank,fixed,Q,b)
    assert len(data) == 3 and (last or L%2 == 0 or any(m%2 == 0 for m,_ in data))
    (a,P),(c,X),(b,Q) = data
    k,e = divmod(L,2)
    if last:
        (c,X)=mult[0],bases[0]
        (a,P),(b,Q)=sorted(zip(mult[1:],bases[1:]),key=lambda p:p[0])
        assert a<c<=k
    if e and c == a and b <= k:
        c,b,X,Q = b,c,Q,X
    if e and c == a:
        assert b > 2*a and a%2 == 0
        visits['three split'] += 1
        u,v,l,r = divide(rank,Q,scale*2*a,[P,X])
        left = three(lambda s: rank(v+list(s))-len(v),l,[a,a],scale)
        right = three(lambda s: rank(u+list(s))-len(u),r+[v],[a,a,b-2*a],scale)
        return [v+y for y in left]+[u+y for y in right]
    assert a <= c <= k and (not e or a < c)
    visits['three pairs odd' if e else 'three pairs even'] += 1
    special = Q[:scale*(L-a)] if e else []
    omit = special[scale*b:]
    rows = []
    for x in Q:
        i = k-c+int(x in omit)
        u = k+e-a-int(x in special)
        rows.append([0]*i+[1]*(u-i)+[2]*(k-u))
    layers = matching_layers(rows,k)
    inner = [[x for x,t in zip(Q,col) if t == 0] for col in layers]
    outer = [[x for x,t in zip(Q,col) if t < 2] for col in layers]
    if e:
        outer.append(special)
    unions = fill(rank,outer,P,a)
    prefix = []
    for h,I in zip(unions,inner):
        for j in range(2):
            prefix.append(I+[x for x in h if x in P][j::2]+
                          [x for x in h if x in Q and x not in I][j::2])
    if e:
        prefix.append([x for x in unions[-1] if x not in omit])
    return fill(rank,prefix,X,c)


def short_counts(n,N,A,B,D,a,b,d):
    """Uppercase parameters are degrees. Lowercase parameters are quotas."""
    H,s = divmod(N,3)
    g = H+int(s>0)
    R = g-D//2
    J,V = N-A-D//2,N-B-D//2
    assert A>=B>D and 3*A<=2*N and D%2==0 and R<=H
    assert s!=2 or B>D+1 or 2*B<=N
    size = n-s*d if s else 0
    totals = [s*(n-2*a-d),2*s*(a-b),2*s*b-s*(s-1)*d]
    assert sum(totals)==s*size
    if s:
        for t,bound in zip(totals,[J-R+1,A-B,B-D]):
            assert 0<=t<=size*bound
    assert 0<=R<=J<=V<=3*R
    return H,s,R,J,V,size,totals


def nested(rank,A,B,C,D,X,Y,Z,W):
    n = len(C)
    N = (X+Y+Z+W)//2
    a,b,c,d = [n*t//(2*N) for t in (X,Y,Z,W)]
    H,s,R,J,V,size,totals = short_counts(n,N,X,Y,W,a,b,d)
    visits['triples remainder '+str(s)] += 1
    special = [[0,0,0] for _ in C]
    pos = 0
    for kind,t in enumerate(totals):
        for _ in range(t):
            special[pos % size][kind] += 1
            pos += 1
    short = [(u,u+v) for u,v,w in special]
    rec = [(R-int(i<size),J-u,V-v) for i,(u,v) in enumerate(short)]
    groups = [(3,L) for L in graph_layers(rec,H)]
    if s:
        groups.append((s,short))
    supports = [[x for i,x in enumerate(C) if (L[i][1] or k==s and i<size)]
                for k,L in groups]
    full = fill(rank,supports,D,W//2)
    inner,outer = [],[]
    for (k,L),f in zip(groups,full):
        db = [x for x in f if x in D]
        assert len(db)==k*d
        rows = [[0]*u+[1]*(v-u)+[2]*(k-v) for u,v in L]
        for i,col in enumerate(matching_layers(rows,k)):
            inner.append([x for x,t in zip(C,col) if t==0]+db[i::k])
            outer.append([x for x,t in zip(C,col) if t!=2]+db[i::k])
    return fill(rank,outer,B,Y),inner


def pair_end(rank, unions, inner, A, times):
    prefix = []
    for f,I in zip(unions,inner):
        assert set(I)<=set(f)
        rem = [x for x in f if x not in I]
        rem.sort(key=lambda x:x[0])
        counts = Counter(x[0] for x in rem)
        assert all(t%2==0 for t in counts.values())
        prefix.extend([I+rem[::2],I+rem[1::2]])
    return fill(rank,prefix,A,times)


def arrange(rank,bases,mult):
    """Input mult gives each label's degree. The width is the sum of mult."""
    data = sorted(((t,list(b)) for b,t in zip(bases,mult) if t),key=lambda p:-p[0])
    n = len(data[0][1])
    N = sum(mult)//2
    assert sum(mult)==2*N and all(t*n%(2*N)==0 for t in mult)
    assert n in (N,2*N)
    scale = n//N
    if len(data)<4:
        assert n==2*N or all(t%2==0 for t,_ in data)
        if n==N:
            return double_three(rank,data)
        return three(rank,[b for m,b in data],[m for m,b in data],1)
    (x,P),(y,Q),(z,U),(w,F) = data
    if x>=N:
        visits['dominant'] += 1
        u,v,l,r = divide(rank,P,n*(2*N-x)//(2*N),[Q,U,F])
        left = arrange(lambda f: rank(v+list(f))-len(v),l,[y,z,w])
        right = arrange(lambda f: rank(u+list(f))-len(u),r+[v],[y,z,w,2*x-2*N])
        return [v+f for f in left]+[u+f for f in right]
    for (X,A),(Y,B),(Z,C),(W,D) in permutations(data):
        if X==Y and Z%2==W%2==0 and min(Z,W)<2*X<=N:
            visits['equal pair'] += 1
            unions=three(rank,[B,C,D],[Y,Z//2,W//2],scale,last=True)
            return pair_end(rank,unions,[[u for u in f if u not in B] for f in unions],A,X)
    if x>=z+w and any(t%2==0 for t in (z,w,N-z-w)):
        visits['pure'] += 1
        unions = three(rank,[U,F,Q],[z,w,N-z-w],scale)
        rows = [[i for i,f in enumerate(unions) if e in f] for e in Q]
        layers=matching_layers(rows,N-z-w)
        inner = [[e for col in layers[:N-x] for e,i in zip(Q,col) if i==j] for j in range(N)]
        return pair_end(rank,unions,inner,P,x)
    for (X,A),(Y,B),(Z,C),(W,D) in permutations(data):
        if 3*X<=2*N and X>=Y>W and W%2==0 and (N%3!=2 or Y>W+1 or 2*Y<=N):
            unions,inner=nested(rank,A,B,C,D,X,Y,Z,W)
            return pair_end(rank,unions,inner,A,X)
    raise ValueError(mult)


def double_three(rank,data):
    if len(data)<3:
        return three(rank,[b for m,b in data],[m//2 for m,b in data],1)*2
    (Z,C),(X,A),(Y,B)=data
    N=len(A)
    outer = [[C[(i+j)%N] for j in range(N-Y)] for i in range(N)]
    inner = [f[:N-X] for f in outer]
    return pair_end(rank,fill(rank,outer,B,Y),inner,A,X)


def odd_equal(rank,bases,m):
    """Four equal odd counts at least three. Build one triangle then pairs."""
    A,B,C,D = bases
    n=4*m
    mixed=[]
    u,v,left,right=divide(rank,B,2*m,[C])
    E=u+right[0]
    F=v+left[0]
    assert rank(E)==rank(F)==n
    mixed.append((E,D))
    g,h=fill(rank,[v,left[0]],D,1)
    mixed.extend([(g,C),(h,B)])
    for _ in range((m-3)//2):
        mixed.extend([(E,D),(F,D)])
    unions,inner=[],[]
    for H,P in mixed:
        cuts=[H[::2],H[1::2]]
        unions+=fill(rank,cuts,P,1)
        inner+=cuts
    return pair_end(rank,unions,inner,A,m)
