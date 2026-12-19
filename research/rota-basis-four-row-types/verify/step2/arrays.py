"""One-copy constructions for the Step 2 arithmetic criteria."""
from collections import Counter, deque
from itertools import combinations, permutations
from core import fill, matching_layers, three, odd_equal, nested, pair_end, divide, visits
from profiles import decide


def tickets(elements,records,k):
    rows=[[0]*i+[1]*(v-i)+[2]*(k-v) for i,v in records]
    return [([x for x,y in zip(elements,row) if y==0],
             [x for x,y in zip(elements,row) if y<=1])
            for row in matching_layers(rows,k)]


def halves(rank,C,D,a,b,c,d,delta):
    n=len(C)
    k=n//4
    L,R,first,second=divide(rank,C,2*k,[D])
    gamma=a-b-delta
    out=[]
    for X,Y in [(L,second[0]),(R,first[0])]:
        assert rank(X+Y)==n
        cx=tickets(X,[((c-gamma)//2,(c+gamma)//2)]*len(X),k)
        dy=tickets(Y,[((d-delta)//2,(d+delta)//2)]*len(Y),k)
        out.extend((i+j,v+w) for (i,v),(j,w) in zip(cx,dy))
    return out


def cyclic(totals,m):
    r=[[0,0,0] for _ in range(m)]
    count=0
    for j,total in enumerate(totals):
        for _ in range(total):
            r[count%m][j]+=1
            count+=1
    assert count%m==0
    return [(u,u+v) for u,v,w in r]


def thirds(rank,C,D,a,b,c,d,param):
    delta,k=param
    n=len(C)
    l=n//2-2*k
    i,v=(d-delta)//2,(d+delta)//2
    x,y=(c-(a-b-delta))//2,(c+(a-b-delta))//2
    m=2*k
    parts=[C[:m],C[m:2*m],C[2*m:]]
    sup=[[z for z in C if z not in p] for p in parts]
    bases=fill(rank,sup,D,1)
    small=cyclic([l*x,l*(y-x),l*(m-y)],m)
    assigned=dict(zip(parts[0]+parts[1],small*2))
    ans=[]
    for g,(base,h) in enumerate(zip(bases,[k,k,l])):
        P=sup[g]
        T=[z for z in base if z in D]
        records=[]
        for z in P:
            if z in assigned:
                j,w=assigned[z]
                records.append((j,w) if g==2 else (x-j,y-w))
            else:
                records.append((x//2,y//2) if parts[2].index(z)%2==g else ((x+1)//2,(y+1)//2))
        assert all(i<=j<=w<=h and v<=w for j,w in records)
        for (r,s),(t,u) in zip(tickets(P,records,h),tickets(T,[(i,v)]*len(T),h)):
            ans.append((r+t,s+u))
    return ans


def pairs(rank,C,D,a,b,c,d):
    n=len(C)
    N=n//2
    H=N//2
    R=H+1-d//2
    J,V=N-a-d//2,N-b-d//2
    single=[(int(i<n-2*a-d),int(i<n-2*b-d)) for i in range(n)]
    rows=[]
    for z,(i,v) in enumerate(single):
        r=R-int(z<n-d)
        p,w=J-i,V-v
        assert 0<=r<=H and r<=p<=w<=2*r
        rows.append([0]*(p-r)+[1]*(w-p)+[2]*(2*r-w)+[3]*(H-r))
    groups=[(2,[(1+(t==0),1+(t<2)) if t!=3 else (0,0) for t in row])
            for row in matching_layers(rows,H)]+[(1,single)]
    supports=[[z for i,z in enumerate(C) if L[i][1] or k==1 and i<n-d]
              for k,L in groups]
    bases=fill(rank,supports,D,d//2)
    out=[]
    for base,(k,L) in zip(bases,groups):
        T=[z for z in base if z in D]
        for j,(I,V0) in enumerate(tickets(C,L,k)):
            out.append((I+T[j::k],V0+T[j::k]))
    return out


def balanced_categories(rows):
    """Split each category into full clones then one partial clone."""
    k=len(rows[0])
    counts=Counter(x for row in rows for x in row)
    padding=(-sum(counts.values()))%k
    assert padding==0
    missing=[x for x,t in counts.items() for _ in range((-t)%k)]
    extra=[missing[j:j+k] for j in range(0,len(missing),k)]
    # For each category, put the deficit of its partial clone at the end.
    return [p[:len(rows)] for p in matching_layers(rows+extra,k)]


def gap_unions(rank,B,C,D,t,u):
    n=len(C)
    N=n//2
    k,e=divmod(N,2)
    h=N-t-u
    X=C[:n-t-u]
    S=C[n-t-u:n-t]
    U=C[n-t:]
    single=[(X,S)]
    z=0
    if e:
        z=min(t,h+1)
        single.append((U[:z]+X[u:u+2*h+1-z],S+X[:u]))
    V0=[x+s for x,s in single]
    def row(y):
        i=k-u+sum(y in s for x,s in single)
        v=k+len(single)-t-sum(y in v for v in V0)
        assert 0<=i<=v<=k
        return [0]*i+[1]*(v-i)+[2]*(k-v)
    # The per-round patterns of three near-equal counts are unique as a multiset.
    targets=(n-4*u,4*(u-t),4*t)
    O=S+U
    inside=balanced_categories([row(y) for y in X])
    outside=balanced_categories([row(y) for y in O])
    code=lambda col:tuple(col.count(i) for i in range(3))
    inside.sort(key=code)
    outside.sort(key=code,reverse=True)
    family=[]
    for l,r in zip(inside,outside):
        assert code(l+r)==targets
        assert 2*r.count(0)+r.count(1)<=2*(h+1)
        core=[x for x,tok in zip(C,l+r) if tok==0]
        rest=[x for x,tok in zip(C,l+r) if tok==1]
        family.append((core,rest))
    f=fill(rank,V0+[i+y for i,y in family],B,t)
    prefixes=[x+[y for y in base if y in B] for (x,s),base in zip(single,f)]
    for (core,rest),base in zip(family,f[len(single):]):
        p=[x for x in base if x in B]
        prefixes.extend(core+rest[j::2]+p[j::2] for j in range(2))
    return fill(rank,prefixes,D,u)


def packets_unions(rank,B,C,D,t,u,param):
    f,lengths=param
    n=len(C)
    groups=[]
    for w in lengths:
        m=n-w*t
        e=w*u-f*m
        groups.append([0]*e+[1]*(m-e)+[2]*(n-m))
    labels=matching_layers(groups,n)
    supports=[[x for x,L in zip(D,labels) if L[j]<2] for j in range(len(groups))]
    bases=fill(rank,supports,B,t)
    prefix=[]
    for j,(w,base) in enumerate(zip(lengths,bases)):
        sizes=([1] if w%2 else [])+[2]*(w//2)
        part=[x for x in base if x in B]
        cols=[[] for _ in sizes]
        # Bipartite incidence with these column degrees.
        todo={x:f+int(L[j]==0) for x,L in zip(D,labels) if L[j]<2}
        for h in sorted(range(len(cols)),key=lambda z:-sizes[z]):
            for x in sorted(todo,key=todo.get,reverse=True)[:sizes[h]*u]:
                assert todo[x]>0
                todo[x]-=1
                cols[h].append(x)
        assert sum(todo.values())==0
        for size,col in zip(sizes,cols):
            prefix.append(col+part[:size*t])
            part=part[size*t:]
    return fill(rank,prefix,C,len(prefix)-t-u)


def select_inner(bases,C,a):
    n=len(C)
    N=n//2
    ell=N-a
    X=[x for x in bases[0] if x in C]
    ordinary=bases[1:]
    # Match the column slots to mandatory label copies or an optional copy.
    # A dummy vertex absorbs unused optional capacities.
    cap={}
    adj={}
    def add(x,y,t):
        adj.setdefault(x,[]).append(y)
        adj.setdefault(y,[]).append(x)
        cap[x,y]=t
        cap[y,x]=0
    for i,base in enumerate(ordinary):
        add('start',i,2*ell+1)
        L=[z for z in base if z in C]
        h=(len(L)-1)//2
        assert len(set(L)-set(X))<=h+1
        for z in L:
            add(i,z,1)
    for z in C:
        add(z,'end',ell)
        if z in X:
            add(z,'extra',1)
    add('extra','end',a)
    goal=N*(2*ell+1)
    assert goal==ell*n+a
    while goal:
        prev={'start':None}
        todo=deque(['start'])
        while todo and 'end' not in prev:
            x=todo.popleft()
            for y in adj[x]:
                if y not in prev and cap[x,y]:
                    prev[y]=x
                    todo.append(y)
        y='end'
        while y!='start':
            x=prev[y]
            cap[x,y]-=1
            cap[y,x]+=1
            y=x
        goal-=1
    S=[z for z in X if cap['extra',z]]
    I=[[z for z in C if cap.get((z,i),0)] for i in range(N)]
    return S,I


def finish_odd(rank,bases,A,C,a):
    S,I=select_inner(bases,C,a)
    prefix=[[x for x in bases[0] if x not in S]]
    for j,f in zip(I,bases[1:]):
        rest=sorted((x for x in f if x not in j),key=lambda x:x[0])
        assert all(t%2==0 for t in Counter(x[0] for x in rest).values())
        prefix.extend([j+rest[::2],j+rest[1::2]])
    return fill(rank,prefix,A,a)


def solve(rank,bases,degrees,forced=None):
    info=forced or decide(tuple(degrees))
    method,order,par=info
    data=[(w,b) for w,b in zip(degrees,bases) if w]
    ref=[]
    for weight in order:
        index=next(i for i,(w,b) in enumerate(data) if w==weight)
        ref.append(data.pop(index)[1])
    visits[method]+=1
    if method=='three':
        return three(rank,ref,order,1)
    A,B,C,D=ref
    a,b,c,d=order
    n=len(A)
    N=n//2
    if method=='dominant':
        u,v,left,right=divide(rank,A,n-a,[B,C,D])
        L=solve(lambda f:rank(v+list(f))-len(v),left,[b,c,d])
        R=solve(lambda f:rank(u+list(f))-len(u),right+[v],[b,c,d,2*a-n])
        return [v+y for y in L]+[u+y for y in R]
    if method=="unit":
        return finish_odd(rank,unit_unions(rank,B,C,D),A,C,a)
    if method=='balanced':
        return odd_equal(rank,ref,a)
    if method=='pure':
        bases=three(rank,[B,D,C],[b,d,N-b-d],2)
        rows=[[i for i,f in enumerate(bases) if z in f] for z in C]
        layers=matching_layers(rows,N-b-d)
        inner=[[z for L in layers[:N-a] for z,j in zip(C,L) if j==i] for i in range(N)]
    elif method=='nested':
        bases,inner=nested(rank,A,B,C,D,a,b,c,d)
    elif method in ('gap','packets'):
        if method=='gap':
            visits['gap remainder '+str(N%2)]+=1
            unions=gap_unions(rank,B,C,D,b,d)
        else:
            unions=packets_unions(rank,B,C,D,b,d,par)
        return finish_odd(rank,unions,A,C,a)
    else:
        if method=='halves':
            pairs0=halves(rank,C,D,a,b,c,d,par)
        elif method=='pairs':
            pairs0=pairs(rank,C,D,a,b,c,d)
        else:
            assert method=='thirds'
            pairs0=thirds(rank,C,D,a,b,c,d,par)
        inner,outer=zip(*pairs0)
        bases=fill(rank,outer,B,b)
    return pair_end(rank,bases,inner,A,a)


def unit_unions(rank,B,C,D):
    k=len(C)//4
    L,R,first,second=divide(rank,B,2*k+1,[D])
    E,F=L+second[0],R+first[0]
    def candidates():
        for p in L:
            for w in first[0]:
                small=[[p,w]]
                for row,s in [(E,p),(F,w)]:
                    a=[x for x in row if x in B and x!=s]
                    b=[x for x in row if x in D and x!=s]
                    small.extend(a[j::k]+b[j::k] for j in range(k))
                yield small
        # The proof allows all groupings after central uniformity.
        for X in permutations(B):
            for Y in permutations(D):
                yield [[X[0],Y[0]]]+[list(X[j:j+2]+Y[j:j+2]) for j in range(1,len(X),2)]
    for small in candidates():
        if not all(rank(row)==len(row) for row in small):
            continue
        try:
            return fill(rank,small,C,2*k-1)
        except AssertionError:
            continue
    raise AssertionError('no unit arrangement')
