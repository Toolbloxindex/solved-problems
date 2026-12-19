"""Step 2 decision and approximation algorithms, adapted from Step 1 search.py."""
from prices import price, Q
from collections import deque, Counter

def check(ok, *message):
    if not ok:
        raise ArithmeticError(message)


def union(sets):
    return frozenset().union(*sets)


class Search:
    """Scale output to 1. A failure certifies infeasibility at 19/5 + gamma."""
    def __init__(self, values, desired, gamma=Q(1,1000), order=None):
        desired = [frozenset(row) for row in desired]
        self.v = tuple(map(Q, values))
        table = {x:price(x) if x < 1 else Q(3) for x in set(self.v)}
        self.w = tuple(table[x] for x in self.v)
        self.n = len(desired)
        import sys
        if sys.getrecursionlimit() < 3*self.n+100:
            sys.setrecursionlimit(3*self.n+100)
        self.gamma = Q(gamma)
        check(0 < gamma <= Q(1,10) and all(t >= 0 for t in self.v), "data")
        self.beta = self.gamma/8
        self.g = 1+self.gamma
        self.alpha = Q(19,5)+self.gamma
        self.K = Q(3,2)*(self.g+1)+2*(self.g+1)/self.beta
        self.order = sorted if order is None else order
        self.f = [frozenset(i for i in D if self.v[i] >= 1) for D in desired]
        self.t = [frozenset(j for j in D if 0 < self.v[j] < 1) for D in desired]
        self.stats = Counter()
        self.M = {}
        # Standard augmenting path search on the fats.
        for p in range(self.n):
            self.augment(p,set())
        self.E = {}
        self.stack = []

    def augment(self,p,seen):
        for i in self.order(self.f[p]-seen):
            if i in seen:
                continue
            seen.add(i)
            if i not in self.M or self.augment(self.M[i],seen):
                self.M[i] = p
                return True
        return False

    def val(self,D):
        return sum((self.v[i] for i in D), Q(0))

    def cost(self,D):
        return sum((self.w[i] for i in D), Q(0))

    def minimal(self,D,t):
        out = set(D)
        s = self.val(D)
        check(s >= t, "short input")
        for i in reversed(self.order(D)):
            if s-self.v[i] >= t:
                out.remove(i)
                s -= self.v[i]
        check(s >= t and all(s-self.v[i]<t for i in out), "minimal")
        return frozenset(out)

    def reach(self,S):
        path = {p:() for p in S}
        todo = deque(self.order(S))
        while todo:
            p = todo.popleft()
            for i in self.order(self.f[p]):
                check(i in self.M,"nonmaximum matching")
                q = self.M[i]
                if q not in path:
                    path[q] = path[p]+((p,i),)
                    todo.append(q)
        check(len(path)==len(S)+len(union(self.f[p] for p in path)), "Hall")
        return path

    def layer_items(self,A,B):
        return union(D for p,D in A) | union(self.E[b] for b in B)

    def is_bundle(self,D):
        amount=self.val(D)
        return amount>=1 and all(amount-self.v[i]<1 for i in D)

    def audit(self, root=None):
        fat = set(self.M.values())
        check(len(fat)==len(self.M) and not fat.intersection(self.E),"owners")
        check(all(i in self.f[p] for i,p in self.M.items()),"fat eligibility")
        busy = union(self.E.values())
        check(len(busy)==sum(map(len,self.E.values())),"overlap")
        for p,D in self.E.items():
            check(D <= self.t[p] and self.is_bundle(D),"bundle")
        if root is None:
            return
        check(root not in fat and root not in self.E,"root")
        U = frozenset()
        S = {root}
        H = 1
        for A,B in self.stack:
            R = self.reach(S)
            items = self.layer_items(A,B)
            check(not U & items and not S & B, "layers")
            check(sum(len(D) for p,D in A)==len(union(D for p,D in A)),"proposals")
            proposed = union(D for p,D in A)
            check(B=={b for b,e in self.E.items() if e & proposed}, "blockers")
            for p,D in A:
                check(p in R and D<=self.t[p] and self.val(D-busy)<1,"live")
            if len(B)==1:
                check(len(A)==1 and self.cost(items)<=3,"flat")
                D=A[0][1]
                check(self.val(D)>=1 and all(self.val(D-{j})<1 for j in D),"single size")
            else:
                for p,D in A:
                    check(self.val(D)>=self.g and all(self.val(D-{j})<self.g for j in D),"branch size")
                check(self.shortcut(A,B) is None and 8*len(A)<=5*len(B),"branch")
                check(self.cost(items)<=Q(47,16)*len(B),"price")
                check(self.K*len(A)>=Q(1,16)*H,"growth")
                H += len(B)
            U |= items
            S |= B
        check(3*len(S)-self.cost(U)>=Q(1,16)*H, "invariant")
        return U,S,H

    def shortcut(self,A,B):
        owner={j:b for b in B for j in self.E[b]}
        busy=frozenset(owner)
        for p,D in A:
            F = D-busy
            if self.val(F)>=1:
                return p,self.minimal(F,1),None
            for b in self.order({owner[j] for j in D if j in owner}):
                D1 = F | (D & self.E[b])
                if self.val(D1)>=1:
                    return p,self.minimal(D1,1),b
        return None

    def build(self,U,S,H):
        R = self.reach(S)
        busy = union(self.E.values())
        for p in self.order(R):
            F = self.t[p]-U-busy
            if self.val(F)>=1:
                return self.minimal(F,1),p
        A,B = [],set()
        inactive = U
        used = frozenset()
        while True:
            p = next((p for p in self.order(R) if self.val(self.t[p]-inactive)>=self.g),None)
            if p is None:
                break
            D = self.minimal(self.t[p]-inactive,self.g)
            A.append((p,D))
            used |= D
            inactive |= D
            for b,e in self.E.items():
                if D & e:
                    if b in B:
                        self.stats["reuse"]+=1
                    check(self.val(e & (used-D))<=self.beta,"limited")
                    B.add(b)
                    if self.val(e & used)>self.beta:
                        inactive |= e
        check(self.cost(inactive-U)<=self.K*len(A),"budget")
        check(all(self.val(self.t[p]-inactive)<self.g for p in R),"stopping")
        if self.cost(inactive)<3*len(S):
            self.stats["failure"]+=1
            return False
        check(self.K*len(A)>=Q(1,16)*H and A,"birth")
        self.stack.append((A,B))
        choice = self.shortcut(A,B)
        if choice:
            q,D,b=choice
            check(b is not None, "free chosen before")
            self.stack[-1]=([(q,D)],{b})
            self.stats["flat"]+=1
        else:
            self.stats["branch"]+=1
        return None

    def release(self,root,D,p):
        # The earliest layer whose owner can reach the free endpoint.
        check(self.val(D)>=1 and not D & union(self.E.values()), "unblocked")
        for idx,B in enumerate([{root}]+[B for A,B in self.stack]):
            paths=self.reach(B)
            if p in paths:
                break
        check(p in paths,"path")
        edges=paths[p]
        src = edges[0][0] if edges else p
        prefix=self.stack[:idx]
        check(all(not (D & self.layer_items(A,B)) for A,B in prefix),"install")
        oldS = {root}|set(union(B for A,B in prefix[:-1]))
        if idx:
            check(not ({q for q,i in edges}|{p}) & self.reach(oldS).keys(),"earliest")
        for q,i in edges:
            self.M[i]=q
        if edges:
            self.stats["flip"]+=1
        self.stack=prefix
        if idx:
            del self.E[src]
        self.E[p]=D
        self.stats["install"]+=1
        if not idx:
            return True
        A,B=self.stack[-1]
        single_before=len(B)==1
        B.remove(src)
        choice=self.shortcut(A,B)
        check((choice is not None and choice[2] is None)==single_before,"cascade type")
        if not choice:
            self.stats["shrink"]+=1
            return False
        q,V,b=choice
        if b is not None:
            self.stats["convert"]+=1
            self.stack[-1]=([(q,V)],{b})
            return False
        # A single release from a stable branch cannot free a proposal.
        # Its old free part plus this hit was short by nonpivotality.
        self.stats["cascade"]+=1
        self.stack.pop()
        return self.release(root,V,q)

    def run(self):
        for root in self.order(set(range(self.n))-set(self.M.values())-self.E.keys()):
            old = set(self.M.values())|set(self.E)
            self.stack=[]
            prev=None
            while True:
                state = self.audit(root)
                word=tuple(len(B) for A,B in self.stack)+(self.n+1,)
                check(prev is None or prev>word,"signature",prev,word)
                prev=word
                self.stats["maxdepth"]=max(self.stats["maxdepth"],len(self.stack))
                ret=self.build(*state)
                if ret is False:
                    return None
                if ret is not None and self.release(root,*ret):
                    break
            self.audit()
            check(set(self.E)|set(self.M.values())==old|{root},"augmentation")
        self.audit()
        return self.E | {p:frozenset({i}) for i,p in self.M.items()}


def approximate(values,desired,gamma=Q(1,1000)):
    # On a common denominator, OPT is an integer. Search over integer promises.
    from math import lcm
    values=tuple(map(Q,values))
    desired=[set(row) for row in desired]
    check(all(v>=0 for v in values) and 0<gamma<=Q(1,10),"input")
    D=lcm(*(Q(v).denominator for v in values))
    V=[int(Q(v)*D) for v in values]
    lo,hi=0,sum(V)+1
    best={p:frozenset() for p in range(len(desired))}
    while lo+1<hi:
        mid=(lo+hi)//2
        scale=(Q(19,5)+gamma)/mid
        out=Search([x*scale for x in V],desired,gamma).run()
        if out is None:
            hi=mid
        else:
            lo,best=mid,out
    return best
