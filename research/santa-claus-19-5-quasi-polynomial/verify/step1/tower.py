"""Prescribed legal tie breaking for Search. A complete instance with an integral promise."""
from search import Search, check, Q, union
from collections import Counter

class Tower:
    def __init__(self,width,depth):
        check(width>=3 and width%3==0 and depth>=1)
        self.width=width
        self.depth=depth
        self.V=[]; self.D=[]; self.E={}; self.M={}; self.wit={}
        self.extra={}; self.ctrl={}; self.mask_i={}; self.W={}; self.events=Counter()
        self.root=self.owner(0)
        router=self.root
        for i in range(1,depth+1):
            for j in range(width):
                A=self.items(4)
                G=self.items(4)
                C=self.items(4)
                H=self.items(3)|{min(G)}
                m=self.owner(i,A)
                self.D[m].update(G)
                h=self.owner(i,H,True)
                self.D[h].update(C)
                self.W[i,j]=(m,h,A,G,H,C)
            def bank(k):
                owners=[self.owner(i,self.items(4)) for j in range(k)]
                return owners,frozenset(min(self.E[p]) for p in owners)
            def offer(bundle):
                check(len(bundle)==4)
                return self.option(router,bundle),bundle
            self.ctrl[i]=[]
            # Ordinary controls have three anchors. The last three
            # tokens share a control with a single anchor.
            for j in range(width-2):
                size=3 if j==width-3 else 1
                pp,F=bank(4-size)
                opts={}
                for tag,idx in [('F',2),('R',3),('H',5)]:
                    opts[tag]=offer(F|{max(self.W[i,k][idx]) for k in range(j,j+size)})
                self.ctrl[i].append(opts)
            self.mask_i[i]=[]
            if i>=2:
                for j in range(width):
                    pp2,T=bank(3)
                    self.mask_i[i].append((offer(T|{max(self.W[i-1,j][3])}),
                                           offer(T|self.items(1))))
            # IMPORTANT: one common anchor is retained at the end.
            # Any control anchor works as router for the next depth.
            router=pp[0]
        self.a=Search(self.V,self.D)
        self.a.M=self.M.copy()
        self.a.E=self.E.copy()
        self.a.audit()
        check(len(self.M)==sum(x>=1 for x in self.V),"maximum fat")
        check(len(self.wit)==len(self.D),"witness size")
        check(all(T<=self.D[p] and self.a.val(T)>=self.a.alpha for p,T in self.wit.items()),"witness")
        check(len(union(self.wit.values()))==sum(map(len,self.wit.values())),"witness usage")
        self.hist=None

    def items(self,n):
        j=len(self.V)
        self.V.extend([Q(26,100)]*n)
        return frozenset(range(j,j+n))

    def option(self,p,T):
        r=len(self.V); self.V.append(Q(4))
        self.D[p].add(r)
        q=len(self.D)
        self.D.append(set(T)|{r})
        self.M[r]=q
        self.wit[q]=frozenset({r})
        return q

    def owner(self,i,A=None,private=False):
        p=len(self.D); self.D.append(set(A or ()))
        if A:
            self.E[p]=A
        if private or i==self.depth+1:
            self.wit[p]=self.items(15)
            self.D[p].update(self.wit[p])
        else:
            # One extra fat mate whose 16 desired tokens can be partitioned
            # into four quartets with two distinct blockers each.
            T=frozenset()
            for k in range(8):
                B=self.items(4)
                self.owner(i+1,B)
                T |= frozenset(sorted(B)[:2])
            q=self.option(p,T)
            self.wit[p]=self.wit[q]
            self.wit[q]=T
            self.extra[q]=[frozenset(sorted(T)[j:j+4]) for j in range(0,16,4)]
        return p

    def state(self):
        a=self.a
        W,S,H=a.audit(self.root)
        R=set(a.reach(S))
        busy=union(a.E.values())
        free={p for p in R if len(a.t[p]-W-busy)>=4}
        word=tuple(len(B) for A,B in a.stack)+(a.n+1,)
        check(self.hist is None or self.hist>word,"descent",self.hist,word)
        self.hist=word
        return W,S,R,busy,free

    def push(self,i,tag):
        a=self.a
        W,S,R,busy,free=self.state()
        check(not free,"immediate at build",i,tag,free)
        A=[opts[tag] for opts in self.ctrl[i]]
        if i>1:
            for j,pair in enumerate(self.mask_i[i]):
                m=self.W[i-1,j][0]
                A.append(pair[0 if m in S else 1])
        for p in sorted(R & self.extra.keys()):
            A.extend((p,T) for T in self.extra[p] if not T&W)
        inds={x:p for p,T in a.E.items() for x in T}
        B=set()
        for p,T in A:
            check(p in R and len(T)==4 and T<=a.t[p]-W,"proposal",p,T)
            owners={inds[t] for t in T if t in inds}
            check(len(owners)>=2 and not B&owners,"nonpivotal")
            B |= owners
            W |= T|union(a.E[b] for b in owners)
        check(all(len(a.t[p]-W)<4 for p in R),"not maximal",tag,i)
        check(a.cost(W)>=3*len(S),"price test")
        a.stack.append((A,B))
        self.events[tag]+=1

    def take(self,p,T):
        a=self.a
        W,S,R,busy,free=self.state()
        check(p in free and not T&(W|busy) and T<=a.t[p] and len(T)==4,"take",p)
        check(not a.release(self.root,T,p),"should retain root")

    def activate(self,i,j):
        a=self.a
        m,h,A,G,H,C=self.W[i,j]
        W,S,R,busy,free=self.state()
        check(not free and m in S and not G&W and (G&busy)=={min(G)},"activation")
        # Choose the pivotal option first. Completing the build greedily
        # and discarding the other proposals retains exactly this option.
        # Complete that build, including the price and exhaustion tests.
        chosen = []
        blocked = set()
        owners={x:p for p,T in a.E.items() for x in T}
        for p in [m]+sorted(R):
            options=sorted(a.t[p]-W)
            while len(options)>=4:
                T=frozenset(options[:4])
                chosen.append((p,T))
                new={owners[x] for x in T if x in owners}
                check(new and not new & blocked,"activation build")
                W |= T|union(a.E[b] for b in new)
                blocked |= new
                options=sorted(a.t[p]-W)
        check(all(len(a.t[p]-W)<4 for p in R) and a.cost(W)>=3*len(S),"completion")
        check(a.shortcut(chosen,blocked)==(m,G,h),"flat")
        a.stack.append(([(m,G)],{h}))
        self.take(h,C)
        check(a.E[m]==G and a.E[h]==C,"forward")
        self.events["activate"]+=1

    def call(self,i,tag):
        self.push(i,tag)
        for j in range(self.width):
            m,h,A,G,H,C=self.W[i,j]
            if tag=='F':
                if i<self.depth:
                    self.call(i+1,('F','R','H')[j%3])
                self.activate(i,j)
            elif tag=='R':
                self.take(m,A)
            else:
                self.take(h,H)
        check(len(self.a.stack)==i and len(self.a.stack[-1][1])==1,"converted",i,tag)

    def run(self):
        self.call(1,"F")
        self.a.audit(self.root)
        forward=sum((self.width//3)**k for k in range(self.depth))
        check(self.events==Counter(F=forward,R=forward-1,H=forward-1,
                                   activate=self.width*forward),"recurrence")
        check(self.a.stats["convert"]==3*forward-2,"conversions")
        print("Width",self.width,"depth",self.depth,"players",self.a.n,"items",len(self.V),
              dict(self.events),dict(self.a.stats))

if __name__=="__main__":
    Tower(3,2).run()
    Tower(6,2).run()
    Tower(3,3).run()
