"""Gated version of the Step 1 tower with free and pivotal priority."""
from upgrade import Search, check, Q, union
from collections import Counter

class Tower:
    def __init__(self,width,depth):
        check(width>=3 and width%3==0 and depth>=1)
        self.width=width
        self.depth=depth
        self.V=[]; self.D=[]; self.E={}; self.M={}; self.wit={}
        self.extra={}; self.ctrl={}; self.mask_i={}; self.W={}; self.events=Counter()
        self.gate={}
        self.trigger={}
        self.select={}
        self.reset={}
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
                if i < self.depth:
                    P=self.items(3)|{sorted(G)[1]}
                    Q1=self.items(4)
                    d=self.owner(i,P,True)
                    self.D[d].update(Q1)
                    self.gate[i,j]=(d,P,Q1)
                self.W[i,j]=(m,h,A,G,H,C)
            def bank(k):
                owners=[self.owner(i,self.items(4)) for j in range(k)]
                return owners,frozenset(min(self.E[p]) for p in owners)
            def offer(bundle):
                check(len(bundle)==4)
                return self.option(router,bundle),bundle
            selectors={}
            shared=self.items(3)
            for tag in "FRH":
                T=self.items(4)
                selectors[tag]=self.owner(i-1,T)
                self.select[i,tag]=(*offer(shared|{min(T)}),selectors[tag])
            self.ctrl[i]=[]
            # Ordinary controls have three anchors. The last three
            # tokens share a control with a single anchor.
            for j in range(width-2):
                size=3 if j==width-3 else 1
                pp,F=bank(4-size)
                opts={}
                for tag,idx in [('F',2),('R',3),('H',5)]:
                    T=F|{max(self.W[i,k][idx]) for k in range(j,j+size)}
                    opts[tag]=(self.option(selectors[tag],T),T) if size==3 else offer(T)
                self.ctrl[i].append(opts)
            self.reset[i]=[]
            if i<self.depth:
                for j in range(width):
                    _,T=bank(3)
                    self.reset[i].append((offer(T|{max(self.gate[i,j][2])}),offer(T|self.items(1))))
            self.mask_i[i]=[]
            if i>=2:
                _,T=bank(3)
                for j in range(width):
                    self.trigger[i,j]=offer(T|{max(self.gate[i-1,j][1])})
                for j in range(width):
                    pp2,T=bank(3)
                    self.mask_i[i].append((offer(T|{max(self.W[i-1,j][3])}),
                                           offer(T|self.items(1))))
            # One common anchor is retained at the end.
            # Use that final anchor as router for the next level.
            router=pp[0]
        self.a=Search(self.V,self.D,gamma=Q(1,100))
        self.a.M=self.M.copy()
        self.a.E=self.E.copy()
        self.a.audit()
        check(len(self.M)==sum(x>=1 for x in self.V),"maximum fat")
        check(len(self.wit)==len(self.D),"witness size")
        check(all(T<=self.D[p] and self.a.val(T)>=self.a.alpha for p,T in self.wit.items()),"witness")
        check(len(union(self.wit.values()))==sum(map(len,self.wit.values())),"witness usage")
        # For this fixture all thin values coincide. Memoize the small
        # cardinalities after checking all data and the full witness.
        val={k:Q(13*k,50) for k in range(17)}
        self.a.val=lambda T: val[len(T)] if len(T) <= 16 else Q(13*len(T),50)
        self.a.cost=lambda T: self.a.w[0]*len(T)
        self.a.is_bundle=lambda T: len(T)==4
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
        return set(W),S,R,busy,free

    def push(self,i,tag,command):
        a=self.a
        W,S,R,busy,free=self.state()
        check(not free,"immediate at selector",i,tag,free)
        p,T,owner=self.select[i,tag]
        check(p in R and T<=a.t[p]-W and (T&busy)==(T&a.E[owner]) and len(T&busy)==1,"selector")
        a.stack.append(([(p,T)],{owner}))
        W,S,R,busy,free=self.state()
        check(not free,"immediate at build",i,tag,free)
        # No reachable player has a free or pivotal quartet.
        # The maximum over owners can be computed by tallying only
        # active tokens, which identifies all possible pivots.
        inds={x:p for p,T in a.E.items() for x in T}
        for p in R:
            tokens=a.t[p]-W
            counts=Counter(inds[x] for x in tokens if x in inds)
            check(len(tokens-busy)+max(counts.values(),default=0)<4,"pivot before push",p,i,tag)
        self.events["clean"]+=1
        A=[opts[tag] for opts in self.ctrl[i]]
        A.extend(row[int(tag!="H")] for row in self.reset[i])
        if i>1:
            A.append(self.trigger[i,command])
            for j,pair in enumerate(self.mask_i[i]):
                m=self.W[i-1,j][0]
                A.append(pair[0 if m in S else 1])
        for p in sorted(R & self.extra.keys()):
            A.extend((p,T) for T in self.extra[p] if not T&W)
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

    def call(self,i,tag,command=None):
        self.push(i,tag,command)
        if i>1:
            d,P,Q1=self.gate[i-1,command]
            self.take(d,Q1)
            self.events["open"]+=1
        if tag=="H" and i<self.depth:
            for j in range(self.width):
                d,P,Q1=self.gate[i,j]
                self.take(d,P)
                self.events["reset"]+=1
        for j in range(self.width):
            m,h,A,G,H,C=self.W[i,j]
            if tag=='F':
                if i<self.depth:
                    self.call(i+1,('F','R','H')[j%3],j)
                self.activate(i,j)
            elif tag=='R':
                self.take(m,A)
            else:
                self.take(h,H)
        check(len(self.a.stack)==2*i and len(self.a.stack[-1][1])==1,"converted",i,tag)

    def run(self):
        self.call(1,"F")
        self.a.audit(self.root)
        forward=sum((self.width//3)**k for k in range(self.depth))
        check(self.events["open"]==3*(forward-1),"commands")
        check(self.events["clean"]==3*forward-2,"all pushes")
        resets=self.width*sum((self.width//3)**k for k in range(1,self.depth-1))
        check(self.events==Counter(F=forward,R=forward-1,H=forward-1,
                                   clean=3*forward-2,open=3*(forward-1),reset=resets,
                                   activate=self.width*forward),"recurrence")
        check(self.a.stats["convert"]==3*forward-2,"conversions")
        print("Width",self.width,"depth",self.depth,"players",self.a.n,"items",len(self.V),
              dict(self.events),dict(self.a.stats))

if __name__=="__main__":
    Tower(3,2).run()
    Tower(6,2).run()
    Tower(3,3).run()
