"""Exact equal-item tests. The fat components in Cross are stars or singletons."""
from itertools import combinations, product
from fractions import Fraction as Q
from upgrade import union

VALUE = Q(99,100)
MU = Q(1,10**11)


class Cross:
    def __init__(self,length,occupied):
        self.depth=length
        self.occupied=occupied
        self.D={"root":set()}
        self.E={}
        self.fats={}
        self.witness={"root":set()}
        self.prefix=[]
        self.flips=0
        self.L=length
        for strand in range(4):
            q="root"
            for j in range(length+1):
                p=("p",strand,j)
                q=("q",strand,j)
                x,y,f,h=self.letters(strand,j)
                fat=("fat",strand,j)
                self.fats[p]=q
                self.D[p]={x,y,fat}
                self.E[p]={x,y}
                self.witness[p]={fat}
                if j==0:
                    self.D["root"].add(x)
                    self.witness["root"].add(x)
                else:
                    for item in ([h,f] if occupied else [h]):
                        aux=("aux",item)
                        self.E[aux]={item,("spare",item)}
                        self.witness[aux]=self.private(aux)
                        self.D[aux]=self.E[aux]|self.witness[aux]
                if j==length:
                    W=self.private(q)
                else:
                    a,_,c,d=self.letters(strand,j+1)
                    W={a,self.letters(strand^1,j+1)[1],c,d}
                self.D[q]=W|{fat}
                self.witness[q]=W
        assert self.witness.keys()==self.D.keys()
        assert all(T<=self.D[p] and sum((4 if x[0]=="fat" else VALUE) for x in T)>=Q(39,10)
                   for p,T in self.witness.items())
        assert len(union(self.witness.values()))==sum(map(len,self.witness.values()))
        self.thin={p:{x for x in T if x[0]!="fat"} for p,T in self.D.items()}

    @staticmethod
    def letters(s,j):
        return [(letter,s,j) for letter in "xyfh"]

    @staticmethod
    def private(p):
        return {("private",p,k) for k in range(4)}

    def owners(self):
        ans={x:p for p,T in self.E.items() for x in T}
        assert len(ans)==2*len(self.E)
        return ans

    def state(self):
        U=set()
        S={"root"}
        owner=self.owners()
        for A,B in self.prefix:
            assert not S&B
            assert set(owner[x] for pair in A.values() for x in pair if x in owner)==B
            T=union(A.values())|union(self.E[p] for p in B)
            assert not T&U and len(union(A.values()))==2*len(A)
            U.update(T)
            S.update(B)
        # Each component can contribute at most one fat path.
        reach={p:p for p in S}
        reach.update({self.fats[p]:p for p in S if p in self.fats})
        return U,S,reach,owner

    def build(self,round_no,reverse=False,temporary=False):
        U,S,reach,owner=self.state()
        active={p:self.thin[p]-U for p in reach}
        # Even the unhit y has no auxiliary active partner in its own component.
        for A,B in self.prefix:
            for p in B:
                if p[0]=="aux":
                    continue
                left=self.E[p]-union(A.values())
                assert len(left)==1
                for q in (p,self.fats[p]):
                    assert not (left&self.thin[q] and active[q])
        A={}
        B=set()
        used=set()
        pending={}
        def available():
            for p in reach:
                if reach[p] not in used:
                    for x,y in combinations(active[p]-U,2):
                        yield p,{x,y},{owner[z] for z in (x,y) if z in owner}
        def put(p,T):
            assert p in reach and reach[p] not in used
            assert len(T)==2 and T<=active[p]-U
            blocks={owner[x] for x in T if x in owner}
            if not blocks:
                pending[p]=T
            else:
                assert not any(len(C)<len(blocks) for _,_,C in available())
                if len(blocks)==1:
                    assert not any(len(C)==1 and t<=owner.keys() for _,t,C in available())
                assert not B&blocks and not S&blocks
                A[p]=T
                B.update(blocks)
                U.update(union(self.E[q] for q in blocks))
            U.update(T)
            used.add(reach[p])
        if temporary:
            for p in list(reach):
                if p[0]=="aux":
                    put(p,set(sorted(self.witness[p])[:2]))
        for s in range(4):
            j=round_no-s//2
            if 1<=j<=self.L:
                x,y,f,h=self.letters(s,j)
                put(("q",s,j-1),{self.letters(s^1,j)[1] if reverse else x,f})
        if round_no in (0,1):
            put("root",{self.letters(2*round_no+k,0)[0] for k in range(2)})
        assert not list(available())
        if temporary:
            assert pending and set(pending)<=self.prefix[-1][1]
            A0,B0=self.prefix[-1]
            assert len(pending)>MU*len(B0)
            for p,T in pending.items():
                self.E[p]=T
                B0.remove(p)
            owner=self.owners()
            assert all(len({owner[x] for x in T if x in owner})>=1 for T in A0.values())
            self.flips+=1
        else:
            assert not pending
            self.prefix.append((A,B))

    def run(self,bits):
        self.build(0)
        for t,bit in enumerate(bits,1):
            self.build(t,bit)
            if self.occupied:
                self.build(t+1,temporary=True)
        U,S,R,owner=self.state()
        t=len(bits)
        bad=4*t-2
        assert len(S)==1+4+bad and len(U)==8+3*bad
        assert 3*len(S)-len(U)==7
        assert len([p for p in R if len(self.thin[p]-U)>=2])==4
        assert all(len(B)==4 for A,B in self.prefix[1:])
        assert self.flips==int(self.occupied)*t
        return tuple(frozenset((p,frozenset(T)) for p,T in A.items()) for A,B in self.prefix)


def rank_tests():
    # The first side is occupied and the second side free.
    E=[("x","f"),("x","g"),("y","g")]
    def fits(T):
        return len(union(E[i] for i in T))==2*len(T)
    def rank(T):
        return max(j for j in range(len(T)+1) if any(fits(P) for P in combinations(T,j)))
    R=[rank(T) for T in ({0,1},{1,2},{1},{0,1,2})]
    assert R==[1,1,1,2]
    # Even installing both orientations requires an independent replacement.
    for y in ("x","y"):
        for z in ("f","g"):
            T=[{"x","f"},{y,z}]
            assert (len(union(T))==4)==(y=="y" and z=="g")
    assert len(union(({"x","f"},{"y","g"},{"y","z"})))==5
    # Channel relays through the partner f must not change the requesting endpoint.
    allowed={("a","x"),("b","y")}
    assert ("a","y") not in allowed and ("a","y") in set(product("ab","xy"))
    # A virtual swap from b1 to q1 must precede the swap from b2 to q2.
    # Initial fat matching is t -> q1, u -> q2.
    fat={"b1":{"t","u"},"b2":{"t"},"q1":{"t"},"q2":{"u"}}
    def covers(players):
        return any(len(set(a))==len(a) for a in product(*(fat[p] for p in players)))
    assert covers(["b1","q2"]) and covers(["b1","b2"])
    assert not covers(["b2","q1"])
    print("Restricted ranks",R,"shared reservations, wrong exits, subset failure checked")


def fixed_path(depth):
    # Every old source can make one proposal per round. Two rounds
    # suffice for its four fresh child tokens. Parents remain in reach.
    children=[[]]
    for _ in range(depth):
        before=len(children)
        choices=[i for i in range(before) if len(children[i])<4]
        for p in choices:
            children[p].extend(range(len(children),len(children)+2))
            children.extend([[],[]])
        assert all(len(children[p]) in (2,4) for p in range(before))
    m=len(children)
    assert sum(map(len,children))==m-1
    assert children[-1]==[]
    groups=[]
    for p,C in enumerate(children[:-1]):
        groups.extend([p]*(4-len(C)))
    L=len(groups)
    assert L==3*(m-1)
    # These x's were on different occupied pairs even at earlier rounds.
    hidden=[set() for _ in children]
    for i,p in enumerate(groups):
        hidden[p].add(("x",i))
    assert all(len(C)+len(hidden[p])==4 for p,C in enumerate(children[:-1]))
    occupied={("x",i) for i in range(L)}
    partners={("f",i) for i in range(L)}
    assert union(hidden)==occupied
    guards=[{("guard",j,k) for k in range(4)} for j in range(L+1)]
    assert len(union(guards))==4*(L+1)
    inactive=set()
    for i in range(L):
        T={("x",i),("f",i)}
        assert len(T&occupied)==len(T&partners)==1 and not T&inactive
        inactive.update(T|{("y",i)})
    assert all(not D-inactive for D in hidden)
    assert len(inactive)==3*L
    # Real sources form a cut. Only the last one can begin a path.
    reachable=[set() for _ in children[:-1]]+[set(range(L+1))]
    assert sum(bool(D) for D in reachable)==1 and len(reachable)==m
    print("Fixed disjoint chain",L,"compressed rank / source count",Q(1,m))


def mixed_and_double():
    y=Q(71,100)
    z=[Q(1,5),Q(1,5)]
    assert max(z)<1-y and sum(z)+y>=1
    # Two sources take x,f and y,g. They can do this together
    # after releasing the blocker, with no remaining y for its owner.
    D=[{"x","f","a","b"},{"y","g","c","d"}]
    occupied={"x":"p","y":"p","a":"a","b":"b","c":"c","d":"d"}
    A=[{"x","f"},{"y","g"}]
    assert all(T<=D[j] and len(T-set(occupied))==1 for j,T in enumerate(A))
    assert {occupied[x] for x in union(A) if x in occupied}=={"p"}
    assert len(union(A))==4
    assert sum(len(t) for t in (A+[{"y","z"}]))>len(union(A+[{"y","z"}]))
    # If even the total active mass is short then at least four thin
    # items are needed in the inactive part of such a column.
    assert Q(39,10)-(1-y)>Q(359,100)
    print("Multi-item top-up and four-item simultaneous reservation tested")


if __name__=="__main__":
    assert VALUE<1<2*VALUE and 4*VALUE>=Q(39,10)
    rank_tests()
    for occupied in (False,True):
        states={Cross(8,occupied).run(bits) for bits in product(range(2),repeat=6)}
        assert len(states)==64
        a=Cross(66,occupied)
        a.run([0]*64)
        print("Cross","occupied" if occupied else "free","states",len(states),
              "collapses",a.flips,"next width / sources",Q(4,len(a.state()[1])))
    mixed_and_double()
    for depth in (2,4,7):
        fixed_path(depth)
