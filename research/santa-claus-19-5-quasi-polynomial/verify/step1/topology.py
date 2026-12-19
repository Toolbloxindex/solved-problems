"""Small residual complexes. Sparse exact augmented boundary elimination."""
from itertools import combinations
from fractions import Fraction as Q
from math import gcd

def check(ok,*args):
    if not ok:
        raise ArithmeticError(args)


def rank(cols):
    pivots={}
    for col in cols:
        while col:
            i=max(col)
            if i not in pivots:
                pivots[i]=col
                break
            row=pivots[i]
            a,b=row[i],col[i]
            col={j:x for j in col.keys() | row.keys() if (x:=a*col.get(j,0)-b*row.get(j,0))}
            g=gcd(*col.values())
            if g>1:
                col={j:x//g for j,x in col.items()}
    return len(pivots)


def eta(V,E):
    faces=[()]
    inc=0
    for k in range(len(V)+1):
        ids={s:i for i,s in enumerate(faces)}
        nextfaces=[s+(v,) for s in faces for v in sorted(V)
                   if (not s or s[-1]<v) and all(frozenset((u,v)) not in E for u in s)]
        out=rank({ids[t[:j]+t[j+1:]]:(-1)**j for j in range(len(t))} for t in nextfaces)
        b=len(faces)-inc-out
        check(b>=0,"rank")
        if b:
            return k,b
        faces=nextfaces
        inc=out
    return 100,0


V=set(combinations(range(6),2))
def cross(a):
    return a[0]<3<=a[1]
def color(a):
    return a if cross(a) else a[0]//3
C={a for a in V if cross(a)}
E={frozenset((a,b)) for a,b in combinations(V,2) if set(a)&set(b) and color(a)!=color(b)}

def explode(V,E,x,y):
    check(frozenset((x,y)) in E,"edge")
    D={u for e in E if x in e or y in e for u in e}
    return V-D,{e for e in E if not e&D}

def run():
    k,b=eta(V,E)
    print("Triangle pair gadget",len(E),"edges, eta",k,"first Betti",b)
    check(k==2,"eta")
    # Weighted incidence optimum = 3/2 by a uniform distribution and averaging.
    load=[]
    for a in V:
        load.append(sum(len(set(a)&set(b)) for b in V))
        cnt=sum(a==b or frozenset((a,b)) in E for b in C)
        check(cnt==(5 if cross(a) else 6),"closed rows")
    check(set(load)=={10} and Q(len(V),10)==Q(3,2),"incidence")
    # Delete the b contacts of ab, then explode ab with ax.
    a,b,x=0,1,3
    e=(a,b)
    F=E.copy()
    trace=[]
    for j in range(3,6):
        F.remove(frozenset((e,(b,j))))
        trace.append(eta(V,F))
    R,H=explode(V,F,e,(a,x))
    print("Deleted edges, (eta, Betti)",trace,"explosion leaves",len(R),eta(R,H))
    print("Deletions legal",all(t[0]==2 for t in trace))
    check(all(t[0]==2 for t in trace) and eta(R,H)[0]==1,"path")
    check(R==set(combinations([1,2,4,5],2)),"cover ax")
    # The second cheap explosion can follow deletions in the K4 pair graph.
    A=(1,2); B=(4,5)
    F=H.copy()
    for edge in sorted(H,key=lambda e:sorted(e)):
        if not edge&{A,B}:
            F.remove(edge)
            check(eta(R,F)[0]==1,"second deletions")
    R2,H2=explode(R,F,A,(1,4))
    check(not R2 and eta(R2,H2)[0]==0,"end")
    # The remaining K4 needs a 3-item cover, not a second 2-item one.
    print("The initial two-item cover is legal. Full cover minimum",
          min(len(U) for j in range(7) for U in combinations(range(6),j)
              if all(set(U)&set(z) for z in V)))
    count=0
    for mask in range(1<<9):
        S=(V-C)|{a for i,a in enumerate(sorted(C)) if mask>>i&1}
        G={e for e in E if e<=S}
        count+=eta(S,G)[0]==2
    print("Two triangles, all 512 cross subsets, eta 2 count",count)

if __name__=="__main__":
    run()
