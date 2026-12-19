"""Port gadget, small full demand checks and a supported fractional vertex."""
from itertools import product,combinations
from fractions import Fraction as Q
from functools import lru_cache
from search import check


def ports():
    # Pattern p has two adjacent ports, each also adjacent to all desired items.
    # Return all possible served masks under port saturation.
    def enumerate_masks(neighbors):
        @lru_cache(None)
        def walk(active,items):
            if not active:
                return {0}
            bit=active&-active
            i=bit.bit_length()-1
            rest=active^bit
            partner=1<<(i^1)
            outcomes=set()
            if rest & partner:
                outcomes.update(walk(rest^partner,items))
            avail=items & neighbors[i//2]
            while avail:
                x=avail&-avail
                avail^=x
                outcomes.update(s|(1<<(i//2)) for s in walk(rest,items^x))
            return outcomes
        return walk(63,15)
    for N in product(range(16),repeat=3):
        hall=set()
        for S in range(8):
            if all((sum(T>>i&1 for i in range(3))*2<=
                    ((N[0] if T&1 else 0)|(N[1] if T&2 else 0)|
                     (N[2] if T&4 else 0)).bit_count())
                   for T in range(8) if T&S==T):
                hall.add(S)
        check(hall==enumerate_masks(N),"matching",N)
    print("Port gadget and demand Hall agree on all 4096 neighborhoods")


def rounding():
    # Indices 0 to 2 are the fats, 3 to 6 the common items, 7 to 9 the tokens.
    v=[31920]*3+[7978]*4+[8]*3+[3989]*24
    cols=[]; mass=[]
    for i in range(3):
        for t in (0,1):
            thin=({3,4,5,6,7+i} if t==0 else set(range(10+8*i,18+8*i))|{7+(i-1)%3})
            cols.extend([thin,{i}])
            mass.extend([Q(t+1,3),Q(2-t,3)])
    check(all(sum(v[r] for r in C)==31920 for C in cols),"target")
    rows=[[Q(i==j//2) for j in range(12)] for i in range(6)]
    for r in range(len(v)):
        row=[Q(r in C) for C in cols]
        used=sum(x*y for x,y in zip(row,mass))
        check(used<=1,"item")
        if used==1:
            rows.append(row)
    for row in rows:
        check(sum(x*y for x,y in zip(row,mass))==1,"tight")
    piv={}
    for row in rows:
        while any(row):
            j=next(i for i,x in enumerate(row) if x)
            if j not in piv:
                piv[j]=[x/row[j] for x in row]
                break
            row=[x-row[j]*y for x,y in zip(row,piv[j])]
    check(len(piv)==12,"vertex")
    failure=Q(0)
    for choice in product((0,1),repeat=3):
        bad=0
        for i,t in enumerate(choice):
            D=cols[4*i+2*t]
            if t==0:
                need=min(k for k in range(5) if 7978*k+8>=8000)
                bad+=need
            else:
                check(sum(v[j] for j in D if j>=10)>=8000,"private")
        if bad>4:
            failure+=Q(2**sum(choice),27)
    check(failure==Q(1,27),"bad")
    print("Support rank",len(piv),"independent failure",failure)


if __name__=="__main__":
    ports()
    rounding()
