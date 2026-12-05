"""Prototype exact positive-conjugacy cover size via two-simple local substrings."""
from functools import cache
from stage3_counts import PERMS, L, R, S, product
from stage2_check import is_four_cycle, counts

ids={p:i for i,p in enumerate(PERMS)}
prod=[[ids[product(p,q)] for q in PERMS] for p in PERMS]
tau=[ids[tuple(3-p[3-i] for i in range(4))] for p in PERMS]
import sys
mode = int(sys.argv[2]) if __name__=="__main__" and len(sys.argv)>2 else 0
rank=sorted(range(24),key=lambda i:(L[i],-i if mode else i)).index
finish=[[d for d in range(24) if any(prod[z][d]==x and L[z]+L[d]==L[x] for z in range(24))] for x in range(24)]
start=[[d for d in range(24) if any(prod[d][z]==x and L[z]+L[d]==L[x] for z in range(24))] for x in range(24)]
best=[[max(max(rank(prod[d][e]),rank(tau[prod[d][e]])) for d in finish[x] for e in start[y]
           if L[d]+L[e]==L[prod[d][e]]) for y in range(24)] for x in range(24)]

@cache
def dp(par, head, p, x, n):
    if n==0:
        return (1,int(is_four_cycle(PERMS[p]))) if best[x][tau[head] if par else head]<=rank(head) else (0,0)
    a=b=0
    for y in range(1,23):
        if L[y]<=n and S[y]<=R[x] and best[x][y]<=rank(head):
            aa,bb=dp(par,head,prod[p][y],y,n-L[y]); a+=aa; b+=bb
    return a,b

if __name__=='__main__':
    import sys
    n=int(sys.argv[1]); total=[0,0]
    for m in (0,1):
        for head in range(1,23):
            if rank(tau[head])>rank(head) or n-6*m<L[head]: continue
            a,b=dp(m,head,prod[23 if m else 0][head],head,n-6*m-L[head]); total[0]+=a;total[1]+=b
            if a: print(m,head,a,b)
    print('cover',total,'all',counts(n)[n], 'ratios', [tot/full for tot,full in zip(total,counts(n)[n])])
