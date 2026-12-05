"""Independent (no matrix evaluation) count of each contiguous-factor join shard."""
from functools import cache
from stage2_check import PERMS, IDENTITY, is_four_cycle, counts

L = [sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)) for p in PERMS]
R = [set(i for i in range(3) if p[i] > p[i+1]) for p in PERMS]
S = [set(i for i in range(3) if p.index(i) > p.index(i+1)) for p in PERMS]

def product(x,y):
    return tuple(x[y[i]] for i in range(4))

@cache
def extend(side, f, n, prepend):
    if n == 0:
        return {IDENTITY: 1}
    result = dict.fromkeys(PERMS, 0)
    for j in range(1,24):
        x,y = (j,f) if prepend else (f,j)
        if (R[x] >= S[y] if side == 0 else S[y] >= R[x]) and L[j] <= n:
            for p, v in extend(side,j,n-L[j],prepend).items():
                q = product(p,PERMS[j]) if prepend else product(PERMS[j],p)
                result[q] += v
    return result

def shards(n,split,side):
    output = {}
    for f in range(1,24):
        a=b=0
        for m in range(max(split,L[f]), min(split+L[f],n+1)):
            for p,num in extend(side,f,m-L[f],not side).items():
                ph = product(p,PERMS[f]) if not side else product(PERMS[f],p)
                for q,v in extend(side,f,n-m,side).items():
                    if not num or not v:
                        continue
                    a += num*v
                    if is_four_cycle(product(ph,q)):
                        b += num*v
        output[f] = a,b
    assert tuple(map(sum, zip(*output.values()))) == counts(n)[n]
    return output

if __name__ == '__main__':
    import sys
    for f, (a,b) in shards(*map(int,sys.argv[1:])).items():
        print(f,a,b)
