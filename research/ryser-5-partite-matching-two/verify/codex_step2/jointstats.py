from collections import Counter
import sys
S=Counter()
patterns=[]
for l in open('final.list'):
    h=l.split()
    if '8' in l:
        assert l.strip()=='111 111 122 123 134 245 256 267 278'
        continue
    patterns.append(l)
    D=[sum(1<<i for i,x in enumerate(h) if not any(a==b for a,b in zip(x,y))) for y in h]
    color={}
    for i in range(9):
        if i in color:continue
        color[i]=0
        stack=[i]
        while stack:
            j=stack.pop()
            for k in range(9):
                if D[j]>>k&1:
                    if k not in color:
                        color[k]=1-color[j]
                        stack.append(k)
                    assert color[k]!=color[j]
    t={v for v in D if v.bit_count()==5}
    assert len(t)<=1 and max(v.bit_count() for v in D)>=4
    S[sum(v in t for v in D)]+=1
assert len(patterns)==310
assert all(max(len(set(c)) for c in zip(*l.split()))<=7 for l in patterns)
assert open("remaining.list").readlines()==patterns
print('After triple test, bipartite patterns',len(patterns),'by number of degree five rows',sorted(S.items()))
