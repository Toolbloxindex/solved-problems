from canonical import canonical
from collections import Counter
import sys
def classes(name):
    rows=[line.split() for line in open(name)]
    assert all(len(r)==10 and all(len(w)==3 for w in r) for r in rows)
    return {canonical(r) for r in rows},len(rows)
cs,n=classes(sys.argv[1])
reps,m=classes('tenreps')
assert cs==reps and n==54 and m==len(reps)==10
print('Ten row extensions',n,'orbits',m)
def missed(h):
    return [sum(all(a!=b for a,b in zip(u,v)) for v in h) for u in h]
for name in ['final.list']:
    R=[l.split() for l in open(name)]
    print(name,len(R),'maximum internal misses',sorted(Counter(max(missed(h)) for h in R).items()))
    print('Maximum distinct label values in a column',sorted(Counter(max(len(set(c)) for c in zip(*h)) for h in R).items()))
    print('Internal disjoint pairs',sorted(Counter(sum(missed(h))//2 for h in R).items()))
    assert all(4<=max(missed(h))<=5 for h in R)
