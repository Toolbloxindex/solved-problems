from itertools import permutations, product, groupby
from collections import Counter
import sys
def canonical(S):
    cols = list(zip(*S))
    def renums(c):
        cnt = Counter(c)
        b = [list(permutations(list(g))) for _,g in groupby(sorted(cnt,key=cnt.get),cnt.get)]
        return [''.join(str(''.join(map(''.join,order)).index(x)) for x in c) for order in product(*b)]
    shapes = [sorted(Counter(c).values()) for c in cols]
    names = [renums(c) for c in cols]
    def candidates():
        for i,j,k in permutations(range(3)):
            if not shapes[i] <= shapes[j] <= shapes[k]:continue
            for x,y,z in product(names[i],names[j],names[k]):
                yield ' '.join(sorted(a+b+c for a,b,c in zip(x,y,z)))
    return min(candidates())
if __name__ == '__main__':
    shapes = set()
    for line in open(sys.argv[1]):
        if not line.startswith('catalog'):
            shapes.add(canonical(line.split()))
    for s in sorted(shapes):
        print(s)
