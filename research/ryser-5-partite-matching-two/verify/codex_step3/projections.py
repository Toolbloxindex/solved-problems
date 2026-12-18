from itertools import combinations
from collections import Counter

count = Counter()
for line in open("remaining.list"):
    c = list(zip(*line.split())) + [range(9), range(9)]
    pairs = [(p,q) for p,q in combinations(range(5), 2) if len(set(c[p])) == len(set(c[q])) == 9]
    assert pairs == [(3,4)]
    count[max(len(set(col)) for col in c[:3])] += 1
assert sum(count.values())==310
print("Checked all ten base pairs on each root. Only the original pair matches all nine rows.")
print("Largest label alphabet on a root", sorted(count.items()))
