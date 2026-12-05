#!/usr/bin/env python3
"""Count words and knot-words independently of Jones, by a walk on S_4."""
from collections import Counter
from itertools import permutations
import sys

n = int(sys.argv[1]) if len(sys.argv) > 1 else 17
states = list(permutations(range(4)))
transpositions = [(1,0,2,3),(0,2,1,3),(0,1,3,2)]
counts = Counter({(0,1,2,3): 1})
for _ in range(n):
    counts = Counter({p: sum(counts[tuple(p[i] for i in s)] for s in transpositions) for p in states})
knots = sum(c for p,c in counts.items() if len({0,p[0],p[p[0]],p[p[p[0]]]}) == 4)
assert sum(counts.values()) == 3**n
print(f'length={n} words={3**n} knot_words={knots}')
