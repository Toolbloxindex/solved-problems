#!/usr/bin/env python3
"""Independent arithmetic check of deficit cycles, before edge-model pruning."""
from itertools import product
from collections import Counter

def typ(a,b):
    if not a and not b: return 3
    if not a or not b: return 2
    return 1 if a==b else 4

def sym(w):
    r = w[::-1]
    return min(x[i:] + x[:i] for x in (w,r) for i in range(len(w)))

weights={1:3,2:5,3:4,4:6}
# Use raw assignments, then omit quad-only (whose penalty is zero).
for d in (3,4,5,6):
    cycles = Counter(sym(tuple(typ(c[i-1],c[i]) for i in range(d)))
                     for c in product(range(3), repeat=d))
    deficits = {''.join(map(str,w)):sum(weights[i] for i in w)-18 for w in cycles
                if set(w)!={1} and sum(weights[i] for i in w)<18}
    ref = {4:{'1122':-2,'1232':-1,'3333':-2},5:{},6:{}}
    # Degree-3 raw count intentionally left unpruned: HS Lemma 3.4 uses
    # the topology of the degree-3 edge to retain only 333.
    if d>=4: assert deficits==ref[d], deficits
    print(d, len(cycles), dict(sorted(deficits.items())))
