#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact internal-girth shape search in C5 x (C11 semidirect C5)."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

# Shape coordinates: counts in phase 1 low/high, then phase 2 low/high.
# A 'low' label has central coordinate 0, a 'high' label has central coordinate r.
# In profile 0 only use 'low' buckets with limits (4,0,4,0);
# in profile 1 use (1,3,1,3). Counts are for one of each inverse pair.
TYPES = ('none', 'central1', 'central2', 'order11', 'order55-1', 'order55-2')
H = (None, (0,1,0), (0,2,0), (1,0,0), (1,1,0), (1,2,0))
LIMITS = ((4,0,4,0), (1,3,1,3))

def enumerate_shapes(mu, prof, hh):
    G = list(product(range(5),range(5),range(11)))  # phase, central, K
    def enc(r,c,u): return 55*(r%5)+11*(c%5)+u%11
    pw = [pow(mu,k,11) for k in range(5)]
    inv = [enc(-r,-c,-pw[-r%5]*u) for r,c,u in G]
    mul = [[enc(r+s,c+d,u+pw[r]*v) for s,d,v in G] for r,c,u in G]
    options = [[enc(r,k*r,u) for u in range(11)] for r,k in ((1,0),(1,1),(2,0),(2,1))]
    maxs = LIMITS[prof]
    counts = Counter()

    # occupied contains S and nonidentity entries of S*S. There are no repeats.
    def extend(S, occupied, x):
        y = inv[x]
        for k in (x,y,mul[x][x],mul[y][y]):
            b = 1<<k
            if occupied & b: return None
            occupied |= b
        for a in S:
            for k in (mul[a][x],mul[a][y],mul[x][a],mul[y][a]):
                b = 1<<k
                if occupied & b: return None
                occupied |= b
        return occupied

    def go(S, occupied, shape, j0, nextu):
        counts[shape] += 1
        for j in range(j0,4):
            if shape[j] == maxs[j]: continue
            for u in range(nextu if j==j0 else 0, 11):
                # Conjugating the whole set by K preserves its phase-zero pair
                # and can make the first nonzero-phase label's K coordinate zero.
                if not any(shape) and u: break
                x = options[j][u]
                occ = extend(S, occupied, x)
                if occ is not None:
                    q = tuple(z+(i==j) for i,z in enumerate(shape))
                    go(S+(x,inv[x]), occ, q, j, u+1)
    S, occupied = (), 1
    if hh is not None:
        u,c,r = hh
        x=enc(r,c,u)
        occupied=extend((),1,x)
        assert occupied is not None
        S=(x,inv[x])
    go(S,occupied,(0,0,0,0),0,0)
    return counts

if __name__ == '__main__':
    for mu,prof in product((3,4,5,9),range(2)):
        for nam,hh in zip(TYPES,H):
            d=enumerate_shapes(mu,prof,hh)
            print(json.dumps(dict(mu=mu,profile=prof,type=nam,shapes=sorted(d.items()))))
