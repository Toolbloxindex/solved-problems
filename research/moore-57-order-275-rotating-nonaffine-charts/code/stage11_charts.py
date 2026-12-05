#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exhaust all normalized affine-center K-chart pairs, for each order-five multiplier."""
from collections import Counter, defaultdict
from itertools import product
import json

Q = frozenset({1,3,4,5,9})
P = frozenset(range(1,11))
TYPES = [(2,1),(2,-1),(3,1),(3,-1)]
LEFT = [0,3]
RIGHT = [1,2]

def classify(root):
    """Gauge kappa_0=0. For each complementable chart, quotient the K coefficient by Q."""
    ds = defaultdict(list)
    for w in product(range(11), repeat=4):
        a=(0,*w)
        z=tuple(frozenset(pow(root,-s,11)*(a[(s+d)%5]-a[s])%11 for s in range(5)) for d in (1,2))
        if all(len(x)==5 and 0 not in x for x in z): ds[z].append(a)
    charts={a:(e,1 if b in Q else -1) for e in range(2,5) for b in range(1,11)
            for a in [tuple(b*(pow(root,e*s,11)-1)%11 for s in range(5))]}
    assert len(charts)==30
    saved=set(); pairs=set(); count=0
    for k,as_ in ds.items():
        inv=tuple(P-z for z in k)
        if inv not in ds: continue
        count+=len(as_)*len(ds[inv]); saved.update(as_)
        for a,b in product(as_,ds[inv]): pairs.add(tuple(sorted((charts[a],charts[b]))))
    assert saved==charts.keys()
    # e=3 and e=4 have identical K endpoint multisets after permuting u among
    # the allowed nonzero residues within its sign. This uses no central coordinates.
    for sign in (-1,1):
        def pm(e):
            return sorted(sorted(path_hist(e,sign,u).items()) for u in allowed(sign))
        assert pm(3)==pm(4)
        for e in (2,3,4):
            assert [u for u in allowed(sign) if len(path_hist(e,sign,u))==5]==[0]
    collapsed={tuple(sorted(TYPES.index((min(e,3),s)) for e,s in pair)) for pair in pairs}
    return len(ds),sum(map(len,ds.values())),len(saved),count,sorted(pairs),collapsed

def allowed(sign): return [0,*sorted(sign*x%11 for x in Q)]

def path_hist(e,sign,u):
    return Counter((q*u+sign*pow(q,(1-e)%5,11))%11 for q in Q)

if __name__=='__main__':
    for mu in sorted(Q-{1}):
        k,c,a,n,ps,collapsed=classify(mu)
        assert (k,c,a,n)==(54,280,30,250)
        assert set(ps)=={((2,-1),(2,1)),((2,-1),(3,-1)),((2,1),(3,1)),((3,-1),(3,1)),((4,-1),(4,1))}
        assert collapsed=={tuple(sorted((l,r))) for l in LEFT for r in RIGHT}
        print(json.dumps(dict(root=mu,keys=k,charts=c,complementable=a,ordered_pairs=n,types=ps,collapsed=sorted(collapsed))))
