#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent five-chart-profile enumeration in chart (not derivative) coordinates."""
from collections import defaultdict
from itertools import combinations_with_replacement, product


def hist(c):
    return tuple(sum((c[(s+k)%5]-c[s])%5==(k*a)%5 for s in range(5)) for k in (1,2) for a in range(5))


def canonical(c):
    return min(tuple((c[(r+s)%5]-c[r])%5 for s in range(5)) for r in range(5))


def main():
    words=defaultdict(set)
    for r in product(range(5),repeat=4):
        c=(0,*r)
        if any(c[s]!=s*c[1]%5 for s in range(5)):words[hist(c)].add(canonical(c))
    assert len(words)==71
    accepted=set()
    for t in combinations_with_replacement(sorted(words),4):
        h=tuple(map(sum,zip(*t)))
        if h[:5]!=h[5:] or any(v not in (0,5,10) for v in h[:5]):continue
        counts=tuple((10-v)//5 for v in h[:5])
        assert sorted(counts)==[1,1,1,1,2]
        d=counts.index(2)
        assert all(len(words[h])==1 for h in t)
        cs={next(iter(words[h])) for h in t}
        assert cs=={canonical(tuple((a*s**3+d*s)%5 for s in range(5))) for a in (1,2,3,4)}
        assert d not in accepted;accepted.add(d)
        print(d,*sorted(cs))
    assert accepted==set(range(5))
    print('Five profiles; the four nonlinear charts are exactly a*s^3+d*s, a=1,2,3,4, up to independent rephasings and additive constants.')

if __name__=='__main__': main()
