"""Recreate the requested input sample from the frozen Step 1 seeds."""
from collections import Counter
from local import boundaries
import json
from pathlib import Path
import random


def choose(r):
    # Reconstruct the frozen draw from two MT words, using integers only.
    return (r.getrandbits(27)<<26)+r.getrandbits(26)<3512807709348987


def draw(t, block, r):
    # Reproduce tough.layered (only the indices needed in the data).
    n = r.randrange(6,12)
    x,h = 0,n-1
    y = r.randrange(2,n-1)
    edges = []
    for _ in range(t-1):
        seq = [x]+[u for u in range(1,n-1) if choose(r)]+[h]
        edges += list(zip(seq,seq[1:]))
    if block==0:
        y = n
        n += 1
        edges += [(h,y),(r.randrange(1,h),y)]
    if block==1:
        v = n
        n += 1
        edges += [(v,h),(v,r.randrange(1,h))]
        h = v
    if block==3:
        depth = r.randrange(1,3)
        y,n = 1,2
        h = 2+6*depth
        edges = [(x,h)]*(t-5)+[(x,y),(y,h)]
        prev = [x]*3
        for j in range(depth):
            a = list(range(n,n+3))
            b = list(range(n+3,n+6))
            n += 6
            r.shuffle(b)
            edges += list(zip(prev,a))
            edges += [(a[i],b[(i+d)%3]) for i in range(3) for d in (0,1)]
            prev = b
        edges += [(u,h) for u in prev]
        n += 1
    for u in range(n):
        if u in {x,y,h}:
            continue
        tails = [a for a,b in edges if b==u]
        heads = [b for a,b in edges if a==u]
        if len(tails)==len(heads)==1:
            edges = [e for e in edges if u not in e]+[(tails[0],heads[0])]
    names = {u:i for i,u in enumerate(sorted(set(a for e in edges for a in e)))}
    edges = [(names[a],names[b]) for a,b in edges]
    return len(names),edges,names[h],names[x],names[y]


def replay(z):
    t,seed = z["t"],z["seed"]
    block = seed%4
    assert block in (0,1,3)
    r = random.Random(t+seed*137)
    for _ in range(80):
        try:
            n,E,h,x,y = draw(t,block,r)
        except (KeyError,IndexError):
            continue
        if n>15:
            continue
        if block==3 or all(d+sum((s>>a)&1 for a in (h,x,y))>=3
                           for s,d,_ in boundaries(n,E)):
            assert n==z["n"]
            return n,E,h,x,y
    raise AssertionError


def sample():
    for line in Path('seeds.jsonl').read_text().splitlines():
        z = json.loads(line)
        yield z,replay(z)


if __name__=="__main__":
    for z,(n,E,h,x,y) in sample():
        if z["two"]:
            print(z["t"],z["seed"],h,x,y,Counter(E))
