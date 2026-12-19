"""Reproducible hostile shore generator and exact packing checks."""
import random
import json
from collections import Counter
from multiprocessing import Pool
from itertools import product
from local import boundaries,inspect,member,sat_full,sat_split,construct_sat
from reserve import cores,rows,solve,verify


def gen(t,i):
    rng = random.Random(134537*i+t)
    kind = i%6
    if kind==0:
        # Acyclic, small, mostly low cuts. Seek a low cut of each type.
        n = rng.randrange(3,10)
        h = 0
        x,y = (n-1,rng.randrange(1,n)) if i%18 else (n-2,n-1)
        E = [(a,a+1) for a in range(n-1) if a!=n-2 or y!=n-2]
        E += [(a,b) for a in range(n) for b in range(a+1,n)
              if rng.randrange(6)==0]
    elif kind==1:
        # Multiple cubic vertices with a single mixed pendant terminal.
        n = 10
        x,h,y = 0,9,8
        E = [(0,h)]*(t-5)+[(0,8),(8,h)]
        a = list(range(1,5))
        b = list(range(5,8))
        rng.shuffle(a)
        rng.shuffle(b)
        E += [(0,v) for v in a]+[(v,h) for v in b]
        E += [(a[j],b[l]) for j,l in [(0,0),(0,1),(1,1),(1,2),(2,2),(2,0),(3,0),(3,1)]]
        return n,E,h,x,y
    elif kind==2:
        # Two high sources and a sink connected to private terminals.
        n = rng.randrange(6,10)
        h,x,y = 0,n-2,n-1
        E = [(0,1),(0,2),(n-3,x),(1,x),(n-3,y),(2,y)]
        E += [(a,a+1) for a in range(1,n-3)]
        E += [(a,b) for a in range(1,n-3) for b in range(a+1,n-2) if rng.randrange(4)==0]
    elif kind==3:
        # h-only and x-only and y-only small directed cuts.
        n = rng.randrange(4,10)
        h,x,y = 0,n-2,n-1
        E = [(a,a+1) for a in range(n-2)]+[(n-3,n-1)]
        if rng.randrange(2):
            E += [(rng.randrange(n-2),rng.choice([x,y]))]
        if n>5 and rng.randrange(2):
            E += [(1,n-3)]
    elif kind==4:
        # Low terminal appendage behind a directed two-cut of the core.
        n = rng.randrange(5,10)
        h,x,y = 0,n-1,n-2
        j = rng.randrange(1,n-3)
        E = [(a,a+1) for a in range(n-2) for _ in range(2 if a==j else 3)]
        E += [(rng.randrange(j+1),x),(rng.randrange(j+1,n-1),x)]
        return n,E,h,x,y
    else:
        n = rng.randrange(3,9)
        h,x,y = rng.choices(range(n),k=3)
        E = [(a,rng.randrange(a+1,n)) for a in range(n-1)]
        E += [(a,b) for a in range(n-1) for b in range(a+1,n) if rng.randrange(5)==0]
    # Repair by duplicating edges while keeping all undirected
    # nontrivial cuts large enough. Thin to a copy-minimal assignment.
    pairs = sorted(set(E))
    mult = [E.count(e) for e in pairs]
    constraints = []
    for S,d,net in boundaries(n,pairs):
        H,X,Y = [member(S,v) for v in [h,x,y]]
        q = max(2,3+int(S.bit_count()>=2)-H-X-Y)
        if net==d:
            if not H:
                q = max(q,t-int(X or Y))
            elif X*Y:
                q = max(q,t)
        c = [l for l,(a,b) in enumerate(pairs) if member(S,a)!=member(S,b)]
        if not c:
            return None
        constraints.append((c,q))
    rng.shuffle(constraints)
    for c,q in constraints:
        for _ in range(q-sum(mult[l] for l in c)):
            mult[rng.choice(c)] += 1
    order = list(range(len(pairs)))
    rng.shuffle(order)
    for j in order:
        floor = min(sum(mult[l] for l in c)-q for c,q in constraints if j in c)
        mult[j] -= min(floor,mult[j]-1)
    return n,[e for j,e in enumerate(pairs) for _ in range(mult[j])],h,x,y


def trials(item):
    t,i = item
    k = t//4+1
    G = gen(t,i)
    if not G:
        return
    check = inspect(G,t)
    if check is None:
        return
    ideals,tags = check
    n,E,h,x,y = G
    patterns = set()
    for I,c in ideals:
        if len(c)<=3:
            patterns.add(tuple(member(I,v) for v in [h,x,y]))
    if len(patterns)==3:
        tags.add('three_types')
    if not any(z==(1,0,0) for z in patterns):
        tags.add('no_small_head')
    if 'mixed' not in tags and ('source' in tags or 'sink' in tags):
        if not any(a==h and b in [x,y] and sum(a in e for e in E)==2 and sum(b in e for e in E)==2 for a,b in E):
            for K,sets,M in cores(G):
                if any(d<=sum(member(S,v) for v in M) and not member(S,sets[0])
                       for S,d,_ in boundaries(*K[:2])):
                    tags.add('bad_M')
                if any(len(c)<=j-1+1 and j>1 for c,_,j,S in rows(K,k,sets)):
                    tags.add('core_short')
    if sat_split(G,ideals,k,False) is None:
        tags.add('old_split_fail')
    if sat_full(G,ideals,k) is None:
        tags.add('full_fail')
    col = sat_split(G,ideals,k,True)
    assert col is not None
    if construct_sat(G,ideals,k,col) is None:
        tags.add("fixed_split_gap")
    return t,i,sorted(tags),G


def main():
    report = {}
    failures = []
    with Pool(2) as pool:
        for t in (8,12):
            counts = Counter()
            seen = set()
            examples = {}
            for entry in pool.imap(trials,((t,i) for i in range(1800)),chunksize=12):
                if not entry:
                    continue
                _,i,tags,G = entry
                counts.update(tags)
                counts['accepted'] += 1
                seen.add(str(G))
                for tag in tags:
                    examples.setdefault(tag,i)
                if any(tag.endswith('fail') for tag in tags):
                    failures.append(entry)
            counts['labelled'] = len(seen)
            print(t,sorted(counts.items()))
            report[t] = dict(counts=counts,examples=examples)
    print("Failures",len(failures))
    with open('hunt.json','w') as f:
        json.dump(dict(tests=report,failures=failures),f,indent=1)
        f.write('\n')


if __name__=="__main__":
    main()
