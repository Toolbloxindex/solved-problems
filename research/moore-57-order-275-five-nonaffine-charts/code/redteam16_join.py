#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare exact leaves; check doubled chart and reject all restored moment branches."""
import itertools as it
import json
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
P = range(5)
FIELD = set(range(11))
MU = (3, 4, 5, 9)

def read(paths, offset):
    out = {}
    for path in paths:
        for line in (ROOT/path).read_text().splitlines():
            tag, mu, *rest = line.split()
            if tag != 'solution':
                continue
            words = list(map(int, rest[offset:]))
            profile = tuple(tuple(words[i:i+4]) for i in range(0, 16, 4))
            b = 16
            opts = []
            for _ in range(4):
                n = words[b]; b += 1
                options = frozenset(tuple(words[b+i:b+i+5]) for i in range(0, 5*n, 5))
                assert len(options) == n
                opts.append(options)
                b += n*5
            assert b == len(words) and (int(mu), profile) not in out
            out[int(mu), profile] = tuple(opts)
    return out

def doubles(mu):
    covers = defaultdict(list)
    for b0 in it.product(FIELD, repeat=4):
        b = (0,) + b0
        residue = tuple(frozenset(pow(mu,-s,11)*(b[(s+h)%5]-b[s])%11 for s in P) for h in (1,2))
        if any(len(r) != 5 or 0 in r for r in residue):
            continue
        beta = 9*sum(pow(mu,-s,11)*b[s] for s in P)%11
        covers[residue].append(beta)
    cnt = 0
    for (a,b), betas in covers.items():
        others = covers.get((frozenset(FIELD-{0}-a),frozenset(FIELD-{0}-b)), [])
        for x,y in it.product(betas, others):
            assert x == y == 0
            cnt += 1
    return cnt

def placements():
    matrices = {}
    for n,line in enumerate((ROOT/'data/stage13/all-0.txt').read_text().splitlines(),1):
        match, vk, *cv = line.split()
        assert match == '0' and len(vk) == 40 and len(cv) == 100
        v,c = tuple(map(int,vk)),tuple(map(int,cv))
        matrices[n] = (tuple(v[i:i+10] for i in range(0,40,10)), tuple(c[i:i+10] for i in range(0,100,10)))
    cases = set()
    for line in (ROOT/'data/stage15/cases.jsonl').read_text().splitlines():
        n, i, d, a, w, s, extra = json.loads(line)
        assert not d and not extra and set(a+w+s) == set(range(10))
        v,c = matrices[n]
        assert all(not row[j] for row in v for j in w)
        assert all(c[j][l]==5 for j in w for l in a+s)
        t=a+s
        cases.add((n,tuple(i),tuple(t),tuple(w)))
    assert len(cases)==2936 and len({n for n,*_ in cases})==28
    return [(i,t,w,*matrices[n]) for n,i,t,w in sorted(cases)]

def squares():
    Q={q*q%11 for q in FIELD-{0}}
    results = defaultdict(set)
    injective = defaultdict(set)
    for e,B,u in it.product((2,3,4),FIELD-{0},FIELD):
        ep=[(q*u+B*pow(q,1-e,11))%11 for q in Q]
        if 0 not in ep:
            r=(B in Q,not u)
            results[r].add(sum(x in Q for x in ep))
            if len(set(ep))==5:
                injective[r].add(sum(x in Q for x in ep))
    assert results == {(True,True):{5},(True,False):{2},(False,True):{0},(False,False):{3}}
    assert injective == {(True,True):{5},(False,True):{0}}
    return Q

def audit(mu, data, cases):
    rho=(1+pow(mu,2,11)+pow(mu,-2,11))%11
    Q=squares()
    counts=Counter()
    hist=Counter()
    for (m,p),sets in data.items():
        if m!=mu: continue
        typ=sum(sum(bool(t) for t in b[1:])>1 for b in p)
        hist[typ]+=1
        # Test all restored shifts independently, using the doubled-row constraint first.
        for options in it.product(*(set((x[0],x[1]) for x in t) for t in sets)):
            counts[typ,'normalized']+=1
            for shift in FIELD:
                first=[(t+shift)%11 for t in [b[0] for b in p]+[s[1] for s in options]]
                if sum(first)%11: continue
                anchors={d:(x[0]+shift)%11 for d,x in enumerate(options,1)}
                for idx,t,w,v,c in cases:
                    k=[anchors[d] for d in idx]
                    beta=[0]*10
                    for j,b in zip(t,first,strict=True): beta[j]=b
                    if any(((2+rho)*x+5*sum(a*b for a,b in zip(row,beta,strict=True)))%11 for x,row in zip(k,v,strict=True)):
                        continue
                    counts[typ,'stabilized']+=1
                    if any((rho*beta[j]+sum(c[j][b]*beta[b] for b in t)+sum(k0*row[j] for k0,row in zip(k,v,strict=True)))%11 for j in t+w):
                        continue
                    counts[typ,'both']+=1
                    assert typ==0 and not any(beta+k)
                    assert all(sum(bool(x) for x in b[1:])==1 for b in p)
                    signs=tuple(next(x for x in b[1:] if x) in Q for b in p)
                    # Deliberately allow all 16 singleton sign vectors (even if unavailable).
                    for tail in it.product((False,True),repeat=4):
                        assert any(sum(row[j] for j,sign in zip(t,signs+tail,strict=True) if sign)%3!=2 for row in v)
                    counts[typ,'square excludes']+=1
    assert hist == {0:4,4:28}
    print(mu, 'doubled', doubles(mu), 'profiles', sorted(hist.items()))
    assert not counts[4,'both'] and counts[0,'square excludes']==counts[0,'both']
    for typ in (0,4):
        print(' ',typ, *(counts[typ,n] for n in ('normalized','stabilized','both','square excludes')))

ours = read([f'data/redteam16/independent-{mu}.txt' for mu in MU],0)
theirs = read([f'data/stage16/leaf-{name}.txt' for name in ('zero','one','two','three','four')],1)
assert len(ours)==128 and ours==theirs
print('Exact equality of 128 cubic spectra and all accompanying singleton/anchor options.')
case = placements()
for m in MU:
    audit(m,ours,case)
