#!/usr/bin/env python3
"""Independent support-set/checking implementation; no generators or solver imported."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def check(cond, msg):
    if not cond: raise ValueError(msg)


def supports(vals):
    for k in range(0,len(vals)+1,2):
        yield from map(frozenset,combinations(vals,k))


def word(A): return sum(2**i for i in A)
def sup(w): return frozenset(i for i in range(12) if w//(2**i)%2)
def d(A,B): return len(A)+len(B)-2*len(A&B)
def bkey(B): return sum(2**j for j in B)


def verify(folder, direct=False):
    with (folder/'covers.jsonl').open() as f: head,*rows=map(json.loads,f)
    m=head['m']; check(0<=m<35,'threshold')
    coords=frozenset(range(12));edge=frozenset(range(8));tail=coords-edge
    # Because all pairwise distances in a K4 equal 8, both third and
    # fourth support are the entire tail plus complementary 4-subsets.
    wings=[]
    for u in map(frozenset,combinations(sorted(edge),4)):
        v=edge-u
        if word(u)<word(v): wings.append((tail|u,tail|v))
    wings.sort(key=lambda P:word(P[0])); wi={P:i for i,P in enumerate(wings)}
    check(len(wings)==35,'wing count')
    trim=sorted((s for s in supports(sorted(coords)) if max(len(s),d(s,edge))<=8),key=word)
    bs={s:frozenset(j for j,(u,v) in enumerate(wings) if max(d(s,u),d(s,v))>8) for s in trim}
    print('wing incidence degrees:',sorted(Counter(map(len,bs.values())).items()),flush=True)
    dom={s:b for s,b in bs.items() if len(b)<=m};profiles=sorted(set(dom.values()),key=bkey)
    # Rebuild the DIMACS byte for byte, checking each transformation comes
    # from a true coordinate permutation fixing the normalized edge.
    clauses=[]; ids={}; variables=35
    for P in profiles:
        v=sorted(j+1 for j in P)
        if len(v)==1: ids[P]=v[0];continue
        variables+=1; ids[P]=variables
        for z in v:clauses.append([-variables,z])
        clauses.append([variables,*(-z for z in v)])
    S={};
    for i in range(1,36):
        for j in range(1,min(i,m+1)+1):
            variables+=1; S[i,j]=variables
            if (i-1,j) in S: clauses.append([-S[i-1,j],variables])
            if j==1: clauses.append([-i,variables])
            else: clauses.append([-i,-S[i-1,j-1],variables])
    clauses += [[-S[35,m+1]],[-1]]
    base=len(clauses); pals=[]; perms={}; clauses_seen=set(); proofs=[]
    for row in rows:
        j=row['p']
        if 'centers' in row:
            check(j==len(pals),'palette index')
            c=row['centers'];check(len(c)==13 and len(set(c))==13 and all(0<=x<4096 and len(sup(x))%2==1 for x in c),'centers')
            c=list(map(sup,c)); groups=[[] for _ in c]; holes=set()
            for A,B in dom.items():
                for t,z in enumerate(c):
                    if d(A,z)<=3: groups[t].append(A);break
                else: holes.add(B)
            check(frozenset() not in holes,'a cap palette used as a cut must cover the wing core')
            check(all(d(X,Y)<=6 for g in groups for X,Y in combinations(g,2)),'proper coloring')
            pals.append(holes)
            print('palette',j,'color classes',list(map(len,groups)),'hole profiles',len(holes),flush=True)
            continue
        check(0<=j<len(pals),'reference')
        for p in map(tuple,row['maps']):
            check(len(p)==8 and set(p)==edge,'bad permutation')
            if p not in perms:
                ww=[]
                for A,B in wings:
                    parts=[tail|frozenset(p[i] for i in Q&edge) for Q in (A,B)]
                    ww.append(wi[tuple(sorted(parts,key=word))])
                perms[p]=ww
            w=perms[p]
            image=[frozenset(w[i] for i in b) for b in pals[j]]
            cc=sorted(ids[b] for b in image); key=tuple(cc)
            check(key not in clauses_seen,'duplicate clause');clauses_seen.add(key)
            clauses.append(cc); proofs.append([bkey(b) for b in image])
    out=f'p cnf {variables} {len(clauses)}\n'+''.join(' '.join(map(str,c))+(' ' if c else '')+'0\n' for c in clauses)
    check((folder/'coverage.cnf').read_text()==out,'reconstructed CNF differs from archive')
    print('semantic CNF replay:',len(dom),'points',len(profiles),'profiles',variables,'vars',base,'base clauses',len(clauses)-base,'cover clauses',flush=True)
    if direct:
        check(m<=5,'direct replay limited to at most five absent wings')
        # Every smaller missing set extends to exactly m without omitting
        # wing #0. Availability (a blocker profile subset) is monotone.
        options=set(sum(1<<i for i in js) for js in combinations(range(1,35),m))
        total=len(options)
        for profiles in proofs:
            options={M for M in options if any(M&B==B for B in profiles)}
        check(not options, f'coverage missing on {len(options)} exact-m patterns')
        print('direct Boolean replay:',total,'patterns of size',m,'covered; smaller follow by monotonicity',flush=True)

if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('folder',type=Path);q.add_argument('--direct',action='store_true');a=q.parse_args();verify(a.folder,a.direct)
