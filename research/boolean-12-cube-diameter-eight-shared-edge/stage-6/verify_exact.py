#!/usr/bin/env python3
"""Independent semantic replay and direct RUP emission for exact wing orbits."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from verify import check,d,word,sup,supports,bkey


def run(folder,out):
    with (folder/'orbit-covers.jsonl').open() as f: config,*rows=map(json.loads,f)
    m=config['m'];check(0<=m<35,'threshold')
    dom8=frozenset(range(8));tail=frozenset(range(8,12))
    wings=sorted((A for A in map(frozenset,combinations(dom8,4)) if word(A)<128),key=word)
    check(len(wings)==35,'wing count');wind={A:i for i,A in enumerate(wings)}
    prof={}
    for A in supports(list(range(12))):
        if max(len(A),d(A,dom8))>8:continue
        B=frozenset(j for j,U in enumerate(wings) if any(d(A,tail|V)>8 for V in (U,dom8-U)))
        if len(B)<=m:prof[A]=B
    pr=sorted(set(prof.values()),key=bkey)
    select=35;ids={};clauses=[]
    for B in pr:
        z=sorted(j+1 for j in B)
        if len(z)==1:ids[B]=z[0];continue
        select+=1;ids[B]=select
        clauses.extend([[-select,j] for j in z]+[[select,*(-j for j in z)]])
    first=select+1
    maps={};pals=[];records={};use=Counter()
    for r in rows:
        j=r['p']
        if 'rep' not in r:
            check(j==len(pals),'palette order')
            cs=[[] for _ in range(13)]
            if 'centers' in r:
                c=r['centers'];check(len(c)==13 and len(set(c))==13 and all(0<=x<4096 and len(sup(x))%2 for x in c),'cap centers')
                c=list(map(sup,c))
                for x in prof:
                    for h,cx in enumerate(c):
                        if d(x,cx)<=3:cs[h].append(x);break
            else:
                check(len({x for x,c in r['colors']})==len(r['colors']),'duplicate colored point')
                for x,c in r['colors']:
                    check(0<=x<4096 and 0<=c<13 and sup(x) in prof,'explicit palette domain')
                    cs[c].append(sup(x))
            check(all(d(u,v)!=8 for P in cs for u,v in combinations(P,2)),'improper palette')
            cover={x for cc in cs for x in cc};holes={B for x,B in prof.items() if x not in cover}
            check(frozenset() not in holes,'uncolored core point')
            pals.append(holes)
            print('palette',j, 'caps' if 'centers' in r else 'explicit','covers',len(cover),'hole profiles',len(holes),flush=True)
            continue
        M=r['rep'];N=r['orbit_size'];p=tuple(r['map'])
        check(0<=j<len(pals) and 0<=M<2**35 and M.bit_count()==m and M not in records,'record')
        check(len(p)==8 and set(p)==dom8,'permutation')
        Mset=frozenset(b for b in range(35) if M>>b&1)
        if p not in maps:
            row=[]
            for U in wings:
                V=frozenset(p[i] for i in U);V=V if word(V)<128 else dom8-V;row.append(wind[V])
            maps[p]=row
        w=maps[p];holes={frozenset(w[i] for i in B) for B in pals[j]}
        check(holes.issubset(ids) and all(not B.issubset(Mset) for B in holes),'cover does not fit orbit')
        records[M]=(N,[ids[B] for B in sorted(holes,key=bkey)]);use[j]+=1
    p=sorted(records);out.mkdir(parents=True,exist_ok=True)
    (out/'orbit-check.in').write_text(f'{m} {len(records)}\n'+''.join(f'{M} {records[M][0]}\n' for M in p))
    proved=[]
    for M in p:
        select+=1
        clauses.extend([[-select,i+1 if M>>i&1 else -i-1] for i in range(35)])
        clauses.append(records[M][1]);proved.append(f'-{select} 0\n')
    clauses.append(list(range(first,select+1)))
    cnf=f'p cnf {select} {len(clauses)}\n'+''.join((' '.join(map(str,R))+' ' if R else '')+'0\n' for R in clauses)
    check((folder/'orbit-coverage.cnf').read_text()==cnf,'CNF mismatch')
    (out/'orbit-coverage.rup').write_text(''.join(proved)+'0\n')
    base=sum(any(all(M&b!=b for b in profs) for profs in [list(map(bkey,P)) for P in pals]) for M in p)
    print(f'semantic replay: {len(prof)} points, {len(pr)} profiles, {len(pals)} palettes, {len(maps)} maps, {len(p)} orbit covers, {select} variables, {len(clauses)} clauses; {len(proved)+1} RUP additions')
    print('coverage with identical final bank and all maps vs identity only:',len(p),base)
    print('used representatives by palette:',sorted(use.items()))

if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('folder',type=Path);q.add_argument('out',type=Path);a=q.parse_args();run(a.folder,a.out)
