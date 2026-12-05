#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""All Stage 13 indexed C, independent Hall-style inventory join for diagonal tuples.
Output format one line (m, source line, profile, key, 100 C entries, 30 a,b,c entries).
"""
import argparse
from collections import defaultdict
from functools import cache
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data/stage13'
TYPE_INDEX = {'none': 0, 'central1': 1, 'central2': 2, 'order11': 3, 'order55-1': 4, 'order55-2': 5}


def run(c, key, tables, profile, swap, marginal):
    dom=[]
    for j in range(10):
        local=[]
        for h,A in enumerate(tables):
            if h in (1,2):
                p = (h-1)^swap
                if int(key[10*p+j]) or int(key[10*(p+2)+j]): continue
            d=2*bool(h)
            for x in A:
                b=x[0]+x[1]; t=x[2]+x[3]
                if d+2*(b+t)==c[j][j] and (d,b,t) in marginal[j]: local.append((h,x,(d,b,t)))
        dom.append(local)
    order=sorted(range(10),key=lambda j:len(dom[j]))
    @cache
    def go(i,left,budget):
        if i==10:
            return {()} if not any(budget) and not any(left) else set()
        ans=set()
        for h,x,d in dom[order[i]]:
            if not left[h] or any(a>b for a,b in zip(x,budget)): continue
            for rest in go(i+1,tuple(a-(h==j) for j,a in enumerate(left)),tuple(b-a for a,b in zip(x,budget))):
                ans.add((d,*rest))
        return ans
    r=go(0,(3,1,1,1,2,2),(4,0,4,0) if profile==0 else (1,3,1,3))
    sort=sorted(range(10),key=lambda i:order[i])
    return {tuple(d[i] for i in sort) for d in r}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--include-rank-failures',action='store_true')
    args=parser.parse_args()
    from stage10_verify import PIN
    tabs=defaultdict(lambda:[[] for _ in range(6)])
    for l in (DATA/'cayley.jsonl').read_text().splitlines():
        d=json.loads(l)
        tabs[d['mu'],d['profile']][TYPE_INDEX[d['type']]]=[tuple(b) for b,n in d['shapes'] if n]
    for m in range(3):
        rows=[json.loads(l) for l in (DATA/f'audit-{m}.jsonl').read_text().splitlines()]
        for i,line in enumerate((DATA/f'all-{m}.txt').read_text().splitlines()):
            mt,key,*flat=line.split(); flat=list(map(int,flat))
            assert int(mt)==m and len(flat)==100 and rows[i]['line']==i+1 and rows[i]['key']==key
            if rows[i]['rank']>4 and not args.include_rank_failures: continue
            c=[flat[10*j:10*j+10] for j in range(10)]
            v=[tuple(int(key[10*k+j]) for k in range(4)) for j in range(10)]
            marginal=PIN['diag_choices'](c,v)
            for p in range(2):
                seen=set()
                for (mu,q),ts in tabs.items():
                    if p==q:
                        for swap in range(2): seen.update(run(c,key,ts,p,swap,marginal))
                if any(o['profile']==p for o in rows[i]['options']): assert seen
                for d in sorted(seen):
                    print(m,i+1,p,key,*flat,*(x for t in d for x in t))

if __name__=='__main__': main()
