"""Bounded replay driver for the positive-conjugacy cover."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import re
import subprocess
import time
import os
from itertools import product
from stage3_run import ROOT, check_plan

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int); p.add_argument('k',type=int)
    p.add_argument('split',type=int); p.add_argument('side',type=int,choices=(0,1))
    p.add_argument('workers',type=int,choices=range(1,6)); p.add_argument('seconds',type=int)
    p.add_argument('exe'); p.add_argument('out'); p.add_argument('--scalar',action='store_true')
    p.add_argument('--first',nargs=2,type=int,help='one leading-twist/head class only')
    args=p.parse_args(); n,k,side,split=args.n,args.k,args.side,args.split
    assert check_plan() and os.nice(0)>=10
    end=time.monotonic()+args.seconds
    out=ROOT/args.out; out.mkdir(parents=True,exist_ok=True)
    lines=subprocess.check_output(['python3',str(ROOT/'code/stage3_prune_count.py'),str(n),str(side)],text=True).splitlines()
    expected={(x[0],x[1]):tuple(x[2:]) for x in (list(map(int,l.split())) for l in lines[:-1])}
    if args.first:
        expected={tuple(args.first):expected[tuple(args.first)]}
    sizes=sorted(expected,key=lambda x:expected[x][1],reverse=True)
    tasks=[(m,h,f) for (m,h),f in product(sizes,range(1,23))]
    residues={0:(3,2),1:(5,7)}
    ap,aq=residues[side]
    def check(job,dest):
        m,h,f=job
        lines=dest.read_text().splitlines()
        assert lines
        pat=fr'join n={n} k={k} split={split} f={f} side={side} Ap={ap} Aq={aq} m={m} head={h} forms=(\d+) knots=(\d+) hitP=(\d+) hitPQ=(\d+)'
        match=re.fullmatch(pat,lines[-1]); assert match,(dest,lines)
        a,b,c,d=map(int,match.groups()); assert 0<=d<=c<=b<=a and len(lines)==d+1
        assert all(re.fullmatch(fr'hit [123]{{{n}}}',line) for line in lines[:-1])
        return a,b,c,d
    def task(job):
        if time.monotonic()>=end or not check_plan(): raise InterruptedError('stop/deadline')
        m,h,f=job
        dest=out/f'{side}-{m}-{h:02}-{f:02}.txt'
        if not dest.exists():
            tmp=dest.with_suffix('.tmp')
            with tmp.open('w') as fp:
                run=subprocess.Popen([args.exe,*map(str,(n,k,split,f,side,m,h)),*(['scalar'] if args.scalar else [])],cwd=ROOT,stdout=fp)
                try:
                    while True:
                        try:
                            code=run.wait(timeout=2); break
                        except subprocess.TimeoutExpired:
                            if time.monotonic()>=end or not check_plan(): raise InterruptedError('stop/deadline')
                    assert code==0,(job,code)
                finally:
                    if run.poll() is None: run.terminate(); run.wait(timeout=3)
            check(job,tmp)
            tmp.replace(dest)
        return job, check(job,dest)
    results={c:[0,0,0,0,0] for c in sizes}
    print('START',n,k,split,side,'classes',len(sizes),'shards',len(tasks),flush=True)
    start=time.monotonic()
    with ThreadPoolExecutor(args.workers) as pool:
        futures=[pool.submit(task,job) for job in tasks]
        try:
            for fut in as_completed(futures):
                (m,h,f),row=fut.result()
                o=results[m,h]
                for i,v in enumerate(row): o[i]+=v
                o[4]+=1
                if o[4]==22:
                    assert tuple(o[:2])==expected[m,h],(m,h,o,expected[m,h])
                    print(f'class side={side} m={m} head={h} forms={o[0]} knots={o[1]} hitP={o[2]} hitPQ={o[3]} dt={time.monotonic()-start:.2f}',flush=True)
        except BaseException:
            for fut in futures: fut.cancel()
            raise
    a,b,c,d,_=map(sum,zip(*results.values()))
    print(f'PASS side={side} forms={a} knots={b} hitP={c} hitPQ={d} dt={time.monotonic()-start:.2f}',flush=True)

if __name__=='__main__':main()
