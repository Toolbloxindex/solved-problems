"""Local bounded runner. Workers inherit nice level and terminate on a stop or deadline."""
import json, os, re, signal, subprocess, sys, time
from pathlib import Path
from stage3_counts import shards

ROOT=Path(__file__).resolve().parent.parent

def check_plan():
    h=(ROOT/'PLAN.md').read_text().split('---')[1]
    return re.search(r'^status:\s*active\s*$',h,re.M) and re.search(r'^stage:\s*3\s*$',h,re.M)

def main():
    n,k,split,side,workers,deadline=map(int,sys.argv[1:7]); exe=sys.argv[7]
    out=ROOT/sys.argv[8]; out.mkdir(parents=True,exist_ok=True)
    assert 1<=workers<=5 and check_plan() and os.nice(0)>=10
    expected=shards(n,split,side)
    pending=[]
    def valid(f,fp):
        outtext=fp.read_text().splitlines()
        assert outtext
        line=outtext[-1]
        pat=fr'join n={n} k={k} split={split} f={f} side={side} Ap={3 if not side else 5} Aq={2 if not side else 7} forms=(\d+) knots=(\d+) hitP=(\d+) hitPQ=(\d+)'
        m=re.fullmatch(pat,line)
        assert m, (fp,line)
        a,b,c,d=map(int,m.groups())
        assert (a,b)==expected[f] and 0<=d<=c<=b
        assert len(outtext)-1==d and all(re.fullmatch(fr'hit [123]{{{n}}}',x) for x in outtext[:-1])
    def log(text):
        print(time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),text,flush=True)
    def stop(*_):
        raise InterruptedError('signal')
    for s in (signal.SIGTERM,signal.SIGINT,signal.SIGHUP): signal.signal(s,stop)
    for f in sorted(expected,key=lambda f:expected[f][1],reverse=True):
        dest=out/f'{side}-{f:02}.txt'
        if dest.exists(): valid(f,dest)
        else: pending.append((f,dest))
    running={}
    try:
        while pending or running:
            if not check_plan() or time.time()>=deadline:
                raise InterruptedError('campaign status or deadline')
            for f,(proc,fp,start,tmp,dest) in list(running.items()):
                rc=proc.poll()
                if rc is not None:
                    fp.close()
                    if rc!=0: raise RuntimeError(f'{f} returned {rc}')
                    valid(f,tmp)
                    tmp.replace(dest)
                    log(f'done side={side} f={f} elapsed={time.monotonic()-start:.2f}: '+dest.read_text().splitlines()[-1])
                    del running[f]
            while pending and len(running)<workers:
                f,dest=pending.pop(0)
                tmp=dest.with_suffix('.tmp')
                fp=tmp.open('w')
                proc=subprocess.Popen([exe,*map(str,(n,k,split,f,side))],cwd=ROOT,stdout=fp)
                running[f]=proc,fp,time.monotonic(),tmp,dest
                log(f'start side={side} f={f} pid={proc.pid} expected_knots={expected[f][1]}')
            if running: time.sleep(3)
        log('PASS: 23 completed and validated shard receipts for side '+str(side))
    finally:
        for proc,*_ in running.values():
            if proc.poll() is None: proc.terminate()
        for proc,fp,*_ in running.values():
            try: proc.wait(timeout=3)
            except subprocess.TimeoutExpired: proc.kill();proc.wait()
            fp.close()

if __name__=='__main__':main()
