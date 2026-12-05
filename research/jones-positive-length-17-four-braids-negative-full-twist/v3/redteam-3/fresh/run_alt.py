"""Independent scanner driver. Exit after a time slice; resume atomic per-job receipts."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import os
import subprocess
import sys
import time

n, k, cut, workers, seconds = map(int, sys.argv[1:6])
mode = sys.argv[6] if len(sys.argv) > 6 else 'packed'
assert mode in ('packed', 'scalar') and 1 <= workers <= 5 and os.nice(0) >= 10
root = Path(__file__).resolve().parents[2]
out = root / f'cache/redteam3-fresh/independent-{n}-{k}-{cut}-{mode}'
out.mkdir(parents=True, exist_ok=True)
exe = root / 'cache/redteam3-fresh/diagram-scan'

def active():
    return {'status: active', 'stage: 3'} <= set((root / 'PLAN.md').read_text().split('---')[1].splitlines())

end = time.monotonic() + seconds

def work(job):
    m, s, h = job
    key = (n, k, m, s, h, cut)
    path = out / f'm{m}-s{s:02}-h{h:02}.txt'
    if not path.exists():
        if not active() or time.monotonic() >= end:
            return None
        with subprocess.Popen([exe, *map(str, (n, k, m, s, h, cut)), *(['scalar'] if mode == 'scalar' else [])], stdout=subprocess.PIPE, text=True) as p:
            while True:
                try:
                    text = p.communicate(timeout=1)[0]
                    break
                except subprocess.TimeoutExpired:
                    if not active() or time.monotonic() >= end:
                        p.kill()
                        p.communicate()
                        return None
            assert p.returncode == 0, (job, p.returncode)
        line = tuple(map(int, text.split()))
        assert line[:6] == key and len(line) == 10 and 0 <= line[9] <= line[8] <= line[7] <= line[6]
        tmp = path.with_suffix('.tmp')
        tmp.write_text(text)
        tmp.replace(path)
    line = tuple(map(int, path.read_text().split()))
    assert line[:6] == key and len(line) == 10 and 0 <= line[9] <= line[8] <= line[7] <= line[6]
    return line[6:]

# Large leading-twist-zero classes tend to dominate; fill each class before moving on.
jobs = list(product((0, 1) if k else (0,), range(22, 0, -1), range(22, 0, -1)))
assert active()
a = defaultdict(lambda: [0]*5)
start = time.monotonic()
with ThreadPoolExecutor(workers) as pool:
    for (m,s,h), result in zip(jobs, pool.map(work, jobs)):
        if result is None:
            continue
        r = a[m,s]
        for i,x in enumerate(result): r[i]+=x
        r[4]+=1
        if r[4]==22 and r[0]:
            print('class', m, s, *r[:4], flush=True)
nt = tuple(map(sum, zip(*a.values()))) if a else (0,0,0,0,0)
print('PASS' if nt[4]==len(jobs) else 'PARTIAL', n,k,cut,mode, *nt, f'{time.monotonic()-start:.2f}s', flush=True)
