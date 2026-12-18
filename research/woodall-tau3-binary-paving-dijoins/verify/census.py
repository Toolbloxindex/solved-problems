"""Regenerate each exhaustive certificate and check the exact tables."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile


def run():
    with tempfile.TemporaryDirectory() as folder:
        solver=str(Path(folder).resolve().joinpath('census'))
        subprocess.run(['g++','-std=c++17','-O3','-march=native','-Wall','-Wextra',
                        'census.cpp','-o',solver],check=True)
        def one(case):
            out=subprocess.check_output([solver,*case],text=True)
            assert out==Path(f'run{case}.log').read_text()
            rows=[list(map(int,t.split())) for t in out.splitlines()[2:]]
            assert all(len(t)==7 and t[-1]==0 for t in rows)
            return out+'Weight masks checked '+str(sum(t[-2] for t in rows))+'\n'
        with ThreadPoolExecutor(max_workers=3) as pool:
            for summary in pool.map(one,['34','35','36','44','45','54']):
                print(summary,end='',flush=True)


if __name__=='__main__':
    run()
