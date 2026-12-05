"""Stage 3 trace/degree controls and scalar-versus-AVX2 regression."""
import subprocess, sys, re
from collections import Counter
from itertools import product
from stage3_witness import planar
from stage2_trace import verify_trace
from stage3_counts import shards


def half_twist(d):
    """Multiply normalized link-state generators over Z[r]."""
    x=[[{0:1} if i==j else {} for j in range(d)] for i in range(d)]
    for c in '123121':
        h=(int(c=='2') if d==2 else int(c)-1)
        y=[[p.copy() for p in row] for row in x]
        for i in range(d):
            y[i][h]={k+2:-v for k,v in x[i][h].items()}
            for j in range(d):
                if abs(h-j)==1:
                    a=Counter(x[i][j]); a.update({k+1:v for k,v in x[i][h].items()})
                    y[i][j]={k:v for k,v in a.items() if v}
        x=y
    return x


def run(exe):
    verify_trace()
    for d,deg in [(2,12),(3,8)]:
        M=half_twist(d)
        print(f'd={d} normalized half twist: {M}')
        for i,j in product(range(d),repeat=2):
            C=Counter()
            for h in range(d):
                for a,c in M[i][h].items():
                    for b,v in M[h][j].items(): C[a+b]+=c*v
            assert {k:v for k,v in C.items() if v}==({deg:1} if i==j else {})
    w=[''.join(x) for n in range(5) for x in product('123abc',repeat=n)]
    exact=[planar(s) for s in w]
    for a in (2,3,5,7):
        res=subprocess.check_output([exe,'eval',str(a)],input='\n'.join(w)+'\n',text=True).splitlines()
        assert len(res)==len(w)
        for s,r,p in zip(w,res,exact):
            assert tuple(map(int,r.split()))==tuple(sum(c*pow(a,i,m) for i,c in p.items())%m for m in (8191,1000000007)),(a,s,r)
    print('Exact planar Laurent controls: 1555 signed words times four choices of A in two fields.')
    for side in range(2):
        for n,k,split in [(3,0,1),(17,1,8),(15,1,8)]:
            all_hits=0
            for f,(expected,knots) in shards(n,split,side).items():
                command=[exe,*map(str,(n,k,split,f,side))]
                simd=subprocess.check_output(command,text=True)
                scalar=subprocess.check_output(command+['scalar'],text=True)
                assert simd==scalar
                assert (expected,knots)==tuple(map(int,re.search(r' forms=(\d+) knots=(\d+)',simd).groups()))
                for line in simd.splitlines()[:-1]:
                    b=line.removeprefix('hit ')
                    V=planar(b+'abacba'*(2*k))
                    for a,m in zip((3,2) if side==0 else (5,7),(8191,1000000007)):
                        assert sum(c*pow(a,i,m) for i,c in V.items())%m==1
                    all_hits+=1
            print(f'side {side}, n={n}, k={k}: all 23 scalar/vector receipts identical; exact planar double-hit rechecks={all_hits}')

if __name__=='__main__':run(sys.argv[1])
