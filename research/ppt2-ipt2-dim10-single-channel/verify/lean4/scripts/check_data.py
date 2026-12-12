"""Optional, read-only cross-check against the external construction.

Run with Python 3.11 or later and the directory containing verify_quantum_ppt.py.
The Lean build has no dependency on this script or the external reference.
"""
import contextlib
import io
import sys
from pathlib import Path
from math import comb, gcd

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
if len(sys.argv) != 2:
    raise SystemExit("Pass the directory containing verify_quantum_ppt.py")
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from verify_quantum_ppt import (
    DEN, OUT, POINTS, SYM, T, WGT, TOP, BOT, RIGHT, LEFT, FRACTION, CUBE_EXP,
    add, choi, compose, complete_product, eye, flatten, gram,
    integers, kron, lcm, marginal, masked_triples, matched_matrices, mul,
    pair, scale, sectors, seed, trace_completion, transpose, witness_core,
)

folder = Path(__file__).resolve().parents[1] / "PPT2Dim10"


@contextlib.contextmanager
def output(name, imports="Tests"):
    with io.StringIO() as stream:
        with contextlib.redirect_stdout(stream):
            for i in imports.split():
                print("import PPT2Dim10." + i)
            if name != "SpecNum":
                print()
            print("namespace QCh\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192\n")
            yield
            print("end QCh")
        expected = stream.getvalue()
    actual = (folder / (name + ".lean")).read_text(encoding="utf-8")
    if actual != expected:
        raise ValueError(f"{name}.lean differs from regenerated data")
    print(f"PASS  {name}.lean agrees byte for byte")


def rows(a,w):
    return [sum((x+(1<<(w-1)))<<(j*w) for j,x in enumerate(r)) for r in a]
def table(name,a):
    w=max(abs(x).bit_length() for x in flatten(a))+1
    print(f'def {name}Row : ℕ → ℕ')
    for i,x in enumerate(rows(a,w)):
        print(f'  | {i} => 0x{x:x}')
    print(f'  | _ => 0\n\ndef {name} : Tab := fun i => pack {w} ({name}Row i)\n')
def const(name,x):
    print(f'def {name} : ℤ := {x}\n')
def check(name,expr):
    print(f'theorem {name} : ({expr}) = true := by decide +kernel\n')

ks,xi,yi = matched_matrices(*pair()[:2])
c=seed(ks)
l,b,kappa,eta=trace_completion(c)
nu=eta//DEN
res=[[l[10*i+3][10*j+3]-nu*c[10*i+3][10*j+3] for j in range(10)] for i in range(10)]
z=[[x[i]*x[j] for i,j in SYM] for x in POINTS]
r,_=integers(transpose(xi))
s,_=integers([[x*T**e for e,x in zip(OUT,row)] for row in yi])

def channel_data():
    with output('Data'):
        table('baseK',[flatten(transpose(x)) for x in ks])
        table('H',choi(ks))
        table('wt',transpose(WGT))
        table('B',b)
        table('defect',res)
        const('kap',kappa)
        const('nu',nu)
        const('eta',eta)
        table('Z',z)
        table('R',r)
        table('S',s)
        print('''
def T : ℤ := 2^256

def seed : Four := fun i j a b =>
  let p := (wt i a + wt j b).toNat
  let q := (wt i b + wt j a).toNat
  (if p < q then toFour H i j b a else toFour H i j a b) * T^(9-max p q) +
    if i == j && a == b then 2^24 * T^(8-p) else 0

def L : Four := fun i j a b => nu * seed i j a b +
  if a == 3 && b == 3 then defect i j else 0

def square := compose L L
def cube := compose square L

def diff : Four := fun i j a b =>
  T^(wt i a).toNat * seed i j a b * T^(wt j b).toNat - T^9 * toFour H i j a b

def radius : ℤ := 2^24 * T^8

def domTest (i j a b : ℕ) :=
  if i == j && a == b then diff i j a b == radius
  else decide (100 * (↑(diff i j a b).natAbs : ℤ) < radius)

def triTest (i j : ℕ) :=
  if j < i then B i j == 0 else if j == i then decide (0 < B i i) else true

def ptTest (i j a b : ℕ) :=
  (L i j a b == L j i a b) && (L i j a b == L i j b a)

def tensorRows (x y : Tab) : Tab :=
  fun k v => x k (v/10) * y k (v%10)

def pulled : Four := fun i j a b =>
  (total 16 fun k => mulZ Z R k i * mulZ Z R k j * (mulZ Z S k a * mulZ Z S k b)) +
  2^640 * kronZ (gramZ 3 R) (gramZ 3 S) i j a b -
  2^520 * kronZ (gramZ 10 R) (gramZ 10 S) i j a b

def subtotal (i : ℕ) := total 10 fun j => total 10 fun a => total 10 fun b =>
  pulled i j a b * square j i b a
''')
    with output('SeedChecks','Data'):
        check('triB','every 10 fun i => every 10 (triTest i)')
        check('posConstants','decide (0 < nu ∧ 0 < kap ∧ 0 < eta ∧ 0 < radius)')
        check('defectPSD','isPSD defect')
        check('balance','eqT 10 10 (trZ L (gramZ 10 B)) (fun i j => kap * gramZ 10 B i j)')
        check('partialTests','check4 ptTest')
        check('dominance','check4 domTest')
        for i in range(10):
            check(f'hCheck{i}',f'every 10 fun a => every 100 fun v => H (10*{i}+a) v == gramZ 15 baseK (10*{i}+a) v')
        print('theorem hCheck : every 10 (fun i => every 10 fun a => every 100 fun v =>\n    H (10*i+a) v == gramZ 15 baseK (10*i+a) v) = true := by')
        proof = "rfl"
        for i in range(10):
            proof = f"Bool.and_eq_true_iff.mpr ⟨hCheck{i}, {proof}⟩"
        print(f"  exact {proof}\n")


def witness_data():
    sq=compose(l,l)
    w,wd=witness_core()
    f=kron(r,s)
    u=mul(transpose(f),mul(w,f))
    vals=[sum(u[10*i+a][v]*sq[v][10*i+a] for a in range(10) for v in range(100)) for i in range(10)]
    if sum(vals) >= 0:
        raise ValueError("witness sign")
    with output('ScoreOptim','PackedProducts'):
        table('zr',mul(z,r))
        table('zs',mul(z,s))
        check('zrTest','eqT 16 10 zr (mulZ Z R)')
        check('zsTest','eqT 16 10 zs (mulZ Z S)')
        print('''
def pulledFast : Four := fun i j a b =>
  (total 16 fun k => zr k i * zr k j * (zs k a * zs k b)) +
  2^640 * kronZ (gramZ 3 R) (gramZ 3 S) i j a b -
  2^520 * kronZ (gramZ 10 R) (gramZ 10 S) i j a b

noncomputable def subFast (i : ℕ) := total 10 fun j => total 10 fun a => total 10 fun b =>
  pulledFast i j a b * unSuper ss j i b a
''')
        print('def scoreRow : ℕ → ℤ')
        for i,x in enumerate(vals): print(f'  | {i} => {x}')
        print('  | _ => 0\n')
        check('scoreNeg','decide (total 10 scoreRow < 0)')
        for i in range(10):
            check(f'score{i}',f'subFast {i} == scoreRow {i}')
        print()

def norm(r):
    a=next(x for x in r if x)
    return tuple(x//(gcd(*r)*(1 if a>0 else -1)) for x in r)
def outer(x):
    return [[a*b for b in x] for a in x]
def group(a):
    x=norm(next(r for r in a if any(r)))
    j=next(j for j,v in enumerate(x) if v)
    y=tuple(r[j]//x[j] for r in a)
    if a != [[i*j for i in x] for j in y]:
        raise ValueError("rank factorization")
    return x,y
def diagOn(cols):
    return [[int(i==j and i in cols) for i in range(10)] for j in range(10)]

def cube_data():
    rows3=masked_triples(ks)
    q=FRACTION
    h=T*q*(q-1)*lcm(*(abs(p[2]) for m in rows3.values() for p in sectors(m) if p))
    pure={}
    anchors={}
    extra=[]
    den=q*(q-1)*h*h
    for key,m in rows3.items():
        pivots=sectors(m)
        p0,bb,cc,ss=pivots
        if not bb and not cc and not (p0 and ss):
            if any(flatten(m)): pure[key]=m
            continue
        r0=[[x if (i in TOP)==(j in RIGHT) else 0 for j,x in enumerate(row)] for i,row in enumerate(m)]
        if any(flatten(r0)):anchors[key]=r0
        for sec in [False,True]:
            z0=complete_product(m,pivots,h,sec)
            if any(flatten(z0)):extra.append((z0,q if sec else q*q))
    all_terms=[]
    def group_by(a,byout,coef,sub=0,cols=None,axes=None):
        d={}
        for m0 in a:
            x,y=group(transpose(m0) if byout else m0)
            d.setdefault(x,[]).append(y)
        for x,ys in d.items():
            w=scale(gram(ys),coef)
            if sub and x in [tuple(eye(10)[i]) for i in axes]:
                w=add(w,scale(diagOn(cols),-sub))
            u,v=outer(x),w
            all_terms.append((v,u) if byout else (u,v))
    group_by([m for m in pure.values() if sectors(m)[0]],False,den,den,TOP,LEFT)
    group_by([m for m in pure.values() if sectors(m)[3]],True,den,den,RIGHT,BOT)
    axes=(0,1,5)
    others=(3,4,7,8,10,11,12,13,14)
    baseB=choi([anchors[i,0,k] for i in others for k in others if (i,0,k) in anchors])
    xx=marginal(baseB,10,10)
    yy=[[sum(baseB[10*i+a][10*i+b0] for i in range(10)) for b0 in range(10)] for a in range(10)]
    tr=sum(xx[i][i] for i in range(10))
    if scale(baseB,tr) != kron(xx,yy):
        raise ValueError("marginal factorization")
    group_by([m for m in anchors.values() if sectors(m)[2]],False,den//q,den//(q*256),BOT,LEFT)
    group_by([m for (i,j,k),m in anchors.items() if sectors(m)[1] and not (i in others and j==0 and k in others)],False,den//q)
    # Local correction on the exceptional block is already applied to extra.
    d={}
    for m,coef in extra:
        actual=[[x if i in BOT and j in RIGHT else T*x for j,x in enumerate(row)] for i,row in enumerate(m)]
        x,y=group(actual)
        d[x]=add(d.get(x,eye(10,0)),scale(outer(y),coef))
    # pure, anchors and baseB each have their own local T factor
    all_terms=[(x,scale(y,1 if any(x[i][i] for i in RIGHT) and any(y[j][j] for j in BOT) else T*T)) for x,y in all_terms]
    all_terms.extend((outer(x),y) for x,y in d.items())
    all_terms=[(x,scale(y,tr)) for x,y in all_terms]
    all_terms.extend([(xx,scale(add(yy,scale(diagOn(TOP),-300)),den//q*T*T)),
      (add(scale(xx,300*256),scale(diagOn(RIGHT),-tr)),scale(diagOn(TOP),den//(q*256)*T*T))])
    print('terms',len(all_terms),'tr',tr)
    # Recover T^(6-d) by attaching the two local scales in the Lean expression.
    ip=[T**int(i in RIGHT) for i in range(10)]
    op=[T**(4-OUT[a]) for a in range(10)]
    root=[[T**(6-CUBE_EXP[10*i+a])*(1 if (a in TOP)!=(i in LEFT) else 1<<26) for a in range(10)] for i in range(10)]
    def bits(a):
        return max(abs(x).bit_length() for r in a for x in r)
    def clean(x,y):
        g=gcd(*flatten(y))
        f=1<<min(max(0,(bits(y)-bits(x))//2),(g&-g).bit_length()-1)
        return scale(x,f),[[v//f for v in r] for r in y]
    pairs=[clean(x,y) for x,y in all_terms]
    size=len(pairs)
    def family(name,ms):
        print(f'def {name} : ℕ → Tab')
        for k,m in enumerate(ms):
            w=bits(m)+1
            print(f'  | {k} => fun i => pack {w} (match i with')
            for i,v in enumerate(rows(m,w)): print(f'    | {i} => 0x{v:x}')
            print('    | _ => 0)')
        print('  | _ => fun _ _ => 0\n')
    with output('Factors','Data'):
        family('leftF',[u for u,v in pairs])
        family('rightF',[v for u,v in pairs])
        print(f'def numTerms : ℕ := {size}\n')
        const('cubeScale',den*tr*T**12)
        const('reserveScale',den*tr//(1<<52))
        table('budget',root)
        print('''
def inFac (i : ℕ) : ℤ := if i < 3 then 1 else T
def outFac (a : ℕ) : ℤ := if a < 6 then T^3 else 1

def approxZ : Four := fun i j a b =>
  inFac i * inFac j * (outFac a * outFac b) *
    total numTerms (fun k => leftF k i j * rightF k a b)

def residual : Four := fun i j a b =>
  cubeScale * cube i j a b - eta^3 * approxZ i j a b

def reserve : ℤ := eta^3 * reserveScale

def errTest (i j a b : ℕ) :=
  let e := residual i j a b -
    if i == j && a == b then reserve * budget i a * budget j b else 0
  decide (100 * (↑e.natAbs : ℤ) ≤ reserve * budget i a * budget j b)
''')
    with output('FactorChecks','Factors'):
        check('scales','decide (0 < cubeScale ∧ 0 < reserve)')
        check('budgetPos','every 10 fun i => every 10 fun a => decide (0 < budget i a)')
        print('def factorTest (k : ℕ) := isPSD (leftF k) && isPSD (rightF k)\n')
        for k in range(0,size,12):
            n=min(12,size-k)
            check(f'block{k}',f'every {n} fun i => factorTest ({k}+i)')


# The conditioning tests use all the original digits and no rounding.
def write(name,a):
    print(f'def {name} : ℕ → ℕ → ℤ')
    for i,r in enumerate(a):
        print(f'  | {i}, j => match j with')
        for k,x in enumerate(r):
            print(f'    | {k} => {x}')
        print('    | _ => 0')
    print('  | _, _ => 0')


def run(n,m,a,p,t):
    body='by decide +kernel'
    if comb(n,m)>850:
        run(n-1,m-1,f'(step {a} {p} {n-1})',f'({a} {n-1} {n-1})',t+'l')
        run(n-1,m,a,p,t+'r')
        body=f'\n  splitCk (by decide +kernel) {t}l {t}r'
    print(f'theorem {t} : ck {n} {m} {a} {p} = true := {body}\n')

def spectral_data():
    with output("SpecNum", "Kernel"):
        for m in [10, 7]:
            a = [r[-m:] for r in z]
            write(f"s{m}", add(mul(a, transpose(a)), eye(16, -(1 << 268))))
        for m in [10, 7]:
            run(16, m, f"s{m}", "1", f"bound{m}")


if __name__ == "__main__":
    channel_data()
    witness_data()
    spectral_data()
    cube_data()
