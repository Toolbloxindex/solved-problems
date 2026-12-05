#!/usr/bin/env python3
"""Exact independent-of-CAS replay: four-generator tensors, control, P=1 samples."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from time import process_time


def units(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def lin(xs, cs):
    return tuple(sum(c*x for c, x in zip(cs, col)) for col in zip(*xs))


def add(x, y, k=1):
    return tuple(a + k*b for a, b in zip(x, y))


def ech(rows):
    a = [list(map(Q, row)) for row in rows]
    if not a:
        return []
    out = []
    for j in range(len(a[0])):
        k = next((k for k in range(len(a)) if a[k][j]), None)
        if k is None:
            continue
        r = a.pop(k)
        r = tuple(v/r[j] for v in r)
        out.append((j, r))
        a = [add(s, r, -s[j]) if s[j] else s for s in a]
    return out


def rem(x, erows):
    for j, row in erows:
        if x[j]:
            x = add(x, row, -x[j])
    return x


def coords(x, basis):
    n = len(basis)
    piv = ech([tuple(b) + e for b, e in zip(basis, units(n))])
    assert all(j < len(x) for j, _ in piv) and len(piv) == n
    z = rem(tuple(map(Q,x)) + (0,)*n, piv)
    assert not any(z[:len(x)])
    return tuple(-t for t in z[len(x):])


def det(rows):
    a = [list(map(Q,row)) for row in rows]
    out = 1
    for j in range(len(a)):
        i = next((i for i in range(j,len(a)) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            out = -out
        r = a[j]
        out *= r[j]
        for i in range(j+1,len(a)):
            if a[i][j]:
                a[i] = add(a[i], r, -a[i][j]/r[j])
    return out


def preserves_weight(rel, weights):
    piv = ech(rel)
    # Distinct nonzero eigenvalues 2**w, including one per repeated weight.
    diag = [2**w for w in weights]
    return all(not any(rem(tuple(a*b for a,b in zip(row,diag)), piv)) for row in rel)


def four():
    # T(i,j,k) = [i,[j,k]], degree-three tensor rows, outer index first.
    pairs = list(combinations(range(4),2))
    unit = units(24)
    def T(i,j,k):
        if j == k:
            return (0,)*24
        if j > k:
            return tuple(-v for v in T(i,k,j))
        return unit[6*i+pairs.index((j,k))]
    a,b,c,d = range(4)
    jac = [lin([T(i,j,k),T(j,k,i),T(k,i,j)],(1,1,1)) for i,j,k in combinations(range(4),3)]
    mixed_consequences = [T(i,j,k) for i in range(4) for j,k in [(a,b),(c,d)]]
    W = [T(a,a,d),T(a,b,c),T(a,b,d),tuple(-t for t in T(c,a,c)),T(a,a,c)]
    # Source (2)-(6); the two degree-two relations give mixed_consequences.
    pure = [T(a,a,b),T(b,a,b),T(a,c,d),T(d,a,d),T(b,b,c),T(b,c,d),T(c,c,d),T(d,c,d),
            add(T(a,b,c),T(b,a,c),-1),add(T(a,b,d),T(b,a,d),-1),
            add(T(a,a,d),T(c,b,c)),add(T(a,a,c),T(b,b,d),-1),
            add(T(b,a,c),T(d,b,d),-1),add(T(c,a,c),T(c,b,d),-1),add(T(b,a,d),T(c,a,d),-1)]
    rel = ech(jac + mixed_consequences + pure)
    assert len(rel) == 19
    bas = [rem(w,rel) for w in W]
    assert len(ech(bas)) == 5
    u_pairs = [(a,c),(a,d),(b,c),(b,d)]
    Tq = lambda i,j,k: coords(rem(T(i,j,k), rel),bas)
    tab = {f'{i+1}': [Tq(i,j,k) for j,k in u_pairs] for i in range(4)}
    assert len(ech([sum((list(tab[str(i+1)][j]) for i in range(4)),[]) for j in range(4)])) == 4
    print('N34 ranks: associated graded (4,4,5), [V,U] has no joint kernel on U')
    for i,row in tab.items():
        print('N34 tensor',i,' '.join('(' + ','.join(map(str,r)) + ')' for r in row))
    for i,j,others in [(a,b,(c,d)), (c,d,(a,b))]:
        # For v=p*i+q*j, 8 contracted columns in W. Their 5x5 minors
        # are binary quintics. Evaluate at (p,q)=(0,1),...,(5,1).
        co = [(Tq(o,i,k),Tq(o,j,k)) for k in others for o in range(4)]
        mats = [[add(v,u,p) for u,v in co] for p in range(6)]
        minors = [tuple(det([mat[l] for l in inds]) for mat in mats) for inds in combinations(range(8),5)]
        piv = ech(minors)
        assert not any(rem((1,)*6,piv))              # q**5
        assert not any(rem(tuple(p**5 for p in range(6)),piv))  # p**5
        print(f'N34 singular tensor pair {i+1},{j+1}: 56 exact minors; span rank {len(piv)}; contains p^5 and q^5')
    print('N34 full-rank induced map is identity by external Lemma 5.1 (not a program assertion)')


sx, sxy, sy, jx, jy = units(5)

def S(x, y):
    a,b = x
    c,d = y
    return (a*c,a*d+b*c,b*d,0,0)


def J(x):
    return (0,0,0,*x)


def kernel_projection(R):
    """Basis of R∩S and one lift per pivot in projection to j(X)."""
    swap = lambda z: tuple(z[3:])+tuple(z[:3])
    rr = ech([swap(r) for r in R])
    undo = lambda z: tuple(z[2:])+tuple(z[:2])
    return [undo(z) for i,z in rr if i>=2], [undo(z) for i,z in rr if i<2]


def grade(R, t):
    R0, Rest = kernel_projection(R)
    e = len(Rest)
    if not any(rem(t,ech(R+[sx,sxy,sy]))):
        basis = units(5)
        weights, mode = (1,1,1), 'homogeneous'
        newt = (0,)*5
    elif e == 0:
        basis = units(5)
        weights, mode = (2,2,1), 'no-projection'
        newt = (0,0,0,*t[3:])
    else:
        assert e == 1
        r = Rest[0]
        x = r[3:]
        y = (0,1) if x[0] else (1,0)
        xx,xy = S(x,x),S(x,y)
        if not any(rem(r[:3]+(0,0),ech(R0+[xx,xy]))):
            # Find a combination in R0 + span(xx,xy) without choosing
            # a complement in advance; tags record shear coefficients.
            aug = [v+(0,0) for v in R0]+[xx+(1,0),xy+(0,1)]
            erows = [(i,z) for i,z in ech(aug) if i<5]
            res = rem(r[:3]+(0,0,0,0),erows)
            assert not any(res[:5])
            u,v = -res[5],-res[6]
            weights, mode = (2,2,1), 'shear-zero'
        else:
            if len(R0)==1:
                ax,ay=coords(R0[0],[xx,xy])
                if ay:
                    y=add(y,x,ax/ay)
                    xy=S(x,y)
            xx_c,xy_c,_=coords(r[:3]+(0,0),[xx,xy,S(y,y)])
            u,v=xx_c,xy_c
            weights, mode = (4,3,2), 'shear-nonzero'
        h = lin([x,y],[u,v])
        basis = [xx,xy,S(y,y),add(J(x),S(h,x)),add(J(y),S(h,y))]
        _,beta=coords(J(t[3:]),[J(x),J(y)])
        assert beta  # modulo E
        newt = lin([basis[4]], [beta * det([x,y])])
        t = tuple(v*det([x,y]) for v in t)
    # Generator changes rescale [x,y] by det[x,y]. Changes of lifts then
    # account for exactly a difference in R+S. Check both independently.
    assert not any(rem(add(t,newt,-1),ech(R+[sx,sxy,sy])))
    p,q,r = weights
    deg = (p+q,2*p+r,p+q+r,2*q+r,p+2*r,q+2*r)
    rows = [(0,*coords(v,basis)) for v in R] + [(1,*(-w for w in coords(newt,basis)))]
    assert preserves_weight(rows,deg)
    return mode


def controls():
    # Free rank-two class-three rational Lie algebra: no mixed relations.
    # For exp of a rational homogeneous vector, repeated inverse-dilation
    # sends every coordinate outside a fixed bounded-denominator lattice
    # unless all coordinates vanish; check the starting weights and >0 test.
    weights = [1,1,2,3,3]
    triples = [(0,1,2),(0,2,3),(1,2,4)]
    assert all(weights[i]+weights[j]==weights[k] for i,j,k in triples)
    print('control: free rank-two class-three weights (1,1,2,3,3), dilation x2^(-weight), trivial core by contraction')
    # Rank-three branch witnesses plus a negative test of the same checker.
    assert grade([add(jx,sy,-1)],jy)=='shear-nonzero'
    assert grade([add(jx,sxy,-1)],jy)=='shear-zero'
    assert grade([sx,sxy],jy)=='no-projection'
    assert grade([jx],jx)=='homogeneous'
    assert not preserves_weight([(0,*add(jx,sy,-1)),(1,*add((0,)*5,jy,-1))],(4,5,5,5,4,4))


def bench(n, B, seed):
    rng = Random(seed)
    rn = lambda: rng.randrange(-B,B+1)
    vec = lambda k: tuple(rn() for _ in range(k))
    modes={}
    start=process_time()
    for i in range(n):
        # Cycle projected dimensions 0,1,2; include arbitrary pure rows.
        e=i%3
        R = [vec(3)+(0,0) for _ in range(rng.randrange(4))]
        R += [vec(5) for _ in range(e)]
        t = vec(5)
        mode = grade(R,t)
        modes[mode]=modes.get(mode,0)+1
    print(f'P1 n={n} height={B} seed={seed} mode-counts={sorted(modes.items())} CPU-seconds={process_time()-start:.6f}')


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--bench', action='store_true')
    args=ap.parse_args()
    four()
    controls()
    if args.bench:
        for n,B in [(200,4),(1000,4),(5000,4),(1000,1),(1000,64),(1000,1024)]:
            bench(n,B,20261205)
