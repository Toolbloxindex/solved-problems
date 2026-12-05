#!/usr/bin/env python3
"""Absolute projective-simple degrees from actual projected F2 idempotents.

No principal-centralizer/outer-quotient dimension rule. Compute the center
as a class algebra, split its rational primitive idempotents, and test
reducedness and rank. Standard library only, exact arithmetic.
"""
from itertools import product
from math import isqrt


def mul(a, b):
    return tuple(a[j] for j in b)


def inv(a):
    b = list(a)
    for i, j in enumerate(a):
        b[j] = i
    return tuple(b)


def conj(a, b, ai):
    return mul(mul(a, b), ai)


def close(e, gens):
    seen, todo = {e}, [e]
    for x in todo:
        for a in gens:
            y = mul(x, a)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return frozenset(seen)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def add_basis(base, x):
    while x:
        k = x.bit_length() - 1
        if k not in base:
            base[k] = x
            return True
        x ^= base[k]
    return False


class Center:
    def __init__(self, g, e, m, iv):
        self.g, self.e, self.m = g, e, m
        todo = set(g)
        self.classes, self.clid = [], {}
        for x in [e] + sorted(todo - {e}):
            if x in todo:
                cl = {m(m(a, x), iv[a]) for a in g}
                self.clid.update((a, len(self.classes)) for a in cl)
                self.classes.append(cl)
                todo -= cl
        self.n = len(self.classes)
        self.one = 1
        self.aug = sum((len(c) & 1) << i for i,c in enumerate(self.classes))
        self.tab = [[0]*self.n for _ in range(self.n)]
        # Coefficient of the representative x in class sum i times class sum j.
        for k, cl in enumerate(self.classes):
            x = min(cl)
            for a in g:
                i, j = self.clid[a], self.clid[m(iv[a], x)]
                self.tab[i][j] ^= 1 << k
        self.sq = [self.tab[i][i] for i in range(self.n)]

    def mult(self, u, v):
        out = 0
        for i in bits(u):
            for j in bits(v):
                out ^= self.tab[i][j]
        return out

    def square(self, x):
        out = 0
        for i in bits(x):
            out ^= self.sq[i]
        return out

    def central_idempotents_basis(self):
        # Kernel basis of the GF(2)-linear map Frob-1, with tracked preimages.
        piv, wit, ker = {}, {}, []
        for i in range(self.n):
            v = 1 << i
            x = self.sq[i] ^ v
            while x:
                k = x.bit_length()-1
                if k not in piv:
                    piv[k], wit[k] = x, v
                    break
                x, v = x ^ piv[k], v ^ wit[k]
            else:
                ker.append(v)
        return ker

    def parts(self, b):
        assert self.square(b) == b
        parts = [b]
        for z in self.central_idempotents_basis():
            out = []
            for e in parts:
                a = self.mult(z,e)
                out.extend(x for x in (a,e^a) if x)
            parts = out
        return parts

    def principal(self):
        parts = [e for e in self.parts(1) if (e & self.aug).bit_count() % 2]
        b, = parts
        return b

    def degrees(self, b):
        ans = []
        if not b:
            return ans
        for e in self.parts(b):
            er, sr = {}, {}
            for i in range(self.n):
                z = self.mult(e, 1 << i)
                add_basis(er, z)
                add_basis(sr, self.square(z))
            # Frobenius has a kernel iff this center has nilpotents. A
            # nonsemisimple symmetric indecomposable block has nonzero
            # central socle (dual to A/([A,A]+rad A)), lying in its rad.
            if len(er) != len(sr):
                continue
            # The reduced rational local center is F_(2^f), so after
            # base change there are f equal-dimensional matrix factors.
            f = len(er)
            support = [a for a in self.g if (e >> self.clid[a]) & 1]
            ids = {x:i for i,x in enumerate(self.g)}
            cols = {}
            for g in self.g:
                add_basis(cols, sum(1 << ids[self.m(g,h)] for h in support))
            d = isqrt(len(cols)//f)
            assert len(cols) == f*d*d and d > 0
            ans.extend([d]*f)
        return sorted(ans)


def num_simples(c, support):
    # Commutator quotient has basis of conjugacy classes (now a group
    # element maps to its class, not its class sum). The stable image of
    # squaring kills the radical part and on the semisimple cocenter is
    # trace followed by field Frobenius, one dimension per absolute simple.
    im = {}
    rep = list(map(min,c.classes))
    images = [1 << c.clid[c.m(x,x)] for x in rep]
    for x in rep:
        col = 0
        for a in support:
            col ^= 1 << c.clid[c.m(a,x)]
        add_basis(im,col)
    while True:
        next_im = {}
        for v in im.values():
            z = 0
            for i in bits(v):
                z ^= images[i]
            add_basis(next_im,z)
        if len(next_im) == len(im):
            return len(im)
        im = next_im


def sample(gens, size, title, expected, expected_classes=None, quotient=None, epair=None):
    e = tuple(range(len(gens[0])))
    g = sorted(close(e,gens))
    assert len(g) == size
    iv = {a:inv(a) for a in g}
    squares = [mul(a,a) for a in g]
    # The quotient by the subgroup generated by all squares is elementary
    # abelian; compute its order with incremental subgroup generation.
    gg, sqg = [], {e}
    for a in sorted(set(squares)):
        if a not in sqg:
            gg.append(a)
            sqg = close(e, gg)
    elementary_quotient = len(g)//len(sqg)
    if epair is not None:
        assert epair == elementary_quotient
    # Grow a 2-subgroup by a coset of order two in its normalizer until Sylow.
    s, sg = frozenset({e}), []
    while len(s) != (size & -size):
        a = next(a for a,aa in zip(g,squares) if a not in s and aa in s
                 and all(conj(a,x,iv[a]) in s for x in sg))
        sg.append(a)
        s = close(e,sg)
    c = Center(g,e,mul,iv)
    b0 = c.principal()
    b_support = {a for a in g if (b0 >> c.clid[a]) & 1}
    ell = num_simples(c, b_support)
    assert ell == len(expected)
    c2 = sum(mul(x,x) == e and x != e for x in map(min,c.classes))
    c4 = sum((y := mul(x,x)) != e and mul(y,y) == e for x in map(min,c.classes))
    if expected_classes is not None:
        assert (c2,c4) == expected_classes
    todo = [(frozenset({e}),())]
    subs = {todo[0][0]:()}
    for p,pg in todo:
        for a in sorted(s-p):
            q = close(e, pg + (a,))
            if q not in subs:
                subs[q] = pg + (a,)
                todo.append((q, subs[q]))
    left = dict(subs)
    degrees, labels = [], []
    rows = {}
    while left:
        p = min(left, key=lambda a:(len(a),sorted(a)))
        pg = left.pop(p)
        normalizer = []
        for a in g:
            if all(conj(a,x,iv[a]) in p for x in pg):
                normalizer.append(a)
            else:
                left.pop(frozenset(conj(a,x,iv[a]) for x in p), None)
        # Actual right cosets of P in its normalizer, with chosen reps.
        cos, rep = {}, []
        for a in [e] + sorted(set(normalizer)-{e}):
            if a not in cos:
                cos.update((mul(a,x),len(rep)) for x in p)
                rep.append(a)
        h = list(range(len(rep)))
        def m(i,j):
            return cos[mul(rep[i],rep[j])]
        hi = {i:cos[iv[a]] for i,a in enumerate(rep)}
        cb = Center(h,0,m,hi)
        cut = set()
        for a in b_support:
            if all(mul(a,x)==mul(x,a) for x in pg):
                cut.symmetric_difference_update({cos[a]})
        assert cut == {i for i in h if min(cb.classes[cb.clid[i]]) in cut}
        elem = sum(1<<j for j,cl in enumerate(cb.classes) if min(cl) in cut)
        dims = cb.degrees(elem)
        degrees.extend(dims)
        labels.extend((len(p),d) for d in dims)
        rows[p] = (cos, cut, dims)
    assert sorted(degrees) == expected, (title, degrees)
    print(f'{title}: |G|={size}, |S|={len(s)}, classes(2,4)={c2,c4}, '
          f'elem. 2-quotient={elementary_quotient}, ell={ell}, checked {len(rows)} local classes; '
          f'(|P|,weight degree)={sorted(labels)}',flush=True)
    if quotient:
        check_quotient(g, s, rows, b_support, quotient)
    return g, s, rows, b_support


def projective(p, q, n):
    vv = [v for v in product(range(q), repeat=n) if any(v)]
    def norm(v):
        a = pow(next(x for x in v if x), -1, q)
        return tuple(a*x%q for x in v)
    vv = sorted({norm(v) for v in vv})
    ind = {v:i for i,v in enumerate(vv)}
    return tuple(ind[norm(p(v))] for v in vv)


def action(p,q,n,zero=False):
    vv = [v for v in product(range(q), repeat=n) if zero or any(v)]
    ind = {v:i for i,v in enumerate(vv)}
    return tuple(ind[p(v)] for v in vv)


def check_quotient(g,s,rows,b_support,qd):
    # Check commutation of central Brauer cut-out with quotient coefficients
    # independently, for every 2-subgroup class of quotient, not just weights.
    name, mapping = qd
    phi = {a:mapping(a) for a in g}
    q = sorted(set(phi.values()))
    qe = tuple(range(len(q[0])))
    qiv = {a:inv(a) for a in q}
    z = {a for a in g if phi[a] == qe}
    assert len(z)==2 and all(mul(a,t)==mul(t,a) for a in g for t in z)
    qb = Center(q,qe,mul,qiv)
    b = qb.principal()
    bs = {x for x in q if (b>>qb.clid[x]) & 1}
    qb_image = set()
    for a in b_support:
        qb_image.symmetric_difference_update({phi[a]})
    assert qb_image == bs
    k = 0
    for p,(cos,cut,dims) in rows.items():
        if not z <= p:
            assert not dims
            continue
        k += 1
        qp = {phi[a] for a in p}
        qn = {a for a in q if {conj(a,x,qiv[a]) for x in qp} == qp}
        reps = {phi[a]:cos[a] for a in cos}
        assert set(reps) == qn
        actual = set()
        for a in bs:
            if all(mul(a,x)==mul(x,a) for x in qp):
                actual.symmetric_difference_update({reps[a]})
        assert actual == cut
    print(f'{name}: global principal idempotent pushes down, {k} quotient local cut-outs identical',flush=True)


def cycle_perm(n, *cycles):
    a = list(range(n))
    for cyc in cycles:
        for i,j in zip(cyc,cyc[1:]+cyc[:1]):
            a[i-1]=j-1
    return tuple(a)


def main():
    # Semidihedral group on Z/8 x C2 by left multiplication.
    r = 8
    sd = (tuple((a+1)%r + r*b for b in range(2) for a in range(r)),
          tuple((3*a)%r + r*(1-b) for b in range(2) for a in range(r)))
    sample(sd,16,'SD16', [1], (2,2), epair=4)
    # GL2(3) via generator actions on nonzero vectors. Also check center quotient.
    p3 = (lambda v: ((v[0]+v[1])%3,v[1]), lambda v: ((-v[1])%3,v[0]),
          lambda v: ((-v[0])%3,v[1]))
    gl = tuple(action(p,3,2) for p in p3)
    vecs = [v for v in product(range(3),repeat=2) if any(v)]
    proj_ids = [(1,0),(0,1),(1,1),(1,2)]
    norm = lambda x,y: (1,pow(x,-1,3)*y%3) if x else (0,1)
    glq = lambda a: tuple(proj_ids.index(norm(*vecs[a[vecs.index(v)]])) for v in proj_ids)
    sample(gl,48,'GL2(3)',[1,2],(2,1),('GL2(3) -> PGL2(3)',glq),epair=2)
    affine = tuple(action(p,3,2,True) for p in p3+(
        lambda v: ((v[0]+1)%3,v[1]), lambda v: (v[0],(v[1]+1)%3)))
    sample(affine,432,'C3^2:GL2(3)',[1,2],(2,1),epair=2)
    # M10: translations by 1,i and inversion generate PSL2(9) on the
    # projective line; adjoin (1+i) times the field automorphism.
    aff = list(product(range(3),repeat=2))
    infinity=9
    def inv9(x):
        a,b=x
        t=pow((a*a+b*b)%3,-1,3)
        return ((-t*a)%3,(t*b)%3)  # negative inverse
    tt = tuple(tuple(aff.index(((a+u)%3,(b+v)%3)) for a,b in aff)+(infinity,)
               for u,v in [(1,0),(0,1)])
    inversion = tuple(aff.index(inv9(x)) if any(x) else infinity for x in aff)+(0,)
    semi = tuple(aff.index(((a+b)%3,(a-b)%3)) for a,b in aff)+(infinity,)
    sample(tt+(inversion,semi),720,'M10',[1,2],(1,2),epair=2)
    # Independent generators of PSL3(3): transvections I+E_ij on points.
    def shear(i,j):
        return lambda v: tuple((v[k]+(v[j] if k==i else 0))%3 for k in range(3))
    psl = tuple(projective(shear(i,j),3,3) for i in range(3) for j in range(3) if i!=j)
    sample(psl,5616,'PSL3(3)',[1,2,2],(1,1),epair=1)
    m11 = (cycle_perm(11,tuple(range(1,12))),cycle_perm(11,(3,7,11,8),(4,10,5,6)))
    sample(m11,7920,'M11',[1,2,2],(1,1),epair=1)
    sample(tuple(glq(x) for x in gl),24,'PGL2(3)',[1,2],(2,1))
    sample(gl[:2],24,'SL2(3)',[1,1,1],(1,1),('SL2(3) -> PSL2(3)',glq),epair=1)
    p7 = (lambda v: ((v[0]+v[1])%7,v[1]), lambda v: ((-v[1])%7,v[0]))
    sl7 = tuple(action(p,7,2) for p in p7)
    vec7 = [v for v in product(range(7),repeat=2) if any(v)]
    points7 = [(1,i) for i in range(7)] + [(0,1)]
    def sl7q(a):
        def idx(x,y):
            return y*pow(x,-1,7)%7 if x else 7
        return tuple(idx(*vec7[a[vec7.index(v)]]) for v in points7)
    sample(sl7,336,'SL2(7)',[1,2,2],quotient=('SL2(7) -> PSL2(7)',sl7q))
    sample(tuple(sl7q(x) for x in sl7),168,'PSL2(7)',[1,2,2],(1,1))
    h = tuple(action(p,4,2,True) for p in (lambda v: ((v[0]+1)%4,v[1]),
        lambda v:(v[0],(v[1]+1)%4), lambda v:((-v[1])%4,(v[0]-v[1])%4)))
    sample(h,48,'C4^2:C3',[1,1,1])
    # Nonhomocyclic nonmaximal-class metacyclic; the odd normal factor
    # is acted on nontrivially by the generator of the C4 factor.
    other = ((1,2,3,0,4,5,6,8,7), (0,1,2,3,5,4,6,7,8),
             (0,1,2,3,4,5,7,8,6))
    sample(other,24,'C3:(C4 x C2)',[1])


if __name__ == '__main__':
    main()
