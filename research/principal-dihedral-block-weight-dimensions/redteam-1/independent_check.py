#!/usr/bin/env python3
"""Independent, small exact GF(2) block and local-algebra test (stdlib only).

No matrix-list PSL enumeration or inference of weights from Out(P).
Computes the global principal idempotent from multiplication of class sums,
projects its centralizer coefficients to the actual quotient algebra, and checks
its projective-simple components by central idempotents and explicit algebras.
"""
from itertools import permutations
from math import prod


def compose(x, y):
    return tuple(x[j] for j in y)


def swap(n, a, b):
    r = list(range(n))
    r[a], r[b] = r[b], r[a]
    return tuple(r)


def indices(b):
    while b:
        low = b & -b
        yield low.bit_length() - 1
        b ^= low


def bits(items):
    out = 0
    for i in items:
        out ^= 1 << i
    return out


class Group:
    def __init__(self, table, e):
        self.t, self.e, self.one = table, e, 1 << e
        self.ids = range(len(table))
        self.inv = [row.index(e) for row in table]
        self.conj = [[table[row[x]][self.inv[g]] for x in self.ids]
                     for g, row in enumerate(table)]

    def classes(self):
        todo = set(self.ids)
        while todo:
            x = min(todo)
            cl = {row[x] for row in self.conj}
            yield cl
            todo -= cl

    def gen(self, gens):
        todo, seen = [self.e], {self.e}
        for x in todo:
            for y in gens:
                z = self.t[x][y]
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        return frozenset(seen)

    def mul(self, x, y):
        yi = tuple(indices(y))
        return bits(self.t[i][j] for i in indices(x) for j in yi)

    def principal(self):
        # The semisimple quotient of the finite commutative F2 center is a
        # product of finite fields of degrees <= d; the radical satisfies J^d=0.
        # Raise z+aug(z)*1 to m to test nonzero in each residue field. Taking
        # the product of the complementary tests on a basis selects precisely
        # the augmentation factor, which is still primitive over alg. closure.
        classes = [bits(cl) for cl in self.classes()]
        d = len(classes)
        m = (1 << d) * prod((1 << i) - 1 for i in range(1, d + 1))
        b = self.one
        for z in classes:
            a, power, n = self.one, z ^ (self.one * (z.bit_count() % 2)), m
            while n:
                if n & 1:
                    a = self.mul(a, power)
                power = self.mul(power, power)
                n >>= 1
            b = self.mul(b, self.one ^ a)
        assert b.bit_count() % 2 and self.mul(b, b) == b
        return b

    def quotient(self, n, p):
        cos, chosen = {}, []
        for x in sorted(n):
            if x not in cos:
                for y in p:
                    cos[self.t[x][y]] = len(chosen)
                chosen.append(x)
        return Group([[cos[self.t[x][y]] for y in chosen] for x in chosen],
                     cos[self.e]), cos

    def projective_degrees(self, b):
        cs = [bits(c) for c in self.classes()]
        center = {0}
        for z in cs:
            center |= {x ^ z for x in center}
        assert b in center and self.mul(b, b) == b
        idem = {x for x in center if x and self.mul(x, x) == x == self.mul(x, b)}
        blocks = [x for x in idem if not any(y != x and self.mul(x, y) == y for y in idem)]
        reconstructed = 0
        degrees = []
        for e in blocks:
            reconstructed ^= e
            # A nonzero central nilpotent prevents simplicity. For an F2
            # primitive block, all absolute central factors are Frobenius
            # conjugate, so a nilpotent rules out *every* absolute factor.
            if any(x and self.mul(x, e) == x and not self.mul(x, x) for x in center):
                continue
            component = {0}
            for g in self.ids:
                unit = self.mul(e, 1 << g)
                component |= {x ^ unit for x in component}
            if len(component) == 2:
                degrees.append(1)  # F2
                continue
            assert len(component) == 16, 'unrecognized component'
            # Certify M2(F2) by finding four matrix units and checking products.
            is_matrix = False
            for a in component - {0, e}:
                d = e ^ a
                if self.mul(a, a) != a:
                    continue
                for b12 in component - {0}:
                    if self.mul(self.mul(a, b12), d) != b12:
                        continue
                    for b21 in component - {0}:
                        if self.mul(self.mul(d, b21), a) != b21:
                            continue
                        units = ((a, b12), (b21, d))
                        if all(self.mul(units[i][j], units[k][l]) == (units[i][l] if j == k else 0)
                               for i in range(2) for j in range(2) for k in range(2) for l in range(2)):
                            is_matrix = True
            assert is_matrix
            degrees.append(2)
        assert reconstructed == b
        return sorted(degrees)


def from_perms(elements, identity):
    el = sorted(elements)
    at = {x: i for i, x in enumerate(el)}
    return Group([[at[compose(x, y)] for y in el] for x in el], at[identity]), at


def run(name, g, sylow, expected_c):
    s = g.gen(sylow)
    assert len(s) == (len(g.ids) & -len(g.ids)) >= 8
    assert len(s) == 8 and any(
        len(a := g.gen((r,))) == 4 and t not in a and g.t[t][t] == g.e
        and g.conj[t][r] == g.inv[r] for r in s for t in s
    )
    c = sum(1 for cl in g.classes() if (t := min(cl)) != g.e and g.t[t][t] == g.e)
    assert c == expected_c
    subs = {frozenset({g.e})}
    todo = list(subs)
    for p in todo:
        for x in s - p:
            new = g.gen(tuple(p) + (x,))
            if new not in subs:
                subs.add(new)
                todo.append(new)
    b0 = g.principal()
    if name == 'D8 x C3':
        c3 = {x for x in g.ids if g.t[g.t[x][x]][x] == g.e}
        assert set(indices(b0)) == c3  # its two nontrivial linear chars give 1+w+w^2=0
    degrees, reps, v4, s_test = [], 0, [], None
    while subs:
        p = min(subs, key=lambda x: (len(x), sorted(x)))
        normalizer, centralizer = set(), set()
        for a, row in enumerate(g.conj):
            img = frozenset(row[x] for x in p)
            subs.discard(img)
            if img == p:
                normalizer.add(a)
                if all(row[x] == x for x in p):
                    centralizer.add(a)
        reps += 1
        # P=1 gives the global principal block, nonsemisimple since its
        # trivial module has dimension odd and is not projective in even order.
        if len(p) == 1:
            continue
        h, cos = g.quotient(normalizer, p)
        image = bits(cos[x] for x in indices(b0) if x in centralizer)
        local = h.projective_degrees(image)
        degrees += local
        if len(p) == 4 and all(g.t[x][x] == g.e for x in p):
            v4.append((len(normalizer), len(centralizer), local))
        if p == s:
            s_test = (len(h.ids), image.bit_count(), local)
    assert sorted(degrees) == [1] + [2] * (3 - c)
    print(f'{name}: order={len(g.ids)} Sylow={len(s)} c={c} subgroup_classes={reps} '
          f'V4_(N,C,dims)={sorted(v4)} S_(H,projected_support,dims)={s_test} W={sorted(degrees)}')


id4 = tuple(range(4))
r, t = (1, 2, 3, 0), swap(4, 1, 3)
s4, at = from_perms(permutations(range(4)), id4)
run('S4', s4, [at[r], at[t]], 2)
d8 = sorted(s4.gen([at[r], at[t]]))
d8c3 = [(a, b) for a in d8 for b in range(3)]
at_prod = {x: i for i, x in enumerate(d8c3)}
g = Group([[at_prod[s4.t[a][c], (b + d) % 3] for c, d in d8c3] for a, b in d8c3],
          at_prod[s4.e, 0])
run('D8 x C3', g, [at_prod[at[r], 0], at_prod[at[t], 0]], 3)


def transvection(a, b):
    return tuple(v ^ (((v >> b) & 1) << a) for v in range(1, 8))


id7 = tuple(range(7))
t12, t23, t31 = (transvection(a, b) for a, b in [(0, 1), (1, 2), (2, 0)])
# Re-index the nonzero binary vectors 1,...,7 by 0,...,6.
t12, t23, t31 = (tuple(v - 1 for v in p) for p in (t12, t23, t31))
ps, done = [id7], {id7}
for p in ps:
    for q in (t12, t23, t31):
        z = compose(p, q)
        if z not in done:
            done.add(z)
            ps.append(z)
assert len(ps) == 168
l3, at = from_perms(ps, id7)
run('GL3(2)', l3, [at[t12], at[t23]], 1)

# Explicit cut-out contrast with the q=23 cyclic-order-4 local S3: same
# abstract H, but a normal C3 average cuts out the dimension-two projective.
s3, at = from_perms(permutations(range(3)), tuple(range(3)))
c3mean = bits(x for x in s3.ids if s3.t[s3.t[x][x]][x] == s3.e)
assert s3.projective_degrees(s3.one) == [2]
assert s3.projective_degrees(c3mean) == []
print('S3 quotient algebra control: full W=[2], C3-average component W=[]')
