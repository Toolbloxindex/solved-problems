#!/usr/bin/env python3
"""Independent checks: truncated associative words, rational row elimination.
No imports or data from the stage-1 checker. All checks are finite diagnostics.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def add(*terms):
    out = {}
    for c, v in terms:
        for k, a in v.items():
            out[k] = out.get(k, 0) + c*a
    return {k: a for k, a in out.items() if a}


def mul(u, v):
    return add(*((a*b, {s+t: 1}) for s, a in u.items() for t, b in v.items()
                 if len(s+t) <= 3))


def bracket(u, v):
    return add((1, mul(u, v)), (-1, mul(v, u)))


class Space:
    def __init__(self, vectors=()):
        self.rows = {}
        for v in vectors:
            self.insert(v)

    def reduce(self, v):
        for k in sorted(self.rows):
            if k in v:
                v = add((1, v), (-v[k], self.rows[k]))
        return v

    def insert(self, v):
        v = self.reduce(v)
        if v:
            k = min(v)
            self.rows[k] = {s: F(a)/v[k] for s, a in v.items()}
            return True
        return False

    def __len__(self):
        return len(self.rows)


def words(n):
    g = [{(i,): 1} for i in range(n)]
    b = {(i, j): bracket(g[i], g[j]) for i, j in combinations(range(n), 2)}
    t = {(i, j, k): bracket(g[i], b[j, k]) for i in range(n) for j, k in b}
    assert len(Space(t.values())) == (n**3 - n)//3
    return g, b, t


def derivation(v, i, image):
    """Derivation D sends generator i to image and all others to zero."""
    return add(*((a*b, {s[:j]+w+s[j+1:]: 1}) for s, a in v.items()
                 for j, k in enumerate(s) if k == i for w, b in image.items()
                 if len(s) - 1 + len(w) <= 3))


def derivation_weights(g, b, relations, triangular=True, bound=4):
    ideal = Space(relations)
    def column(i, image):
        return {(r, s): a for r, v in enumerate(relations)
                for s, a in ideal.reduce(derivation(v, i, image)).items()}
    # Generator degree-two shifts allowed; degree-three shifts act as 0 here.
    shifts = Space(column(i, v) for i in range(len(g)) for v in b.values())
    if triangular:
        for i in range(len(g)):
            for j in range(i):
                shifts.insert(column(i, g[j]))
    residuals = [shifts.reduce(column(i, v)) for i, v in enumerate(g)]
    return [w for w in product(range(1, bound+1), repeat=len(g))
            if not add(*zip(w, residuals))]


def rank3_checks():
    g, b, t = words(3)
    x, y, z = range(3)
    s = [t[x,x,z], t[x,y,z], t[y,y,z]]
    jx, jy = t[z,x,z], t[z,y,z]
    kill = lambda pairs: [t[i,*p] for p in pairs for i in range(3)]
    p1 = (x,y)
    hard = kill([p1]) + [add((1, s[0]), (2, s[1])),
            add((1, jx), (-2, s[2]), (1, s[1])),
            add((1, b[p1]), (3, jy), (1, s[0]), (1, jx))]
    got = derivation_weights(g, b, hard)
    assert got == [(4,3,2)], got
    assert not derivation_weights(g, b, hard, triangular=False)
    print('Hard P=1: unique weights in box (4,3,2); no diagonal-on-input-generators solution in box.')
    rng = Random(211842)
    def randomv(vs):
        return add(*((F(rng.randint(-2, 2), rng.randint(1, 3)), v) for v in vs))
    counts = Counter()
    for mode in ['P0', 'P2', 'E0', 'E2', 'E1:easy', 'E1:hard', 'E1:killed']:
        for i in range(36):
            if mode == 'P0':
                relations = [randomv(t.values()) for _ in range(i % 9)]
            elif mode == 'P2':
                pairs = [(x,y), (x,z)]
                relations = kill(pairs) + [add((1, b[p]), (-1, randomv(t.values())))
                                          for p in pairs]
                if i % 2:
                    relations.append(randomv(t.values()))
            else:
                r0_pool = s[:2] if mode == 'E1:hard' else s
                relations = kill([p1]) + [randomv(r0_pool) for _ in range(i % 3)]
                lift = randomv(s)
                if mode in ('E2', 'E1:killed', 'E1:easy', 'E1:hard'):
                    sx = randomv(s[:2] if mode == 'E1:easy' else s)
                    if mode == 'E1:hard':
                        sx = add((1, randomv(s[:2])), (F(i+1,3), s[2]))
                    relations.append(add((1, jx), (1, sx)))
                    lift = add((1, lift), (F(i+1,2), jx))
                if mode == 'E2':
                    relations.append(add((1, jy), (1, randomv(s))))
                if mode != 'E1:killed':
                    lift = add((1, lift), (F(i+1,5), jy))
                relations.append(add((1, b[p1]), (-1, lift)))
            witness = derivation_weights(g, b, relations)
            assert witness, (mode, i)
            counts[mode] += 1
    print('Positive-spectrum derivation feasibility:', sorted(counts.items()))


def det(M):
    M = [[F(x) for x in r] for r in M]
    d = F(1)
    for j in range(len(M)):
        k = next((k for k in range(j, len(M)) if M[k][j]), None)
        if k is None:
            return 0
        if k != j:
            M[j], M[k] = M[k], M[j]
            d = -d
        d *= M[j][j]
        for k in range(j+1, len(M)):
            c = M[k][j]/M[j][j]
            for l in range(j+1, len(M)):
                M[k][l] -= c*M[j][l]
    return d


def rank4_check():
    g, b, t = words(4)
    a, c0, c, d = range(4)  # c0 is the generator called b in the source.
    # Forced central pair brackets; remaining rows from (2)-(6).
    rows = [t[i,*jk] for i in range(4) for jk in [(a,c0),(c,d)]]
    rows += [t[d,a,d], t[c0,c0,c]]
    rows += [add((1, t[a,c0,k]), (-1, t[c0,a,k])) for k in (c,d)]
    rows += [add((1, t[a,a,d]), (1, t[c,c0,c])),
             add((1, t[a,a,c]), (-1, t[c0,c0,d])),
             add((1, t[c0,a,c]), (-1, t[d,c0,d])),
             add((1, t[c,a,c]), (-1, t[c,c0,d])),
             add((1, t[c0,a,d]), (-1, t[c,a,d]))]
    ideal = Space(rows)
    quot = Space(ideal.reduce(v) for v in t.values())
    assert len(quot) == 5
    coords = sorted(quot.rows)
    A, B, C, D, E = (t[a,a,d], t[a,c0,c], t[a,c0,d],
                     add((-1, t[c,a,c])), t[a,a,c])
    assert len(Space(ideal.reduce(v) for v in (A,B,C,D,E))) == 5
    expected = [[E,A,B,C], [B,C,{},E],
                [add((-1,D)),C,add((-1,A)),add((-1,D))],
                [C,{},add((-1,D)),B]]
    pairs = [(a,c), (a,d), (c0,c), (c0,d)]
    for i in range(4):
        for j, jk in enumerate(pairs):
            assert not ideal.reduce(add((1,t[i,*jk]), (-1,expected[i][j])))
    print("Rank-four source presentation gives the independently checked 16-entry triple table.")
    for (i0, i1), ks in [((a,c0), (c,d)), ((c,d), (a,c0))]:
        # Coordinates at row leading words detect independence in the quotient.
        vv = []
        for r in range(6):
            v = add((r, g[i0]), (1, g[i1]))
            cols = [ideal.reduce(bracket(o, bracket(v, g[k]))) for k in ks for o in g]
            vv.append([[col.get(w, 0) for w in coords] for col in cols])
        minors = [{r: det([cols[i] for i in choice]) for r, cols in enumerate(vv)}
                  for choice in combinations(range(8), 5)]
        # Drop zero entries before calling sparse elimination.
        rank = len(Space({k: a for k, a in v.items() if a} for v in minors))
        assert rank == 6, rank
        print(f'Rank-four contraction {i0, i1}: 56 quintic images, rank {rank}.')


if __name__ == '__main__':
    rank3_checks()
    rank4_check()
