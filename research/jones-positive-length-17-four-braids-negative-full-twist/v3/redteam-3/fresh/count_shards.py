#!/usr/bin/env python3
"""Shard-level integer DP; local rules built from physical strands, not descents.
No project code imported. Run from any working directory.
"""
from itertools import permutations, product
from pathlib import Path
import re

P = tuple(permutations(range(4)))
ID = {p:i for i,p in enumerate(P)}
M = [[ID[tuple(p[j] for j in q)] for q in P] for p in P]


def crossing_pairs(word):
    p = list(range(4))
    seen = set()
    for g in word:
        pair = tuple(sorted((p[g], p[g+1])))
        if pair in seen:
            return None
        seen.add(pair)
        p[g], p[g+1] = p[g+1], p[g]
    return ID[tuple(p)]


spellings = [[] for p in P]
for length in range(7):
    for w in product(range(3), repeat=length):
        if (x := crossing_pairs(w)) is not None:
            spellings[x].append(w)
for words in spellings:
    assert len(set(map(len, words))) == 1
W = [words[0] for words in spellings]
L = list(map(len, W))
assert crossing_pairs((0,1,2,0,1,0)) == 23
T = [crossing_pairs(tuple(2-i for i in w)) for w in W]
# All raw spellings with no repeated crossing are represented; decomposition
# at every letter boundary enumerates all simple left and right divisors.
left = [{crossing_pairs(w[:i]) for w in words for i in range(len(w)+1)} for words in spellings]
right = [{crossing_pairs(w[i:]) for w in words for i in range(len(w)+1)} for words in spellings]
head = [{w[0] for w in words if w} for words in spellings]
tail = [{w[-1] for w in words if w} for words in spellings]
can_expose = [[{T[z] if flipped else z for u in right[x] for v in left[y]
                if (z := crossing_pairs(W[u]+W[v])) is not None
                for flipped in (False, True)} for y in range(24)] for x in range(24)]


def one_cycle(p):
    v = 0
    for i in range(1,5):
        v = p[v]
        if v == 0:
            return i == 4
    raise AssertionError

cycle = list(map(one_cycle,P))


def count_shards(order,m,s,cut,untwisted=False,extra_seam_greedy=False):
    N = 41-6*m
    rs = range(1,23)
    rank = [None]*24
    for i,x in enumerate(sorted(range(24),key=lambda x:(L[x], (-1)**order*x))):
        rank[x] = i
    y_seam = T[s] if m and not untwisted else s
    local = [[all(rank[z] <= rank[s] for z in S) for S in row] for row in can_expose]
    follows = [[y for y in rs if local[x][y] and head[y] <= tail[x]] for x in range(24)]
    blank = lambda: [[0]*24 for _ in P]
    F = [blank() for _ in range(cut+5)]
    R = [blank() for _ in range(N-cut+1)]
    F[L[s]][s][s] = 1
    for x in rs:
        if local[x][y_seam] and (not extra_seam_greedy or head[y_seam] <= tail[x]):
            R[L[x]][x][x] = 1
    for ell in range(L[s],cut+4):
        for x in rs:
            for y in follows[x]:
                if ell+L[y] > cut+4: continue
                dest = F[ell+L[y]][y]
                for p,c in enumerate(F[ell][x]):
                    if c: dest[M[p][y]] += c
    for n in range(1,N-cut+1):
        for x in rs:
            if n<=L[x]: continue
            for y in follows[x]:
                for q,c in enumerate(R[n-L[x]][y]):
                    if c: R[n][x][M[x][q]] += c
    for f in rs:
        ct = ck = 0
        for ell in range(cut,cut+L[f]):
            for y in follows[f]:
                suffix = R[N-ell][y]
                for p,c in enumerate(F[ell][f]):
                    if not c: continue
                    pp = M[23 if m else 0][p]
                    for q,d in enumerate(suffix):
                        if not d: continue
                        ct += c*d
                        if cycle[M[pp][q]]: ck += c*d
        yield ct,ck


def read_rows(order):
    loc = Path(__file__).resolve().parents[2]/'data/stage3'/f'reduced-{order}'
    rows = {}
    for path in sorted(loc.glob('*.txt')):
        a,m,s,f = map(int,path.stem.split('-'))
        match = re.fullmatch(fr'join n=41 k=3 split={18+2*order} f={f} side={a} Ap={3+2*order} Aq={2+5*order} m={m} head={s} forms=(\d+) knots=(\d+) hitP=(\d+) hitPQ=0\n',path.read_text())
        assert match and a == order
        rows[m,s,f] = tuple(map(int,match.groups()))
    assert len(rows) == 550
    return rows


for order in range(2):
    rows = read_rows(order)
    forms = knots = missing = altered = extra = 0
    for m,s in product((0,1),range(1,23)):
        for f,ct in enumerate(count_shards(order,m,s,18+2*order),1):
            if (m,s,f) not in rows:
                assert ct == (0,0), (m,s,f,ct)
                missing += 1
            else:
                assert ct == rows[m,s,f][:2], (m,s,f,ct,rows[m,s,f])
            forms += ct[0]; knots += ct[1]
        if m:
            altered += sum(c[1] for c in count_shards(order,m,s,18+2*order,untwisted=True))
            extra += sum(c[1] for c in count_shards(order,m,s,18+2*order,extra_seam_greedy=True))
    seam_knots = sum(ct[1] for (m,_,_),ct in rows.items() if m)
    print(f'order={order} matched={len(rows)} absent_zero={missing} forms={forms} knots={knots} hitP={sum(ct[2] for ct in rows.values())}')
    print(f'order={order} m=1 actual={seam_knots} wrong_untwisted_seam={altered} wrong_extra_greedy_seam={extra}')
    assert altered != seam_knots and extra < seam_knots
