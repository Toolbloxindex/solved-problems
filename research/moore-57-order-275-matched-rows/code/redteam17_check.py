#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent Stage 17 check: principal interpolation and direct multiset placements."""
from collections import Counter
from itertools import product
from operator import mul
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data/stage17'


def dot(a, b):
    return sum(map(mul, a, b))


def inverse(a):
    n = len(a)
    aug = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        p = next(i for i in range(j, n) if aug[i][j] % 5)
        aug[j], aug[p] = aug[p], aug[j]
        k = pow(aug[j][j] % 5, -1, 5)
        aug[j] = [k * h % 5 for h in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                k = aug[i][j]
                aug[i] = [(h-k*l) % 5 for h, l in zip(aug[i], aug[j])]
    return [row[n:] for row in aug]


def principal(b):
    n = len(b)
    taken, left = [], list(range(n))
    a = [list(row) for row in b]
    while any(a[i][j] for i in left for j in left):
        p = next((i for i in left if a[i][i]), None)
        if p is None:
            p, j = next((i,j) for i in left for j in left if a[i][j])
            block = [p,j]
        else:
            block = [p]
        d_inv = inverse([[a[i][j] for j in block] for i in block])
        taken.extend(block)
        left = [i for i in left if i not in block]
        for i in left:
            coef = [dot(row, [a[i][h] for h in block]) % 5 for row in d_inv]
            for j in left:
                a[i][j] = (a[i][j] - dot(coef, [a[h][j] for h in block])) % 5
    return taken


def matrices():
    for m in range(3):
        x = [[int(i != j and i//2 == j//2 < m) for j in range(4)] for i in range(4)]
        for n, line in enumerate((ROOT / f'data/stage13/all-{m}.txt').read_text().splitlines(), 1):
            prefix, digits, *vals = line.split()
            assert prefix == str(m) and len(digits) == 40 and len(vals) == 100
            v = [tuple(map(int, digits[i:i+10])) for i in range(0,40,10)]
            c = [tuple(map(int, vals[i:i+10])) for i in range(0,100,10)]
            diag = [c[i][i] for i in range(10)]
            assert all(d in (0,2,4,6,8,10) for d in diag) and sum(diag) == 30
            assert sum(d > 0 for d in diag) >= 7
            assert any(i != j and diag[i] == diag[j] == 2 and not
                       (v[0][i] or v[2][i] or v[1][j] or v[3][j])
                       for i in range(10) for j in range(10))
            assert all(sum(v[i]) + sum(x[i]) == 10 for i in range(4))
            assert all(dot(v[i],v[j]) == 10 + 10*(i==j)-5*x[i][j]-5*dot(x[i],x[j])
                       for i in range(4) for j in range(4))
            w = list(zip(*v))
            assert all(sum(c[i]) + sum(w[i]) == 52 for i in range(10))
            assert all(c[i][j] == c[j][i] and min(c[i]) >= 0 and
                       dot(c[i],c[j])+c[i][j]+5*dot(w[i],w[j]) == 250+56*(i==j)
                       for i in range(10) for j in range(10))
            assert all(dot(v[i],c[j])+3*v[i][j]+5*dot(x[i],w[j]) == 50
                       for i in range(4) for j in range(10))
            b = [tuple((c[i][j]-2*(i==j)) % 5 for j in range(10)) for i in range(10)]
            assert all(dot(row,col)%5 == 0 for row in b+v for col in b)
            yield m,n,b,v


def placements():
    # Interpolate by an independently generated table of all full normalized polynomials.
    table = {tuple(sum(c*s**i for i,c in enumerate(coef,1)) % 5 for s in range(5)): coef
             for coef in product(range(5), repeat=4)}
    assert len(table) == 625
    histograms = Counter()
    patterns = set()
    lines = (DATA / 'charts.txt').read_text().splitlines()
    assert len(lines) == 24381 and len(set(lines)) == len(lines)
    for line in lines[1:]:
        aff, *words = line.split()
        assert aff == '11111' and len(words) == 5
        charts = [tuple(map(int,w)) for w in words]
        assert all(any(table[w][1:]) for w in charts)
        for h in (1,2):
            raw = Counter((w[(s+h)%5]-w[s]) % 5 for w in charts for s in range(5))
            assert raw == Counter({d: 5 for d in range(5)})
        q = tuple(sorted([0]*5 + [table[w][-1] for w in charts]))
        histograms[sum(c != 0 for c in q)] += 1
        if any(q):
            patterns.add(q)
    print('chart support counts:', sorted(histograms.items()), flush=True)
    assert histograms == {0:100, 2:4560, 4:16520, 5:3200}

    def perm(count, pref=()):
        if len(pref) == 10:
            yield pref
        else:
            for a in count:
                if count[a]:
                    count[a] -= 1
                    yield from perm(count, pref + (a,))
                    count[a] += 1

    candidates = set(q for pattern in patterns for q in perm(Counter(pattern)))
    assert len(candidates) == 36648
    return candidates


def main():
    ledger = {(m,n):set(map(tuple, q)) for m,n,q in map(json.loads,
                (DATA / 'quartic-vectors.jsonl').read_text().splitlines())}
    allowed = placements()
    ranks, spectrum, tallies = Counter(), Counter(), Counter()
    nonzero_twomatch = []
    for m,n,b,v in matrices():
        ii = principal(b)
        r = len(ii)
        ranks[m,r] += 1
        if r > 4:
            assert (m,n) not in ledger
            continue
        assert r in (3,4)
        z = inverse([[b[i][j] for j in ii] for i in ii])
        # q restricted to ii is a free coordinate system on im B.
        # G lifts those coordinates; a preimage has entries z*y on ii, zero elsewhere.
        g = [[dot([row[i] for i in ii],col) % 5 for col in zip(*z)] for row in b]
        assert all(dot(g[i], [b[k][j] for k in ii]) % 5 == b[i][j]
                   for i in range(10) for j in range(10))
        image = {}
        for y in product(range(5),repeat=r):
            if not any(y):
                continue
            q = tuple(dot(row,y) % 5 for row in g)
            assert tuple(q[i] for i in ii) == y and dot(q,q) % 5 == 0
            s = sum(w != 0 for w in q)
            assert s not in (1,2,3)
            norm = dot(y, [dot(row,y) for row in z]) % 5
            image[q] = norm
            if r == 3 or norm == 0:
                spectrum[m,r,s] += 1
                if m == 2 and s <= 5:
                    assert (r,s) == (3,4)
                    nonzero_twomatch.append((n,q))
        # Directly try all distinct permutations of all admitted multisets (no signature join).
        tests = sorted(set(b+v) - {tuple([0]*10)}, key=lambda row: -sum(bool(a) for a in row))
        selected = {q for q in allowed if all(dot(row,q) % 5 == 0 for row in tests)}
        assert selected == ledger.pop((m,n))
        tallies['kernel'] += len(selected)
        tallies['image'] += len(selected & image.keys())
        tallies['inverse'] += sum(r == 3 or image[q] == 0 for q in selected & image.keys())
    assert not ledger and sum(ranks.values()) == 134
    assert sum(v for (m,r),v in ranks.items() if r in (3,4)) == 91
    assert [tallies[k] for k in ('kernel','image','inverse')] == [15764,876,700]
    spec = {' '.join(map(str,(m,r))): [spectrum[m,r,s] for s in range(1,11)]
            for m,r in product(range(3),(3,4))}
    for line in (DATA / 'image.txt').read_text().splitlines():
        if line.startswith('unrestricted '):
            _, m, r, *counts = line.split()
            assert spec[f'{m} {r}'] == list(map(int,counts))
    print('ranks:', sorted(ranks.items()))
    print('unrestricted spectrum:', spec)
    print('targeted placements:', dict(tallies))
    assert len(nonzero_twomatch) == 12 and all(q in allowed for _,q in nonzero_twomatch)
    for n,q in sorted(nonzero_twomatch):
        print('two edges surviving line/vector:', n, ''.join(map(str,q)))


if __name__ == '__main__':
    main()
