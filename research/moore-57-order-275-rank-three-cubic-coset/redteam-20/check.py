#!/usr/bin/env python3
"""Check Stage 20 from the raw compressed matrices and polynomial functions."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import sys

CAMPAIGN = Path(__file__).resolve().parents[1]
ZERO = (0,) * 10


def dot(x, y):
    return sum(a * b for a, b in zip(x, y)) % 5


def translate(x, y, scale=1):
    return tuple((a + scale * b) % 5 for a, b in zip(x, y))


def det(rows):
    n = len(rows)
    total = 0
    for p in permutations(range(n)):
        term = (-1) ** sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        for i, j in enumerate(p):
            term *= rows[i][j]
        total += term
    return total % 5


def principal_pivots(b, size):
    from itertools import combinations
    for indices in combinations(range(10), size):
        if det([[b[i][j] for j in indices] for i in indices]):
            return indices
    raise AssertionError((size, b))


def image_data(b):
    image = {ZERO}
    for row in b:
        if row not in image:
            image = {translate(x, row, scale) for x in image for scale in range(5)}
    rank = {5**n: n for n in range(11)}[len(image)]
    return image, rank


def polynomial_checks():
    # Pack both histograms as base-64 digits. At most 50 paths occur,
    # so integer addition cannot carry between the bins.
    hist = {}
    roots = {}
    for a, p, ell, e in product(range(5), repeat=4):
        values = [(a*s**3 + p*s*s + ell*s + e) % 5 for s in range(5)]
        moment = -sum(v*v for v in values) % 5
        assert sum(values) % 5 == 0
        assert all((-sum((v-i*s)**2 for s, v in enumerate(values))) % 5 ==
                   (moment-2*i*a) % 5 for i in range(5))
        diffs = [(values[(s+1) % 5] - values[s]) % 5 for s in range(5)]
        assert sum(d*d for d in diffs) % 5 == a*a % 5
        if not (a or p):
            assert moment == 0
            continue
        if not a:
            roots.setdefault(moment, set()).add(p)
        packed = sum(1 << (6*(5*k + ((values[(s+h) % 5]-values[s])*inv) % 5))
                     for k, (h, inv) in enumerate(((1, 1), (2, 3))) for s in range(5))
        assert hist.setdefault((a, moment), packed) == packed
    hist[0, 0] = 0  # Affine charts are handled by counting missing bins.
    for a, p, ell, t in product(range(5), repeat=4):
        # Check the linear coefficient of the three leaf contributions
        # by extracting the degree-one coefficient from their values.
        f = lambda s: a*s**3 + p*s*s + ell*s + t
        values = [f(s) + f(s-2) + f(s+2) for s in range(5)]
        assert -sum(s**3*c for s, c in enumerate(values)) % 5 == (3*ell+4*a) % 5
    return hist, {0: (0,), **roots}


def check(placements):
    hist, roots = polynomial_checks()
    acceptable = {sum(n << (6*j) for j, n in enumerate(t))
                  for t in product((0, 5, 10), repeat=5)}
    table = Counter()
    ranks = Counter()
    mixed_pattern = Counter()
    degrees = [set() for _ in range(3)]
    input_cosets = {}
    quartic_low = Counter()

    for edges in range(3):
        data = (CAMPAIGN / f'data/stage13/all-{edges}.txt').read_text().splitlines()
        for line, raw in enumerate(data, 1):
            tag, key, *flat = raw.split()
            assert int(tag) == edges and len(key) == 40 and len(flat) == 100
            v = tuple(tuple(map(int, key[j:j+10])) for j in range(0, 40, 10))
            b = tuple(tuple((int(flat[10*i+j])-2*(i == j)) % 5
                            for j in range(10)) for i in range(10))
            assert all(b[i][j] == b[j][i] for i in range(10) for j in range(10))
            if any(max(row) > 2 for row in v[:2*edges]):
                continue
            image, rank = image_data(b)
            ranks[edges, rank] += 1
            if rank > 4:
                continue
            assert rank >= 3
            if edges == 2:
                indices = principal_pivots(b, rank)
                for coefs in product(range(5), repeat=rank):
                    q = tuple(sum(c*b[i][j] for c, i in zip(coefs, indices)) % 5
                              for j in range(10))
                    support = sum(bool(x) for x in q)
                    inverse = sum(c*q[i] for c, i in zip(coefs, indices)) % 5
                    if 0 < support <= 5 and not dot(q, q) and (rank == 3 or not inverse):
                        quartic_low[rank, support] += 1
            if rank != 3:
                continue
            outside = [row for row in v if row not in image]
            mixed_pattern[edges, len(outside)] += 1
            if outside:
                assert len(outside) == 4
                assert all(any(translate(row, outside[0], k) in image
                               for k in range(1, 5)) for row in outside)
            assert all(dot(x, y) == 0 for x in v for y in b + v)
            for order in (2, 3):
                labels = (1, order, 4, 5-order)
                weighted = tuple(dot(labels, column) for column in zip(*v))
                coset = {translate(weighted, x) for x in image}
                input_cosets[edges, line, order] = coset
                for a in coset:
                    cubic = sum(bool(x) for x in a)
                    assert not any(dot(a, row) for row in b + v)
                    for d in range(5):
                        if not d and any(int(flat[11*j]) > 8 for j in range(10)):
                            continue
                        offset = translate(ZERO, a, 2*d)
                        if d:
                            offset = translate(offset, v[labels.index(d)], 2*d*d)
                        for x in image:
                            m = translate(x, offset)
                            packed = 0
                            quadratic = 0
                            for ai, mi in zip(a, m):
                                entry = hist.get((ai, mi))
                                if entry is None:
                                    break
                                packed += entry
                                quadratic += not ai and bool(mi)
                            else:
                                if cubic + quadratic < 5:
                                    continue
                                low = packed & ((1 << 30)-1)
                                if low != packed >> 30 or low not in acceptable:
                                    continue
                                if not cubic and not any(
                                    all(dot(row, p) == 0 for row in b)
                                    for p in product(*(roots[mi] for mi in m))
                                ):
                                    continue
                                table[edges, line, order, d, cubic, quadratic] += 1
                                degrees[edges].add((cubic, quadratic))

    expected = Counter()
    totals = {}
    transcript = (CAMPAIGN / 'data/stage20/coset-scan.txt').read_text().splitlines()
    for raw in transcript[1:]:
        fields = raw.split()
        if 'total' in fields:
            totals[tuple(map(int, fields[:3]))] = int(fields[-1])
        else:
            *key, count = map(int, fields)
            expected[tuple(key)] = count
    assert table == expected
    assert totals == {key: sum(n for k, n in table.items() if k[:3] == key)
                      for key in input_cosets}
    assert not quartic_low
    print('post-cap ranks:', sorted(ranks.items()), flush=True)
    print('rank-three mixed rows outside image:', sorted(mixed_pattern.items()))
    print('rank-three nonzero cells and pairs:', len(table), sum(table.values()))
    for edges, pairs in enumerate(degrees):
        print('rank-three degree pairs:', edges, sorted(pairs))
        assert all(c + q == 5 or c + q >= 8 for c, q in pairs)
        if edges:
            assert all(c == 0 for c, q in pairs if c + q == 5)
    assert all(c >= 4 and (c != 4 or q == 6) for c, q in degrees[2])

    prior = Counter()
    projections = set()
    for raw in placements.read_text().splitlines():
        line, order, *coefs = map(int, raw.split())
        a = tuple(coefs[2::3])
        coset = input_cosets.get((2, line, order))
        if coset is not None:
            assert a not in coset
            prior[line, order] += 1
            projections.add((line, order, a))
    assert sum(prior.values()) == 28640 and len(projections) == 160
    print('previous two-edge rank-three placements and projected vectors:', 28640, 160)
    print('two-edge quartic supports 1 through 5:', dict(quartic_low))


if __name__ == '__main__':
    check(Path(sys.argv[1]))
