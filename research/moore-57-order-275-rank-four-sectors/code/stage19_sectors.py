#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Rank-four mixed rows, inverse forms and degree-at-most-three tests."""
from collections import Counter
from itertools import product
import sys

from stage17_quartic import MATRICES, matrices
from stage17_image import dot, preimage, reduction


def shifted(a, b, scale):
    return tuple((x + scale*y) % 5 for x, y in zip(a, b))


def inverse_form(x, pivots):
    lift = preimage(x, pivots)
    assert lift is not None
    return dot(x, lift)


def span(pivots):
    return tuple(tuple(sum(c*row[j] for c, (_, row, _) in zip(coeffs, pivots)) % 5
                       for j in range(10))
                 for coeffs in product(range(5), repeat=len(pivots)))


def derivative_histograms(a, m):
    if a == 0:
        return (int(m != 0),)*10
    linear = m * pow(2*a % 5, -1, 5) % 5
    counts = []
    for h in (1, 2):
        data = Counter((a*((s+h)**3-s**3) * pow(h, -1, 5) + linear) % 5
                       for s in range(5))
        counts.extend(data[d] for d in range(5))
    return tuple(counts)


HISTS = {(a, m): derivative_histograms(a, m) for a in range(5) for m in range(5)}


def derivative_cover(a, m):
    bins = tuple(map(sum, zip(*(HISTS[x] for x in zip(a, m)))))
    # The five-slope affine contribution supplies multiples of five equally in both steps.
    return bins[:5] == bins[5:] and all(n <= 10 and n % 5 == 0 for n in bins[:5])


def square_root_in_kernel(m, b):
    roots = ({0: (0,), 1: (1, 4), 4: (2, 3)}[x] for x in m)
    return any(all(dot(row, p) == 0 for row in b) for p in product(*roots))


def matrix_data():
    for edges, line, b, v in matrices():
        pivots = reduction(b)
        if len(pivots) != 4 or any(max(row) > 2 for row in v[:2*edges]):
            continue
        yield edges, line, b, v, pivots


def moment_forms(a, m, v, indices, pivots):
    forms = []
    for d in range(5):
        x = shifted(m, a, -2*d)
        if d:
            x = shifted(x, v[indices.index(d)], -2*d*d)
        forms.append(inverse_form(x, pivots))
    return tuple(forms)


def maxdiagonal(edges, line):
    cols = (MATRICES / f'all-{edges}.txt').read_text().splitlines()[line-1].split()[2:]
    return max(int(cols[11*j]) for j in range(10))


def all_profiles():
    print('edges matrix row1_label mixed_pass all_rows_in_image')
    survivors = []
    for edges, line, b, v, pivots in matrix_data():
        points = span(pivots)
        all_in = all(preimage(row, pivots) is not None for row in v)
        for order in (2, 3):
            indices = (1, order, 4, 5-order)
            passes = all(preimage(shifted(v[0], row, -d), pivots) is not None
                         for row, d in zip(v[1:], indices[1:]))
            print(edges, line, order, int(passes), int(all_in))
            if passes:
                assert all_in
                survivors.append((edges, line, b, v, pivots, points, indices))
    print('edges matrix row1_label cubics quadratics profile_125 profile_85 chart_pairs')
    for edges, line, b, v, pivots, points, indices in survivors:
        maxdiag = maxdiagonal(edges, line)
        counts = Counter()
        for a in points:
            ca = sum(x != 0 for x in a)
            for m in points:
                if any(x == 0 and y not in (0, 1, 4) for x, y in zip(a, m)):
                    continue
                cq = sum(x == 0 and y != 0 for x, y in zip(a, m))
                if ca + cq < 5 or not derivative_cover(a, m):
                    continue
                if ca == 0 and not square_root_in_kernel(m, b):
                    continue
                forms = moment_forms(a, m, v, indices, pivots)
                ok_125 = int(forms[0] == 4 and maxdiag <= 8)
                ok_85 = forms[1:].count(0)
                if ca == 0:
                    assert cq == 5 and len(set(m) - {0}) == 1
                    assert ok_125 == (edges == 2) and ok_85 == 2
                    if edges == 2:
                        zeros = {d for d in range(1, 5) if forms[d] == 0}
                        assert zeros in (set(indices[:2]), set(indices[2:]))
                counts[ca, cq, ok_125, ok_85] += 1
        for key, n in sorted(counts.items()):
            print(edges, line, indices[1], *key, n)


def exactly_five(path):
    rank4 = {n: (v, p, maxdiagonal(m, n)) for m,n,b,v,p in matrix_data() if m == 2}
    print('matrix moment_norms(d=0,1,2,3,4) matching_pair_delta85 placements')
    counts = Counter()
    for line in open(path, encoding='utf-8'):
        n, order, *coefs = map(int, line.split())
        if n not in rank4:
            continue
        v, p, maxdiag = rank4[n]
        indices = (1, order, 4, 5-order)
        polys = tuple(zip(coefs[::3], coefs[1::3], coefs[2::3]))
        a = tuple(f[2] for f in polys)
        assert not any(a) and sum(f[1] != 0 for f in polys) == 5
        m = tuple(f[1]**2 % 5 for f in polys)
        forms = moment_forms(a, m, v, indices, p)
        assert maxdiag <= 8 and forms[0] == 4
        zeros = tuple(d for d in range(1,5) if forms[d] == 0)
        assert zeros in [tuple(sorted(indices[:2])), tuple(sorted(indices[2:]))]
        assert sorted(forms) == [0, 0, 4, 4, 4]
        counts[n, forms, zeros] += 1
    assert sum(counts.values()) == 4800
    for (n, residues, zeros), count in sorted(counts.items()):
        print(n, ''.join(map(str, residues)), ''.join(map(str, zeros)), count)


if __name__ == '__main__':
    if len(sys.argv) == 1:
        all_profiles()
    else:
        assert len(sys.argv) == 2
        exactly_five(sys.argv[1])
