#!/usr/bin/env python3
"""Exact certification of edges in origin-symmetric rational 4-polytopes.

Facet-intersection and independent polar-section algorithms. No third-party
software. Output vertex indices are zero based. Global positive rescaling of
input coordinates to integers does not change the face lattice.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import lcm
import time
from pathlib import Path


def moment(s):
    q = 16 * s
    first = []
    for p in range(s):
        x, y = F(q*q - p*p, q*q + p*p), F(2*p*q, q*q + p*p)
        first.append((x, y, x*x*x - 3*x*y*y, 3*x*x*y - y*y*y))
    second = [(-y, x, v, -u) for x, y, u, v in first]  # rotation by pi/2
    return first + second + [tuple(-x for x in row) for row in first + second]


def integral(points):
    pts = [tuple(map(F, row)) for row in points]
    den = lcm(*(x.denominator for row in pts for x in row))
    return [tuple(int(x*den) for x in row) for row in pts]


def det3(a, b, c):
    return (a[0]*(b[1]*c[2] - b[2]*c[1]) - a[1]*(b[0]*c[2] - b[2]*c[0])
            + a[2]*(b[0]*c[1] - b[1]*c[0]))


def normal(a, b, c):
    return tuple((-1)**j*det3(a[:j]+a[j+1:], b[:j]+b[j+1:], c[:j]+c[j+1:])
                 for j in range(4))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def facets_edges(points):
    n = len(points)
    pairs = list(combinations(range(n), 2))
    dif = [[tuple(x-y for x, y in zip(b, a)) for b in points] for a in points]
    faces = set()
    full_dim = False
    for i, j, k, l in combinations(range(n), 4):
        a, b, c, d = normal(dif[i][j], dif[i][k], dif[i][l])
        if not (a or b or c or d):
            continue
        face = 0
        pos = neg = False
        for v, (w, x, y, z) in enumerate(dif[i]):
            e = a*w + b*x + c*y + d*z
            if e > 0:
                pos = True
            elif e < 0:
                neg = True
            else:
                face |= 1 << v
            if pos and neg:
                break
        full_dim |= pos or neg
        if pos != neg:
            faces.add(face)
    assert full_dim
    meet = [(1 << n)-1] * n
    for face in faces:
        for i in range(n):
            if face & (1 << i):
                meet[i] &= face
    assert all(m == (1 << i) for i, m in enumerate(meet)), 'input contains a nonvertex'
    edges = []
    for i, j in pairs:
        pair = (1 << i) | (1 << j)
        common = (1 << n)-1
        for face in faces:
            if pair & face == pair:
                common &= face
        if common == pair:
            edges.append((i, j))
    return edges, len(faces)


def polar_edge(points, i, j):
    """Solve c.x_i = c.x_j = 1, c.x_k < 1 otherwise.

    Find all vertices of the bounded closed region in two free variables.
    Strict feasibility iff the common tight set of those vertices is empty
    (average them). Rank-one endpoints cannot be edges for the input here.
    """
    x, y = points[i], points[j]
    for a, b in combinations(range(4), 2):
        d = x[a]*y[b] - y[a]*x[b]
        if d:
            break
    else:
        return False
    f, g = [k for k in range(4) if k not in (a, b)]
    base, u, v = [0]*4, [0]*4, [0]*4
    base[a], base[b] = y[b]-x[b], x[a]-y[a]
    u[a], u[b], u[f] = x[b]*y[f]-y[b]*x[f], y[a]*x[f]-x[a]*y[f], d
    v[a], v[b], v[g] = x[b]*y[g]-y[b]*x[g], y[a]*x[g]-x[a]*y[g], d
    sign = 1 if d > 0 else -1
    lines = []
    for k, z in enumerate(points):
        if k in (i, j):
            continue
        A, B, C = sign*dot(u,z), sign*dot(v,z), sign*(d-dot(base,z))
        if A or B:
            lines.append((A,B,C))
        elif C <= 0:  # constant false or always tight
            return False
    common = (1 << len(lines))-1
    for (A,B,C), (J,K,L) in combinations(lines,2):
        D = A*K-B*J
        if not D:
            continue
        X, Y = C*K-B*L, A*L-C*J
        if D < 0:
            X, Y, D = -X, -Y, -D
        tight = 0
        for t, (M,N,O) in enumerate(lines):
            value = M*X+N*Y-O*D
            if value > 0:
                break
            if not value:
                tight |= 1 << t
        else:
            common &= tight
            if not common:
                return True
    return False


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument('--moment', type=int)
    g.add_argument('--input', type=Path)
    p.add_argument('--both', action='store_true')
    p.add_argument('--write', type=Path)
    args = p.parse_args()
    rational = moment(args.moment) if args.moment else json.loads(args.input.read_text())['points']
    if args.moment:
        assert args.moment >= 2
    points = integral(rational)
    n = len(points)
    assert n >= 8 and len(set(points)) == n and all(len(z) == 4 for z in points)
    assert {tuple(-x for x in z) for z in points} == set(points)
    t = time.process_time()
    edges, nfacets = facets_edges(points)
    facet_time = time.process_time()-t
    print(f'n={n} facets={nfacets} edges={len(edges)} facet_cpu={facet_time:.6f}')
    if args.both:
        t = time.process_time()
        e2 = [(i,j) for i,j in combinations(range(n),2) if polar_edge(points, i, j)]
        assert edges == e2
        print(f'polar_cpu={time.process_time()-t:.6f}; exact edge sets agree')
    if args.moment:
        s = args.moment
        predicted = {(i,j) for i,j in combinations(range(n),2) if (i//s-j//s)%4 != 2}
        assert predicted <= set(edges) and len(predicted) == 6*s*s-2*s
        print(f'published construction guarantees {len(predicted)} edges; all verified')
    if args.write:
        args.write.write_text(json.dumps({'points': [[str(x) for x in z] for z in rational],
                                         'edges': edges, 'facets_count': nfacets}, indent=1)+'\n')


if __name__ == '__main__':
    main()
