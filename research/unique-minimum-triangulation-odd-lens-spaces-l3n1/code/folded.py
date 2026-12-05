#!/usr/bin/env python3
"""Exact F3 cocycle + canonical folded-surface CW counts (Regina 7.4.1)."""
import argparse
from collections import Counter
from itertools import combinations
import json
import regina

PAIRS = tuple(combinations(range(4), 2))


def coboundaries(tri):
    """Oriented triangle boundaries in global edge coordinates."""
    m = tri.countEdges()
    rows = []
    for f in tri.triangles():
        row = [0] * m
        for i in range(3):
            p = f.edgeMapping(i)
            assert {p[0], p[1]} == set(range(3)) - {i}
            row[f.edge(i).index()] += (-1)**i * (1 if p[0] < p[1] else -1)
        rows.append(row)
    return rows


def mod3_kernel(rows, m):
    a = [[u % 3 for u in row] for row in rows]
    pivots = []
    for j in range(m):
        i = len(pivots)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        a[i] = [(a[i][j] * u) % 3 for u in a[i]]
        for k in range(len(a)):
            if k != i and a[k][j]:
                a[k] = [(b - a[k][j]*v) % 3 for b, v in zip(a[k], a[i])]
        pivots.append(j)
    basis = []
    for j in sorted(set(range(m)) - set(pivots)):
        x = [int(k == j) for k in range(m)]
        for i, p in enumerate(pivots):
            x[p] = -a[i][j] % 3
        assert all(sum(b*v for b,v in zip(row,x)) % 3 == 0 for row in rows)
        basis.append(x)
    return basis


def folded(tri, detail=False):
    assert tri.isValid() and tri.isClosed() and tri.isOrientable()
    assert tri.countVertices() == 1 and tri.isConnected()
    basis = mod3_kernel(coboundaries(tri), tri.countEdges())
    assert len(basis) == 1
    phi = basis[0]
    local = [Counter() for _ in phi]
    tet_types, face_types = Counter(), Counter()
    memberships = []
    for t in tri.tetrahedra():
        # Check the cocycle also in the abstract tetrahedron's coordinates.
        val = {}
        zero_edges = []
        for i, (a,b) in enumerate(PAIRS):
            e = t.edge(i).index()
            p = t.edgeMapping(i)
            assert {p[0], p[1]} == {a,b}
            val[a,b] = phi[e] * (1 if p[0] < p[1] else -1)
            if phi[e] == 0:
                zero_edges.append(e)
        assert all((val[a,b]+val[b,c]-val[a,c]) % 3 == 0
                   for a,b,c in combinations(range(4), 3))
        kind = {2:1, 3:2, 6:3, 1:4}[len(zero_edges)]
        for e in zero_edges:
            local[e][kind] += 1
        tet_types[kind] += 1
        memberships.append(kind)
    for f in tri.triangles():
        face_types[sum(phi[f.edge(i).index()] != 0 for i in range(3))] += 1
    a,b,c,d = (tet_types[i] for i in range(1,5))
    even = phi.count(0)
    assert face_types[1] == 0 and face_types[0] * 2 == b+4*c
    assert face_types[3] * 2 == 2*d  # branch vertices in faces
    # A non-monochromatic nonsingular face supplies one arc; a branch face
    # supplies three. A type-4 tetrahedron supplies one branch interval and
    # three 2-cells. Count cells even in the presence of self-identifications.
    v = len(phi)-even+face_types[3]
    e = face_types[2]+3*face_types[3]+d
    f = a+b+3*d
    chi = v-e+f
    assert chi == 1-even+b//2+c and b % 2 == 0
    quad_only = sum(set(l) == {1} for l in local)
    weights6 = {1:3,2:5,3:4,4:6}
    surplus6 = sum(sum(weights6[k]*n for k,n in l.items()) -
                   (0 if set(l)=={1} else 18) for l in local if l)
    assert surplus6 == 6*(tri.size()-3+3*(chi+quad_only))
    out = dict(sig=tri.isoSig(), t=tri.size(), types=[a,b,c,d], even=even,
               cw=[v,e,f], chi=chi, quad_only=quad_only, surplus6=surplus6,
               odd_faces=face_types[3])
    if detail:
        out.update(phi=phi, tet_types=memberships, face_types=face_types,
                   even_edge_incidence=[dict(l) for l in local])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spaces', nargs='+', help='p,q or an isomorphism signature')
    ap.add_argument('--detail', action='store_true')
    args = ap.parse_args()
    for spec in args.spaces:
        if ',' in spec:
            p,q = map(int,spec.split(','))
            tri = regina.LensSpace(p,q).construct()
            assert tri.homology().rank() == 0
            assert tri.homology().countInvariantFactors() == 1
            assert int(str(tri.homology().invariantFactor(0))) == p
        else:
            tri = regina.Triangulation3.fromIsoSig(spec)
        out = folded(tri, args.detail)
        assert folded(regina.Triangulation3.fromIsoSig(out['sig'])) == folded(tri)
        print(json.dumps(dict(input=spec,**out),sort_keys=True))


if __name__ == '__main__':
    main()
