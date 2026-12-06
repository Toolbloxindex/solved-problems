"""Cross-check generalized FAMED using pivot minors and annihilators.

This is a second algebra computation. Both runs use SnapPy's gluing and
peripheral data, Regina's triangulation API and Sage rational arithmetic.
"""

import json
from pathlib import Path

from famed import (QQ, matrix, identity_matrix, diagonal_matrix, decode,
                   snappy, regina, geometry, shape_manifold)


def close(n, c, signs, a, b, mu):
    # Construct a sparse generalized inverse P from a pivot minor of C.
    cols = list(c.pivots())
    rows = list(c[:, cols].transpose().pivots())
    r = len(cols)
    if len(rows) != r:
        raise ValueError('Pivot minor not square')
    sub = c[rows, cols].inverse()
    p = matrix(QQ, 2*n, 2*n)
    for i, j in enumerate(cols):
        for k, ell in enumerate(rows):
            p[j, ell] = sub[i, k]
    if c*p*c != c:
        raise ValueError('Bad generalized inverse')
    x0, fmat = signs
    im = identity_matrix(QQ, 2*n) - p*c
    lm = identity_matrix(QQ, 2*n) - c*p
    face_constraints = (x0*im).transpose().stack(lm*fmat)
    q = x0*p*fmat
    orient_e = fmat[n:, :]
    q = q + q.transpose() + (orient_e + identity_matrix(QQ, n))/2

    # Row spaces via the annihilator of B; no augmented RREF of [B|A].
    left = b.left_kernel().basis_matrix()
    constraints = left * a
    if left.nrows() != 2*(2*n-r) or left.nrows() >= n:
        raise ValueError('Nullities disagree')
    if constraints.row_space() != face_constraints.row_space():
        raise ValueError('First row spaces disagree')
    if not all(x == 0 for x in left[:, -1].list()):
        raise ValueError('Longitude-dependent constraint')
    if b.augment(a).right_kernel() != b.augment(b*q).stack(
            matrix(QQ, left.nrows(), n).augment(constraints)).right_kernel():
        raise ValueError('Second row spaces disagree')

    # If e_l is in im B, its coordinates in the lexicographic pivot
    # columns of B determine the supported logarithmic holonomy row.
    piv = list(b.pivots())
    rhs = identity_matrix(QQ, n)[:, -1]
    pivots_solution = b[:, piv].solve_right(rhs)
    if b[:, piv]*pivots_solution != rhs:
        raise ValueError('No longitude coefficient vector')
    coeffs = matrix(QQ, 1, n)
    for j, value in zip(piv, pivots_solution.list()):
        coeffs[0, j] = -2 * value
    row = coeffs.augment(matrix(QQ, 1, n))
    edges = a[:-1, :].augment(b[:-1, :]).row_space()
    if (row-mu).row(0) not in edges:
        raise ValueError('Meridian row does not match modulo edge equations')
    return [2*n-r, left.nrows()]


def check(record):
    name = record['name']
    cert = record['certificate']
    original = snappy.Manifold(name)
    ordered = decode(cert['triangulation'])
    if not ordered.isOrdered() or ordered.isoSig() != original.triangulation_isosig(decorated=False):
        raise ValueError('Expected an ordered version of the original census triangulation')
    n = ordered.size()
    m = shape_manifold(ordered, cert['orientation'])
    # Pull signs from actual oriented relabellings. Use SnapPy gluing rows,
    # whose columns are on the oriented pairs 01, 02, 03.
    base = regina.Triangulation3(m)
    signs = [cert['orientation']] + [None]*(n-1)
    pending = [0]
    while pending:
        i = pending.pop()
        t = ordered.tetrahedron(i)
        for v in range(4):
            j = t.adjacentTetrahedron(v).index()
            next_sign = -signs[i] * t.adjacentGluing(v).sign()
            if signs[j] is None:
                signs[j] = next_sign
                pending.append(j)
            elif signs[j] != next_sign:
                raise ValueError('Inconsistent signs')
    if not base.isOriented():
        raise ValueError('Expected oriented gluing data')
    x = [matrix(QQ, n, 2*n) for _ in range(4)]
    for face in ordered.triangles():
        for emb in face.embeddings():
            x[emb.vertices()[3]][emb.tetrahedron().index(), face.index()] += 1
    c = (x[0]-x[1]+x[2]).stack(x[2]-x[3])
    f = matrix(QQ, n, n).stack(diagonal_matrix(QQ, signs))

    # Obtain the marking by direct isomorphism of the census and candidate,
    # rather than transporting it via the canonical retriangulation.
    slope = tuple(cert["marking"]["maps"][0]["longitude"])
    peripheral = cert['marking']['maps'][0]['matrix']
    m_slope = tuple(row[0] for row in peripheral)
    if not any(all(int(iso.cusp_maps()[0][i, j]) == peripheral[i][j]
                   for i in range(2) for j in range(2))
               for iso in original.isomorphisms_to(m)):
        raise ValueError('Original census marking does not replay combinatorially')
    if slope not in (tuple(m.homological_longitude()), tuple(-x for x in m.homological_longitude())):
        raise ValueError('Wrong homological longitude')
    raw = m.gluing_equations()
    edge_rows = [list(row) for row in raw.rows()[:n-1]]

    def row(s):
        return [s[0]*raw[n, j] + s[1]*raw[n+1, j] for j in range(3*n)]

    full = edge_rows + [row(slope), row(m_slope)]
    a = matrix(QQ, [[t[i]-t[i+2] for i in range(0, 3*n, 3)] for t in full])
    b = matrix(QQ, [[t[i+1]-t[i+2] for i in range(0, 3*n, 3)] for t in full])
    nulls = close(n, c, (x[0], f), a[:n, :], b[:n, :], a[-1:, :].augment(b[-1:, :]))
    boxes = geometry(m, bits=120)
    if not boxes:
        raise ValueError('120-bit hyperbolicity did not certify')
    minimum = min(QQ(row[2]) for row in boxes['shapes'])
    return {'name': name, 'nullities': nulls, 'meridian_shift': 0,
            'exact_marking': peripheral, 'shape_bits': 120,
            'minimum_imaginary_lower_bound': str(minimum)}


if __name__ == '__main__':
    records = json.loads(Path('data/witnesses.json').read_text())
    for record in records['generalized']:
        print(json.dumps(check(record), sort_keys=True), flush=True)
