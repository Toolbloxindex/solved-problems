"""Exact check of Wong, arXiv:2512.23198v1, Definitions 1.1 and 1.5."""

from famed import (QQ, diagonal_matrix, identity_matrix, matrix, face_matrices,
                   face_lists, holonomy, orientation, apply_order, orders,
                   shape_manifold, strict_angles, geometry, marked_isometry, encode,
                   decode)
from probe import TARGETS, emit
import argparse
import json
from pathlib import Path
from time import process_time
import regina
import snappy


def meridian_witness(m, a, b, mu_slope, coefficients):
    n = m.num_tetrahedra()
    equations = m.gluing_equations()
    mu = mu_slope[0] * equations[n, :] + mu_slope[1] * equations[n + 1, :]
    g, gp, gpp = (mu[:, i::3] for i in (0, 2, 1))
    row_mu = (g - gp).augment(gpp - gp)
    extended = a.augment(b).change_ring(QQ)
    target = matrix(QQ, 1, list(coefficients)).augment(matrix(QQ, 1, n))
    for sign in (1, -1):
        try:
            weights = extended.solve_left(target - sign * row_mu)
        except ValueError:
            continue
        if weights * extended == target - sign * row_mu:
            return {'meridian_sign': sign, 'n1': str(weights[0, -1]),
                    'row_weights': [str(x) for x in weights.row(0)]}
    return None


def check(ordered, m, overall, mu, longitude):
    n = ordered.size()
    c, x0 = face_matrices(face_lists(ordered))
    k = 2 * n
    eye = identity_matrix(QQ, k)
    reduced = c.change_ring(QQ).augment(eye).rref()
    rr = reduced[:, :k]
    e1 = reduced[:, k:]
    pivots = rr.pivots()
    r = len(pivots)
    d = k - r
    a, b, _ = holonomy(m, longitude)
    a, b = a.change_ring(QQ), b.change_ring(QQ)
    s = b.rank()
    result = {'face_nullity': d, 'edge_nullity': n - s, 'has_meridian': False}
    if n - s != 2 * d or s == 0:
        return result

    # E2: preimages of the first r standard vectors, then a kernel basis.
    free = [j for j in range(k) if j not in pivots]
    basis = eye.matrix_from_columns(pivots)
    kernel = eye.matrix_from_columns(free) - basis * rr[:r, free]
    e2 = basis.augment(kernel)
    if e1 * c * e2 != identity_matrix(QQ, r).block_sum(matrix(QQ, d, d)):
        raise ValueError('Incorrect rank normal form')
    sign = diagonal_matrix(QQ, [overall * p for p in orientation(ordered)])
    fb = matrix(QQ, n, n).stack(sign)
    face_right = x0 * e2
    face_left = e1 * fb
    constraint = face_right[:, r:].transpose().stack(face_left[r:, :])
    q = face_right[:, :r] * face_left[:r, :]
    q = q + q.transpose() + (sign + identity_matrix(QQ, n)) / 2

    nz = b.augment(a)
    re = nz.augment(identity_matrix(QQ, n)).rref()
    reduced_nz = re[:, :2*n]
    e = re[:, 2*n:]
    eb = reduced_nz[:s, :n]
    ea = reduced_nz[s:, n:]
    match3 = ea.rref() == constraint.rref()
    dual = eb.augment(eb * q).stack(matrix(QQ, n-s, n).augment(ea))
    match4 = dual.rref() == reduced_nz
    independent_longitude = all(x == 0 for x in e[s:, -1].list())
    result.update(row_equivalence_3=match3, row_equivalence_4=match4,
                  independent_longitude=independent_longitude)
    if not (match3 and match4 and independent_longitude):
        return result
    # Lower rows of E have zero longitude coefficient, so E' in (1.8)
    # has the same last column as E. Read the coefficients at pivot columns.
    coefficients = [QQ(0)] * n
    for i, j in enumerate(eb.pivots()):
        coefficients[j] = -2 * e[i, -1]
    result['meridian'] = meridian_witness(m, a, b, mu, coefficients)
    witness = result['meridian']
    result['has_meridian'] = bool(witness and witness['n1'] == '0'
                                  and witness['meridian_sign'] == 1)
    return result


def certify(original, ordered, overall, marking=None):
    m = shape_manifold(ordered, overall)
    marking = marking or marked_isometry(original, m)
    p = marking['maps'][0]
    conditions = check(ordered, m, overall, p['meridian'], p['longitude'])
    if not conditions['has_meridian']:
        return None, conditions
    boxes = geometry(m)
    if not boxes:
        return None, conditions
    return {'triangulation': encode(ordered), 'size': ordered.size(),
            'orientation': overall, 'generalized': conditions, 'geometry': boxes,
            'marking': marking, 'angles': strict_angles(ordered)}, conditions


def search(name, limit):
    t0 = process_time()
    original = snappy.Manifold(name)
    tri = regina.Triangulation3(original)
    # The original SnapPy tetrahedra are coherently oriented. Under relabelling
    # the parity of the first permutation chooses the same global orientation.
    counts = {}
    tested = 0
    for ranks in orders(tri):
        if tested >= limit:
            break
        tested += 1
        ordered = apply_order(tri, ranks)
        overall = regina.Perm4(*ranks[0]).sign()
        m = shape_manifold(ordered, overall)
        # Exact combinatorial isomorphisms suffice here because the root is
        # unchanged, with all gluing permutations related by a vertex relabel.
        p = None
        for iso in original.isomorphisms_to(m):
            cusp = iso.cusp_maps()[0]
            slope = tuple(map(int, m.homological_longitude()))
            if cusp.det() != 1 or tuple(cusp[i,1] for i in range(2)) not in (
                    slope, tuple(-x for x in slope)):
                continue
            p = tuple(int(cusp[i,0]) for i in range(2)), tuple(int(cusp[i,1]) for i in range(2))
            break
        if p is None:
            raise ValueError('Original branching could not be marked')
        result = check(ordered, m, overall, *p)
        key = str(tuple(result.get(f) for f in ('face_nullity', 'edge_nullity',
                  'row_equivalence_3', 'row_equivalence_4', 'independent_longitude', 'has_meridian')))
        counts[key] = counts.get(key, 0) + 1
        if result['has_meridian']:
            proof, _ = certify(original, ordered, overall)
            if proof:
                emit({'name': name, 'certificate': proof, 'ranks': ranks})
                break
    emit({'generalized_summary': name, 'tested': tested, 'counts': counts,
          'cpu_s': process_time() - t0})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name', choices=('K7a1', 'K4a1', 'replay', *TARGETS))
    parser.add_argument('--limit', type=int, default=128)
    parser.add_argument('--record', type=Path)
    args = parser.parse_args()
    if args.name == 'replay':
        record = json.loads(args.record.read_text())
        tri = decode(record['certificate']['triangulation'])
        proof, _ = certify(snappy.Manifold(record['name']), tri,
                           record['certificate']['orientation'])
        if json.loads(json.dumps(proof)) != record['certificate']:
            raise ValueError('Generalized FAMED certificate replay differs')
        emit({'replay': record['name'], 'outcome': 'certified', 'size': tri.size()})
    else:
        search(args.name, args.limit)


if __name__ == '__main__':
    main()
