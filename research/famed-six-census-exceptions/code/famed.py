"""Exact branching and FAMED tests, plus certified geometry and peripheral maps.

Definitions: Ben Aribi–Guilloux–Wong, arXiv:2512.17437v1 §§2.2–2.5;
SnapPy shape-column convention cross-checked against Guilloux's NZ_data.py.
"""

from itertools import combinations, permutations
from collections import Counter
import math

import sage.all
from sage.all import QQ, ZZ, diagonal_matrix, identity_matrix, matrix
import regina
import snappy


VERTICES = tuple(range(4))
EDGES = tuple(combinations(VERTICES, 2))
RANKINGS = tuple(permutations(VERTICES))


def face_lists(tri):
    return [tuple(t.triangle(v).index() for v in VERTICES) for t in tri.tetrahedra()]


def order_domains(tri):
    """For each tet, derive admissible relabellings as global edge bitmasks."""
    domains = []
    for t in tri.tetrahedra():
        edges = []
        for u, v in EDGES:
            index = regina.Edge3.edgeNumber[u][v]
            mapping = t.edgeMapping(index)
            edges.append((1 << t.edge(index).index(), mapping[0] == u))
        options = []
        faces = tuple(t.triangle(v).index() for v in VERTICES)
        for ranks in RANKINGS:
            positive = negative = 0
            for (u, v), (bit, natural) in zip(EDGES, edges):
                if (ranks[u] < ranks[v]) == natural:
                    positive |= bit
                else:
                    negative |= bit
            if positive & negative:
                continue
            # Bottom row of C after relabelling: e_face(2) - e_face(3).
            pair = (faces[ranks.index(2)], faces[ranks.index(3)])
            options.append((positive, negative, ranks, pair))
        domains.append((edges, options))
    return domains


def orders(tri, *, forest=False, stats=None):
    """Exhaustive unless the optional exact singularity pruning is enabled."""
    domains = order_domains(tri)
    if stats is None:
        stats = Counter()
    # Sparse-first variable ordering with a preference for shared edge data.
    sequence = []
    used = 0
    remaining = set(range(len(domains)))
    while remaining:
        i = min(remaining, key=lambda j: (
            len({bit for bit, _ in domains[j][0] if not bit & used}),
            len(domains[j][1]), j,
        ))
        sequence.append(i)
        remaining.remove(i)
        for bit, _ in domains[i][0]:
            used |= bit
    relabel = [None] * len(sequence)
    components = list(range(2 * len(sequence)))

    def root(face):
        while components[face] != face:
            face = components[face]
        return face

    def visit(depth, pos, neg):
        if depth == len(sequence):
            stats['leaves'] += 1
            yield tuple(relabel)
            return
        i = sequence[depth]
        for p, q, ranks, (a, b) in domains[i][1]:
            if p & neg or q & pos:
                continue
            if forest:
                a, b = root(a), root(b)
                if a == b:
                    stats['forest_prunes'] += 1
                    continue
                components[b] = a
            relabel[i] = ranks
            yield from visit(depth + 1, pos | p, neg | q)
            if forest:
                components[b] = b

    yield from visit(0, 0, 0)


def apply_order(tri, ranks):
    relabel = regina.Isomorphism3(tri.size())
    for i, row in enumerate(ranks):
        relabel.setTetImage(i, i)
        relabel.setFacetPerm(i, regina.Perm4(*row))
    ordered = relabel(tri)
    if not ordered.isOrdered():
        raise ValueError('Relabelling did not produce an ordered triangulation')
    return ordered


def orientation(tri):
    signs = [0] * tri.size()
    signs[0] = 1
    pending = [0]
    while pending:
        i = pending.pop()
        tet = tri.tetrahedron(i)
        for face in VERTICES:
            j = tet.adjacentTetrahedron(face).index()
            sign = -signs[i] * tet.adjacentGluing(face).sign()
            if not signs[j]:
                signs[j] = sign
                pending.append(j)
            elif signs[j] != sign:
                raise ValueError('Inconsistent orientation')
    return signs


def face_matrices(faces):
    n = len(faces)
    x = [matrix(ZZ, n, 2 * n) for _ in VERTICES]
    for i, row in enumerate(faces):
        for v, f in enumerate(row):
            x[v][i, f] = 1
    c = (x[0] - x[1] + x[2]).stack(x[2] - x[3])
    return c, x[0]


def reduced_det(faces, ranks):
    """Eliminate equal-face variables imposed by the bottom n rows."""
    n = len(faces)
    ordered_faces = [tuple(row[r.index(v)] for v in VERTICES)
                     for row, r in zip(faces, ranks)]
    parents = list(range(2 * n))

    def root(i):
        while i != parents[i]:
            i = parents[i]
        return i

    for _, _, a, b in ordered_faces:
        a, b = root(a), root(b)
        if a == b:
            return 0
        parents[b] = a
    indices = {i: k for k, i in enumerate(i for i, p in enumerate(parents) if i == p)}
    upper = matrix(ZZ, n, n)
    for i, (a, b, c, _) in enumerate(ordered_faces):
        upper[i, indices[root(a)]] += 1
        upper[i, indices[root(b)]] -= 1
        upper[i, indices[root(c)]] += 1
    return int(upper.det())


def shape_manifold(ordered, overall=1):
    """Orient the SnapPea input while fixing the distinguished pair 01."""
    flips = [regina.Perm4() if s * overall == 1 else regina.Perm4(2, 3)
             for s in orientation(ordered)]
    relabel = regina.Isomorphism3(ordered.size())
    for i, flip in enumerate(flips):
        relabel.setTetImage(i, i)
        relabel.setFacetPerm(i, flip)
    spatial = relabel(ordered)
    m = snappy.Manifold(spatial)
    copy = regina.Triangulation3(m)
    for t in spatial.tetrahedra():
        u = copy.tetrahedron(t.index())
        for v in VERTICES:
            if (t.adjacentTetrahedron(v).index() != u.adjacentTetrahedron(v).index()
                    or t.adjacentGluing(v) != u.adjacentGluing(v)):
                raise ValueError('Unexpected SnapPea relabelling')
    return m


def holonomy(m, slope=None):
    n = m.num_tetrahedra()
    if slope is None:
        slope = tuple(map(int, m.homological_longitude()))
    if math.gcd(*slope) != 1:
        raise ValueError('Longitude is not primitive')
    if m.num_cusps() != 1 or m.homology().elementary_divisors() != [0]:
        raise ValueError('Expected an integral homology solid torus')
    eqs = m.gluing_equations()
    if eqs.nrows() != n + 2 or eqs.ncols() != 3 * n:
        raise ValueError('Unexpected gluing dimensions')
    longitude = slope[0] * eqs[n, :] + slope[1] * eqs[n + 1, :]
    # SnapPy columns on the pairs 01, 02, 03; in the paper z, z'', z'.
    full = eqs[:n - 1, :].stack(longitude)
    g, gp, gpp = (full[:, i::3] for i in (0, 2, 1))
    return g - gp, gpp - gp, slope


def exact_check(ordered, m, overall=1):
    n = ordered.size()
    c, x0 = face_matrices(face_lists(ordered))
    detc = int(c.det())
    if not detc:
        return {'det_face': 0, 'identity': False}
    a, b, slope = holonomy(m)
    detb = int(b.det())
    result = {'det_face': detc, 'det_edge': detb, 'longitude': slope,
              'identity': False}
    if not detb:
        return result

    lhs = b.change_ring(QQ).solve_right(a)
    d = matrix(ZZ, n, n).stack(identity_matrix(ZZ, n))
    core = x0 * c.change_ring(QQ).solve_right(d)
    e = diagonal_matrix(ZZ, [overall * s for s in orientation(ordered)])
    u = core * e
    result.update(identity=lhs == u + u.transpose() + (e + identity_matrix(ZZ, n)) / 2)

    return result


def strict_angles(tri):
    """Independently verify Regina's rational witness, in units of π."""
    proof = tri.strictAngleStructure()
    angles = [[QQ(str(proof.angle(i, j))) for j in range(3)] for i in range(tri.size())]
    if not all(sum(row) == 1 and min(row) > 0 for row in angles):
        raise ValueError('Invalid tetrahedral angle sums')
    for edge in tri.edges():
        total = sum(angles[e.tetrahedron().index()][min(e.edge(), 5 - e.edge())]
                    for e in edge.embeddings())
        if total != 2:
            raise ValueError('Invalid edge angle sum')
    return [[str(a) for a in row] for row in angles]


def geometry(m, bits=80):
    if any(not c['complete?'] for c in m.cusp_info()):
        raise ValueError('Expected complete cusps')
    ok, boxes = m.verify_hyperbolicity(bits_prec=bits)
    if not ok:
        return None
    if not all(z.imag().lower() > 0 for z in boxes):
        raise ValueError('Interval verification lacks positive shapes')

    def endpoints(interval):
        return [str(interval.lower().exact_rational()), str(interval.upper().exact_rational())]

    return {'bits': bits, 'shapes': [endpoints(z.real()) + endpoints(z.imag())
                                    for z in boxes]}


def marked_isometry(original, m, bits=100):
    """Certified canonical decompositions, followed by exact isomorphisms."""
    ref = original.canonical_retriangulation(verified=True, interval_bits_precs=[bits])
    cand = m.canonical_retriangulation(verified=True, interval_bits_precs=[bits])
    maps = []
    slope = tuple(map(int, m.homological_longitude()))
    for iso in ref.isomorphisms_to(cand):
        if list(iso.cusp_images()) != [0]:
            continue
        p = [[int(iso.cusp_maps()[0][i, j]) for j in range(2)] for i in range(2)]
        if p[0][0]*p[1][1] - p[0][1]*p[1][0] != 1:
            continue
        meridian = (p[0][0], p[1][0])
        longitude = (p[0][1], p[1][1])
        if longitude not in (slope, tuple(-x for x in slope)):
            continue
        maps.append({'matrix': p, 'meridian': meridian, 'longitude': longitude})
    if not maps:
        raise ValueError('No orientation-preserving marked exterior isomorphism')
    return {'original': ref.triangulation_isosig(), 'candidate': cand.triangulation_isosig(),
            'maps': sorted(maps, key=lambda x: x['matrix'])}


def encode(tri):
    sig, iso = tri.isoSigDetail()
    return {'isosig': sig, 'to_canonical': iso.tightEncoding()}


def decode(record):
    relabel = regina.Isomorphism3.tightDecoding(record['to_canonical']).inverse()
    return relabel(regina.Triangulation3.fromIsoSig(record['isosig']))


def meridian_shift(m, meridian, longitude):
    """Read n1 in Ben Aribi–Wong v2, Lemma 4.1, from exact row spans."""
    n = m.num_tetrahedra()
    a, b, _ = holonomy(m, longitude)
    coefficients = -2 * b.change_ring(QQ).inverse()[:, -1]
    equations = m.gluing_equations()
    mu = meridian[0] * equations[n, :] + meridian[1] * equations[n + 1, :]
    g, gp, gpp = (mu[:, i::3] for i in (0, 2, 1))
    row_mu = (g - gp).augment(gpp - gp)
    extended = a.augment(b).change_ring(QQ)
    target = coefficients.transpose().augment(matrix(QQ, 1, n))
    matches = []
    for sign in (1, -1):
        try:
            weights = extended.solve_left(target - sign * row_mu)
        except ValueError:
            continue
        if weights * extended != target - sign * row_mu:
            raise ValueError('Invalid meridian row-span witness')
        matches.append({'meridian_sign': sign, 'n1': str(weights[0, -1]),
                        'row_weights': [str(x) for x in weights.row(0)]})
    if len(matches) != 1:
        raise ValueError('Unexpected number of meridian shift solutions')
    return matches[0]
