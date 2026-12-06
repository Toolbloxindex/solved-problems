"""Reproduce the published control and run bounded, logged triangulation searches."""

import argparse
from collections import Counter
import json
from pathlib import Path
import random
from time import perf_counter, process_time

import regina
import snappy

from famed import (apply_order, decode, encode, exact_check, face_lists, geometry,
                   marked_isometry, meridian_shift, orders, reduced_det,
                   shape_manifold, strict_angles)

TARGETS = ('K13a1017', 'K14a3125', 'K14a4490', 'K14n1207', 'K14n10807', 'K14n11640')
CONTROL_LABEL = 'K7a1 (9 tetrahedra after retriangulation)'


def emit(record):
    print(json.dumps(record, sort_keys=True), flush=True)


def certificate(original, ordered, overall):
    m = shape_manifold(ordered, overall)
    algebra = exact_check(ordered, m, overall)
    if not algebra['identity']:
        return None, 'identity_failed'
    boxes = geometry(m)
    if not boxes:
        return None, 'interval_failed'
    try:
        marking = marked_isometry(original, m)
    except ValueError:
        return None, 'marking_failed'
    p = marking['maps'][0]
    shift = meridian_shift(m, p['meridian'], p['longitude'])
    return {
        'triangulation': encode(ordered), 'size': ordered.size(),
        'orientation': overall, 'famed': algebra, 'geometry': boxes,
        'marking': marking, 'meridian_shift': shift, 'angles': strict_angles(ordered),
    }, 'certified' if shift['n1'] == '0' else 'meridian_shift'


def table_control(archive):
    expected = [
        ('K3a1', 2, 0), ('K4a1', 4, 4), ('K5a1', 4, 4), ('K5a2', 0, 0),
        ('K6a1', 14, 8), ('K6a2', 6, 6), ('K6a3', 6, 6), ('K7a1', 32, 0),
        ('K7a2', 20, 8), ('K7a3', 16, 2), ('K7a4', 4, 4), ('K7a5', 4, 4),
        ('K7a6', 8, 8), ('K7a7', 2, 0),
    ]
    for name, count, famed in expected:
        tri = regina.Triangulation3(snappy.Manifold(name))
        faces = face_lists(tri)
        n = f = 0
        strict = tri.hasStrictAngleStructure()
        for ranks in orders(tri):
            n += 1
            if strict and reduced_det(faces, ranks):
                ordered = apply_order(tri, ranks)
                f += exact_check(ordered, shape_manifold(ordered))['identity']
        if (n, f) != (count, famed):
            raise ValueError(f'Table 2 mismatch for {name}: {(n, f)} != {(count, famed)}')
        emit({'table_2': name, 'size': tri.size(), 'orders': n, 'famed': f})

    root = regina.open(str(archive))
    packet = root.findPacketLabel(CONTROL_LABEL)
    if not packet or not packet.isOrdered():
        raise ValueError('Missing ordered control packet')
    for orientation in (1, -1):
        proof, outcome = certificate(snappy.Manifold('K7a1'), packet, orientation)
        if outcome == 'certified':
            emit({'archive_control': CONTROL_LABEL, 'certificate': proof})
            return
    raise ValueError('Published control did not certify')


def visit(original, tri, stats, exhaustive):
    cpu = process_time()
    row = {'size': tri.size(), 'isosig': tri.isoSig(), 'degrees_le_2':
           sum(e.degree() <= 2 for e in tri.edges())}
    row['strict'] = tri.hasStrictAngleStructure()
    if not row['strict']:
        row['cpu'] = process_time() - cpu
        return row, None

    faces = face_lists(tri)
    row['nonsingular'] = 0
    best = None
    for ranks in orders(tri, forest=not exhaustive, stats=stats):
        if not reduced_det(faces, ranks):
            continue
        row['nonsingular'] += 1
        ordered = apply_order(tri, ranks)
        for orientation in (1, -1):
            evidence, outcome = certificate(original, ordered, orientation)
            stats[outcome] += 1
            if evidence:
                best = evidence
            if outcome in ('certified', 'interval_failed'):
                # Changing the branching cannot change geometric positivity.
                break
        if outcome in ('certified', 'interval_failed'):
            break
    row['cpu'] = process_time() - cpu
    return row, best


def neighbours(tri, max_size):
    """Finite 2–3/3–2 neighbourhood, with obstructing tetrahedra first."""
    flagged = {e.tetrahedron().index() for edge in tri.edges() if edge.degree() <= 2
               for e in edge.embeddings()}
    operations = []
    for dim in (1, 2):
        if dim == 2 and tri.size() >= max_size:
            continue
        for face in tri.faces(dim):
            if tri.hasPachner(face):
                touches = sum(e.tetrahedron().index() in flagged for e in face.embeddings())
                operations.append((-touches, dim, face.index()))
    for _, dim, i in sorted(operations):
        child = regina.Triangulation3(tri)
        if not child.pachner(child.face(dim, i)):
            raise ValueError('Expected legal Pachner move')
        yield child, (dim, i)


def diagram_seeds(original, trials):
    """Verified survivors must be marked-isometric to the original exterior."""
    random.seed(135017)
    snappy.set_rand_seed(135017)
    for i in range(trials):
        diagram = original.link()
        diagram.backtrack(1 + i % 4, prob_type_1=0, prob_type_2=0.5)
        diagram.simplify('level', type_III_limit=20)
        pd = diagram.PD_code()
        if len(diagram.link_components) != 1:
            raise ValueError('Expected one component')
        exterior = snappy.Link(pd).exterior()
        yield regina.Triangulation3(exterior), {'diagram_trial': i, 'pd': pd}


def search(name, *, radius, height, visits, beam, diagrams, seconds):
    cpu, wall = process_time(), perf_counter()
    original = snappy.Manifold(name)
    root = regina.Triangulation3(original)
    cap = root.size() + height
    seen = set()
    stats = Counter()
    frontier = [(root, [], {})]
    done = False
    layers = []
    for depth in range(radius + 1):
        start = perf_counter()
        next_frontier = []
        if depth == 0:
            frontier.extend((t, [], origin) for t, origin in diagram_seeds(original, diagrams))
        count = 0
        for tri, path, source in frontier:
            sig = tri.isoSig()
            if sig in seen:
                emit({'duplicate': sig, 'depth': depth, **source, 'path': path})
                continue
            if len(seen) >= visits or perf_counter() - wall >= seconds:
                done = True
                break
            seen.add(sig)
            count += 1
            # Reconstruct each node canonically so face indices in the path replay.
            canonical = regina.Triangulation3.fromIsoSig(sig)
            scratch = Counter()
            row, witness = visit(original, canonical, scratch, exhaustive=depth == 0)
            stats.update(scratch)
            row.update({'branching': dict(scratch), 'depth': depth, 'path': path, **source})
            emit(row)
            if witness:
                outcome = 'certified' if witness['meridian_shift']['n1'] == '0' else 'shifted'
                emit({'result': outcome, 'certificate': witness, 'path': path, 'source': source})
                if outcome == 'certified':
                    done = True
                    break
            rank = (not row['strict'], -row.get('nonsingular', 0),
                    row['degrees_le_2'], row['size'], sig)
            next_frontier.append((rank, canonical, path, source))
        layers.append({'depth': depth, 'visited': count, 'wall_s': perf_counter() - start})
        if done or depth == radius:
            break
        parents = sorted(next_frontier, key=lambda x: x[0])
        if beam:
            parents = parents[:beam]
        frontier = [
            (child, path + [[parent.isoSig(), *op]], src)
            for _, parent, path, src in parents
            for child, op in neighbours(parent, cap)
        ]
    emit({'summary': name, 'root': root.isoSig(), 'root_marked': original.triangulation_isosig(),
          'root_size': root.size(), 'tets_cap': cap, 'count': len(seen),
          'layers': layers, 'cpu_s': process_time() - cpu, 'wall_s': perf_counter() - wall,
          'branches': dict(stats), 'cpu_per_visit': (process_time() - cpu) / len(seen)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name', choices=('table', 'replay', 'K7a1', *TARGETS))
    parser.add_argument('--archive', type=Path, default=Path('.work/authors.rga'))
    parser.add_argument('--record', type=Path)
    parser.add_argument('--radius', type=int, default=2)
    parser.add_argument('--height', type=int, default=2)
    parser.add_argument('--visits', type=int, default=300)
    parser.add_argument('--beam', type=int, default=12)
    parser.add_argument('--diagrams', type=int, default=0)
    parser.add_argument('--seconds', type=float, default=120)
    args = parser.parse_args()
    if args.name == 'table':
        table_control(args.archive)
    elif args.name == 'replay':
        if args.record is None:
            parser.error('replay requires --record')
        record = json.loads(args.record.read_text())
        tri = decode(record['certificate']['triangulation'])
        proof, outcome = certificate(snappy.Manifold(record['name']), tri,
                                     record['certificate']['orientation'])
        if outcome != 'certified' or json.loads(json.dumps(proof)) != record['certificate']:
            raise ValueError('Certificate replay differs')
        emit({'replay': record['name'], 'outcome': outcome, 'size': tri.size()})
    else:
        search(args.name, radius=args.radius, height=args.height, visits=args.visits,
               beam=args.beam, diagrams=args.diagrams, seconds=args.seconds)


if __name__ == '__main__':
    main()
