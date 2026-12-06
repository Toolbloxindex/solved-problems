"""Replay the saved search paths and all positive certificates."""

import json
from pathlib import Path

from famed import decode, marked_isometry, regina, snappy
from generalized import certify
from probe import certificate
from recheck import check


def normalized(obj):
    return json.loads(json.dumps(obj))


def verify_path(record):
    path = record.get('path')
    if not path:
        return
    original = snappy.Manifold(record['name'])
    source = record.get('source', {})
    endpoint = original.triangulation_isosig(decorated=False)
    if 'pd' in source:
        # SnapPy can simplify a reconstructed PD exterior differently.
        # Check both exterior identifications and take the saved Pachner start.
        marked_isometry(original, snappy.Link(source['pd']).exterior())
        endpoint = path[0][0]
        saved = snappy.Manifold(endpoint)
        try:
            marked_isometry(original, saved)
        except ValueError:
            saved.reverse_orientation()
            marked_isometry(original, saved)
    for parent, face_dim, face_index in path:
        if parent != endpoint:
            raise ValueError(f'Pachner path source differs: {parent} != {endpoint}')
        tri = regina.Triangulation3.fromIsoSig(parent)
        if not tri.pachner(tri.face(face_dim, face_index)):
            raise ValueError('Saved Pachner move is illegal')
        endpoint = tri.isoSig()
    if endpoint != record['certificate']['triangulation']['isosig']:
        raise ValueError('Pachner path endpoint differs')


if __name__ == '__main__':
    data = json.loads(Path('data/witnesses.json').read_text())
    for method, records in data.items():
        for record in records:
            name = record['name']
            original = snappy.Manifold(name)
            cert = record['certificate']
            tri = decode(cert['triangulation'])
            verify_path(record)
            verifier = certificate if method == 'classical' else certify
            found, _ = verifier(original, tri, cert['orientation'])
            if normalized(found) != cert:
                raise ValueError(f'Differing certificate for {name} via {method}')
            if method == 'generalized':
                check(record)
            print(name, method, tri.size(), record['source_log'], flush=True)
