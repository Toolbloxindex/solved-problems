"""Rebind the archived independent raw-box reducer to r=5 and test the quotients."""

import argparse
from collections import Counter
import json
from pathlib import Path
import sys
import time
from types import ModuleType

sys.path.insert(0, str(Path(__file__).resolve().parent))
from boundary import ROOT, WIRES

METER = Path('/var/lib/conjecture-bridge-send/meter.json')


def load_python_block(path, name, replacements=()):
    source = path.read_text().split('```python\n', 1)[1].split('\n```', 1)[0]
    for first, last in replacements:
        assert source.count(first) == 1
        source = source.replace(first, last)
    module = ModuleType(name)
    module.__file__ = str(path)
    sys.modules[name] = module
    exec(compile(source, str(path), 'exec'), module.__dict__)
    return module


def diagram(r, n):
    signed_twists = (r + 1, -r, -r - 1, r, 2 * n)
    lengths = tuple(map(abs, signed_twists))
    zeros = [surface.V if length > 0 else surface.H for length in signed_twists]
    wires = {a: b for edge in WIRES for a, b in (edge, edge[::-1])}
    entries = []
    walk = []
    passages = [set() for _ in lengths]
    port = 0
    while True:
        entry = wires[port]
        entries.append(entry)
        box, corner = divmod(entry, 4)
        down = corner < 2
        passages[box].add(down)
        indices = range(lengths[box])
        walk.extend((box, i) for i in (indices if down else reversed(indices)))
        port = 4 * box + (corner ^ 2 ^ (lengths[box] % 2))
        if port == 0:
            break
        assert len(entries) < 10
    assert len(entries) == len(set(entries)) == 10
    assert set(Counter(walk).values()) == {2}
    for c in set(walk):
        first, second = [i for i, seen in enumerate(walk) if seen == c]
        assert (first - second) % 2 == 1
    assert [len(directions) for directions in passages] == [1, 1, 1, 1, 2]
    return lengths, zeros, 2*r + 1 + (lengths[-1] if n > 0 else 0), walk, entries


def checked_assembly(n):
    grades, d, e, local_degrees = reducer.assemble(n)
    upper = {degree: [local_degrees[state[-1]] for state, _ in basis]
             for degree, basis in grades.items()}
    for degree, heights in upper.items():
        h, q = degree
        for matrices, destination, drop in ((d, (h+1, q), 0), (e, (h-2, q+4), 2)):
            for i, image in enumerate(matrices[degree]):
                assert all(upper[destination][j] >= heights[i] - drop for j in image)
    return grades, d, e, upper


def local_paths(n):
    grades, d, e, upper = checked_assembly(n)

    def project_vector(vector, degree, cutoff):
        return {i: value for i, value in vector.items() if upper[degree][i] < cutoff}

    def differential(degree, cutoff):
        h, q = degree
        for i, column in enumerate(d.get(degree, [])):
            if upper[degree][i] < cutoff:
                yield i, project_vector(column, (h+1, q), cutoff)

    def homology(degree, cutoff):
        h, q = degree
        edges = dict(differential(degree, cutoff))
        indices = list(edges)
        boundaries = {}
        for _, vector in differential((h-1, q), cutoff):
            reducer.insert(vector, boundaries)
        span = boundaries.copy()
        representatives = []
        for compact in reducer.find_cycles(list(edges.values())):
            cycle = {indices[i]: value for i, value in compact.items()}
            original_size = len(span)
            reducer.insert(cycle.copy(), span)
            if len(span) > original_size:
                representatives.append(cycle)
        return representatives, boundaries

    def path(source, cutoff):
        s, q = source
        vectors, _ = homology(source, cutoff)
        ranks = [len(vectors)]
        for step in (1, 2):
            destination = (s - 2*step, q + 4*step)
            vectors = [project_vector(reducer.compose(e.get((s-2*(step-1), q+4*(step-1)), []), v),
                                      destination, cutoff - 2*step) for v in vectors]
            _, boundaries = homology(destination, cutoff - 2*step)
            before = len(boundaries)
            for v in vectors:
                reducer.insert(v.copy(), boundaries)
            ranks.append(len(boundaries) - before)
        return ranks

    k = -2*n
    observed = {}
    for s in range(-2, 4):
        # For a_5 = -1, the three moving cutoffs are s+2, s and s-2.
        full = path((s, -2*s), k + 5)
        quotient = path((s, -2*s), s + 2)
        assert full == quotient
        observed[s] = full
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--deadline', required=True, type=int)
    parser.add_argument('--start-meter', required=True, type=float)
    args = parser.parse_args()

    def budget():
        status = next(line for line in (ROOT / 'PLAN.md').read_text().splitlines() if line.startswith('status:'))
        remaining = json.loads(METER.read_text())['windows'][0]['remaining']
        assert status == 'status: active' and time.time() < args.deadline and args.start_meter - remaining < 3

    records = {row['n']:row for row in map(json.loads,
               (ROOT / 'data/stage6-tangle.jsonl').read_text().splitlines())}
    print('port traces by parity:', [diagram(r, -1)[-1] for r in (4, 5)], flush=True)
    boundary_paths = []
    for n in (-1, -2, -3, -4, 1, 3):
        budget()
        actual = reducer.calculate(n)
        expected = records[-abs(n)]['paths']
        if n > 0:
            by_degree = {(h, q): (dim, e, e2) for h, q, dim, e, e2 in expected}
            expected = sorted([-h, -q, dim, by_degree.get((h+2, q-4), (0,0,0))[1],
                               by_degree.get((h+4, q-8), (0,0,0))[2]] for h, q, dim, _, _ in expected)
        assert actual['paths'] == expected
        print(f"n={n}: all {len(expected)} bidegrees agree, {actual['chain_dimension']} chain generators", flush=True)
        if n in (-3, -4):
            boundary_paths.append(local_paths(n))
    assert len(boundary_paths) == 2 and boundary_paths[0] == boundary_paths[1]
    print('full, quotient and k=6 -> 8 diagonal-zero [dim, E, E^2] paths:', boundary_paths[0])


surface = load_python_block(ROOT / 'redteam-r4-srrt3/REDTEAM.md', 'srrt3_core')
reducer = load_python_block(ROOT / 'redteam-r4-order-srrt5/REDTEAM.md', 'srrt5_raw', (
    ('    length, zero, negatives, walk = diagram(n)',
     '    length, zero, negatives, walk, _ = figure2_diagram(5, n)'),
    ('    return graded, matrices(False), matrices(True)',
     '    return graded, matrices(False), matrices(True), [term[1] for term in local[-1][0]]'),
    ('    grades,d,e = assemble(n)', '    grades,d,e,_ = assemble(n)'),
))
reducer.figure2_diagram = diagram

if __name__ == '__main__':
    main()
