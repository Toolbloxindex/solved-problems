#!/usr/bin/env python3
"""Exhaustive forward enumeration and per-input disk decisions for P1S2."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
from itertools import permutations, product
import json
from math import factorial, prod
from pathlib import Path
import runpy
import time


CAMPAIGN = Path(__file__).resolve().parents[1]
METER = Path('/var/lib/conjecture-bridge-send/meter.json')
CORE = runpy.run_path(str(CAMPAIGN / 'code/cores.py'))
PORTS = runpy.run_path(str(CAMPAIGN / 'code/ports.py'))
DISK = runpy.run_path(str(CAMPAIGN / 'code/disk_benchmark.py'))
PAIRS = tuple((positive, negative) for positive in (1, 2, 3)
              for negative in (0, -1, -2, -3) if negative != -positive)


def budget(start, initial):
    if start is None:
        return
    while True:
        if time.time() >= start + 6 * 3600:
            raise SystemExit('Six-hour wall budget reached')
        now = json.loads(METER.read_text())['windows'][0]['remaining']
        if now <= initial - 4:
            raise SystemExit(f'Shared meter reached {now}; baseline was {initial}')
        with open('/proc/meminfo', encoding='ascii') as meminfo:
            available = next(int(line.split()[1]) for line in meminfo
                             if line.startswith('MemAvailable:'))
        if available >= 6 * 1024**2:
            return
        time.sleep(5)


def dump(path, value):
    with path.open('w', encoding='utf-8') as output:
        json.dump(value, output, sort_keys=True, separators=(',', ':'))
        output.write('\n')


def numbered_allocations(labels, boundaries, counts):
    """Factors of the global rank space, with the positive triangles numbered."""
    regions = tuple(map(frozenset, boundaries))
    groups = {}
    for label in (0, -1, -2, -3):
        vertices = [v for v, source in enumerate(labels) if source == label]
        options = []
        for placement in DISK['placements'](vertices, regions, counts):
            parts = [[v for v, f in placement if f == face] for face in range(1, len(regions))]
            options.extend(product(*(permutations(part) for part in parts)))
        assert len(set(options)) == len(options)
        groups[str(label)] = sorted(options)
    return groups


def prime_inputs(cores):
    """Record all colored fold-14 candidates, even when quotas fail."""
    core_rows = []
    cases = []
    for fold in cores['folds']:
        h = fold['h']
        for index, row in enumerate(fold['survivors']):
            record = {'h': h, 'core_index': index}
            core_rows.append(record)
            if max(row['inner_lengths']) < 12:
                record['outcome'] = 'all internal nontriangular faces have length 9'
                continue
            if h + row['min_positive_triangles'] > 10:
                record['outcome'] = 'interior negative spokes force score above 10'
                continue
            record['outcome'] = 'color and assign ports'
            colored = []
            record['colorings'] = colored
            vector = 0
            for expansion, (labels, boundaries) in enumerate(PORTS['expansions'](row['map'])):
                if len(labels) != 4 * h or len(boundaries[0]) != row['outer_length']:
                    raise ValueError('Incorrect core expansion size')
                assert sorted(map(len, boundaries[1:])) == row['inner_lengths']
                assert Counter(labels) == dict.fromkeys((0, -1, -2, -3), h)
                color = {'labels': labels, 'boundaries': boundaries, 'occupancies': []}
                colored.append(color)
                incident = defaultdict(list)
                for vertex, label in enumerate(labels):
                    incident[label].append(tuple(i for i, face in enumerate(boundaries)
                                                 if vertex in face))
                bounds = [range((2 * (len(face) // 3) - 1) // 3 + 1)
                          for face in boundaries[1:]]
                for counts in product(*bounds):
                    entry = {'counts': counts}
                    color['occupancies'].append(entry)
                    if sum(counts) < row['min_positive_triangles']:
                        entry['outcome'] = 'too few triangles for interior negative spokes'
                        continue
                    if h + sum(counts) > 10:
                        entry['outcome'] = 'score above 10'
                        continue
                    assignments = {str(label): PORTS['assignments'](tuple(sorted(ports)), counts)
                                   for label, ports in incident.items()}
                    entry['port_assignments'] = assignments
                    if not all(assignments.values()):
                        entry['outcome'] = 'impossible port quotas for a source label'
                        continue
                    entry['outcome'] = 'disk search'
                    entry['vector'] = vector
                    entry['labeled_global_inputs'] = (assignments['0'] ** 3
                        * prod(assignments[str(i)] ** 2 for i in (-1, -2, -3))
                        * prod(factorial(n) ** 9 for n in counts))
                    numbered = numbered_allocations(labels, boundaries, counts)
                    assert prod(len(numbered[str(source)]) for _, source in PAIRS) == entry['labeled_global_inputs']
                    faces = []
                    for face, size, groups in DISK['face_choices'](labels, boundaries, counts):
                        assert size in (1, 2)
                        faces.append({'face': face, 'boundary': boundaries[face],
                                      'triangles': size, 'options': [rows for _, rows in groups]})
                    cases.append({'key': (h, index, vector), 'expansion': expansion,
                                  'labels': labels, 'boundaries': boundaries,
                                  'labeled_global_inputs': entry['labeled_global_inputs'],
                                  'global_options_by_source': numbered,
                                  'occupancy': counts, 'faces': faces})
                    vector += 1
    return core_rows, cases


@lru_cache(maxsize=131072)
def tree_fits(branches):
    """Repeated boundary vertices retain an unordered group of spokes."""
    union = branches[0] | branches[1] | branches[2]
    signature = []
    while union:
        bit = union & -union
        union ^= bit
        signature.append(sum(1 << i for i, mask in enumerate(branches) if mask & bit))
    return DISK['word_matches'](tuple(signature))


@lru_cache(maxsize=32768)
def closed_gaps(support, width):
    positions = [i for i in range(width) if support & (1 << i)]
    return tuple(sum(1 << (i % width) for i in range(start, end + 1))
                 for start, end in zip(positions, positions[1:] + [positions[0] + width]))


@lru_cache(maxsize=131072)
def apart(first, second, width):
    return any(second & ~gap == 0 for gap in closed_gaps(first, width))


def decisions(face, check):
    """Decision bytes in lexicographic mixed-radix order of the nine port groups."""
    width = len(face['boundary'])
    bit = {v: 1 << i for i, v in enumerate(face['boundary'])}
    triangles = face['triangles']
    options = face['options']
    branches = []
    for i in (0, 3, 6):
        combined = []
        for choices in product(*options[i:i + 3]):
            combined.append(tuple(sum(bit[v] for v in column) for column in zip(*choices)))
        branches.append(combined)

    result = bytearray()
    if triangles == 1:
        for ((a,), (b,), (c,)) in product(*branches):
            result.append(0 if tree_fits((a, b, c)) else 1)
    else:
        for a, b, c in product(*branches):
            if len(result) % 32768 == 0:
                check()
            if not apart(a[0] | b[0] | c[0], a[1] | b[1] | c[1], width):
                result.append(2)
            else:
                result.append(0 if tree_fits((a[0], b[0], c[0]))
                              and tree_fits((a[1], b[1], c[1])) else 1)
    assert len(result) == prod(map(len, options))
    return result


def rank_choices(options, rank):
    selected = []
    for group in reversed(options):
        rank, i = divmod(rank, len(group))
        selected.append(tuple(group[i]))
    assert rank == 0
    return tuple(reversed(selected))


def used_ports(options, rank):
    return sum(1 << (3 * v + positive - 1)
               for (positive, _), vertices in zip(PAIRS, rank_choices(options, rank))
               for v in vertices)


def join(case, ranks):
    """Join disk solutions while respecting the one-use ports at shared vertices."""
    if not all(ranks):
        return {'candidates': 0, 'accepted': 0,
                'reason': 'a required disk has no embedding',
                'empty_faces': [i for i, rows in enumerate(ranks, 1) if not rows]}
    required = sum(1 << (3 * v + p - 1) for v, label in enumerate(case['labels'])
                   if v not in case['boundaries'][0] for p in (1, 2, 3) if label != -p)
    options = [face['options'] for face in case['faces']]
    masks = [[used_ports(groups, rank) for rank in rows] for groups, rows in zip(options, ranks)]
    accepted = sum(DISK['join_possible'](choice, required) for choice in product(*masks))
    return {'candidates': prod(map(len, ranks)), 'accepted': accepted}


def control_disks():
    """Explicit planar drawings and obstructions, with unique port options."""
    def face(name, ends, triangles):
        boundary = tuple(range(max(max(group) for group in ends) + 1))
        return {'name': name, 'triangles': triangles, 'boundary': boundary,
                'options': tuple((group,) for group in ends)}

    single = tuple((i,) for i in range(9))
    alternating = tuple((3 * (i % 3) + i // 3,) for i in range(9))
    separate = tuple((i, 9 + i) for i in range(9))
    nested = tuple((i if i < 1 else i + 9, 1 + i) for i in range(9))
    touching = tuple((0 if i == 0 else i + 8, (i + 1) % 9) for i in range(9))
    interleaved = tuple((2 * i, 2 * i + 1) for i in range(9))
    return [(face('one triangle, grouped', single, 1), True),
            (face('one triangle, alternating', alternating, 1), False),
            (face('two triangles, separate', separate, 2), True),
            (face('two triangles, one within a gap', nested, 2), True),
            (face('two triangles, one shared boundary vertex', touching, 2), True),
            (face('two triangles, alternating components', interleaved, 2), False)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--started', type=float)
    parser.add_argument('--baseline', type=float, default=90)
    args = parser.parse_args()
    def check():
        budget(args.started, args.baseline)
    check()
    output = args.output
    output.mkdir(parents=True, exist_ok=True)
    started_cpu = time.process_time()
    cores = CORE['enumerate_cores'](7)
    cores['reproduction'] = CORE['verify_bound'](cores)
    committed = json.loads((CAMPAIGN / 'data/cores-through-7.json').read_text())
    assert json.loads(json.dumps(cores)) == committed
    dump(output / 'cores.json', cores)
    accounting, cases = prime_inputs(cores)
    dump(output / 'port-accounting.json', accounting)
    assert len({tuple(case['key']) for case in cases}) == len(cases)
    dump(output / 'disk-inputs.json', cases)
    DISK['controls']()
    controls = []
    for face, expect in control_disks():
        witness = decisions(face, check)
        assert len(witness) == 1 and (witness[0] == 0) == expect
        controls.append({'name': face['name'], 'planar': not witness[0]})
    totals = []
    for case in cases:
        check()
        prefix = '-'.join(map(str, case['key']))
        ranks = []
        entries = []
        for face in case['faces']:
            outcomes = decisions(face, check)
            filename = f'{prefix}-{face["face"]}.bin.gz'
            (output / filename).write_bytes(gzip.compress(outcomes, compresslevel=6, mtime=0))
            accepted = [i for i, outcome in enumerate(outcomes) if outcome == 0]
            ranks.append(accepted)
            entries.append({'face': face['face'], 'trace': filename, 'inputs': len(outcomes),
                            'nonplanar_tree': outcomes.count(1), 'inseparable': outcomes.count(2),
                            'accepted': accepted})
        entry = {'key': case['key'], 'faces': entries, 'join': join(case, ranks)}
        totals.append(entry)
        print(case['key'], [(r['inputs'], len(r['accepted'])) for r in entries], entry['join'], flush=True)
    dump(output / 'decisions.json', {'cases': totals, 'controls': controls})
    print(f'Forward disk run CPU seconds: {time.process_time() - started_cpu:.3f}', flush=True)


if __name__ == '__main__':
    main()
