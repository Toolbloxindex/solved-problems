"""Reconstruct triangle cover clauses from supports and explicit palettes."""
import argparse
from itertools import combinations, permutations
import json
from pathlib import Path


TRIANGLE = (0, 255, 3855)
POINTS = tuple(frozenset(i for i in range(12) if (x >> i) & 1) for x in range(4096))
MEDIAN = frozenset(i for i in range(12) if sum(i in POINTS[x] for x in TRIANGLE) >= 2)


def distance(x, y):
    return len(POINTS[x] ^ POINTS[y])


def domain(metadata):
    assert metadata['groups'] in range(4)
    assert metadata['cliques'] == 0, 'This checker replays the compatibility-only certificates.'
    assert type(metadata['full']) is bool
    assert type(metadata['q']) is int and metadata['q'] > 0
    assert distance(0, 255) == 8 and all(distance(a, b) == 8 for a, b in combinations(TRIANGLE, 2))
    common = [x for x in range(4096) if all(distance(a, x) == 8 for a in TRIANGLE)]
    assert common == [4080]
    assert MEDIAN == POINTS[15]
    full, pins, weights = metadata['full'], metadata['pin'], metadata.get('single_weights')
    possible = []
    for x, support in enumerate(POINTS):
        if len(support) % 2 or x == common[0] or any(distance(a, x) > 8 for a in (*TRIANGLE, *pins)):
            continue
        adjacent = [i for i, a in enumerate(TRIANGLE) if distance(a, x) == 8]
        if not full and len(adjacent) > 1:
            continue
        if len(adjacent) == 1 and (adjacent[0] >= metadata['groups'] or
                                   weights is not None and len(support ^ MEDIAN) not in weights):
            continue
        possible.append(x)
    return possible


def apply(x, permutation, shift):
    return shift ^ sum(2 ** permutation[i] for i in POINTS[x])


def verify(path, expect):
    with path.open() as file, path.with_suffix('.cnf').open() as formula:
        data = json.loads(next(file))
        assert data['q'] == expect
        words = domain(data)
        variable = {x:i+1 for i,x in enumerate(words)}
        header = next(formula).split()
        assert header[:3] == ['p', 'cnf', str(len(words))]
        parsed = 0

        def clause(want):
            nonlocal parsed
            got = tuple(int(token) for token in next(formula).split())
            assert got == (*want, 0), (parsed, got, want)
            parsed += 1

        for x,y in combinations(words,2):
            if distance(x,y) > 8:
                clause((-variable[x], -variable[y]))
        for p in [*data['pin'], *(TRIANGLE if data['full'] else ())]:
            clause((variable[p],))
        base = parsed

        cuts = set()
        palettes = 0
        for line in file:
            record = json.loads(line)
            if 'status' in record:
                assert record['status'] == 'unsat'
                assert record['palettes'] == palettes and record['cuts'] == len(cuts)
                break
            colors = record['colors']
            assert len(colors) == len(words)
            classes = [[] for _ in range(expect)]
            misses = []
            for x, c in zip(words, colors):
                assert type(c) is int and -1 <= c < expect
                if c == -1:
                    misses.append(x)
                else:
                    classes[c].append(x)
            for points in classes:
                assert all(distance(a, b) != 8 for a, b in combinations(points, 2))
            for perm, shift in record['placements']:
                assert sorted(perm) == list(range(12)) and 0 <= shift < 4096
                assert {apply(a, perm, shift) for a in TRIANGLE} == set(TRIANGLE)
                fixed_group = TRIANGLE[:data['groups']]
                assert {apply(a, perm, shift) for a in fixed_group} == set(fixed_group)
                assert all(apply(p, perm, shift) == p for p in data['pin'])
                # The triangle, the fixed pins, and the distinguished anchor group
                # define the trim. An isometry preserving them preserves the trim
                # because it preserves distances, parity and the triangle median.
                cut = tuple(sorted(variable[apply(x, perm, shift)] for x in misses))
                assert cut not in cuts
                cuts.add(cut)
                clause(cut)
            palettes += 1
        else:
            raise AssertionError('missing final certificate record')
        assert not file.read() and not formula.read() and int(header[3]) == parsed
    print(path, 'domain',len(words),'base',base,'palettes',palettes,'cuts',len(cuts),'CNF clauses',parsed)


def verify_core_pin():
    trim = domain(dict(groups=0, cliques=0, full=False, q=9, pin=[]))
    outer = {x for x in trim if len(POINTS[x] ^ MEDIAN) > 4}
    # Coordinate permutations within the three median-relative coordinate blocks
    # preserve the root triangle after conjugating by its median translation.
    block_permutations = list(permutations(range(4)))
    orb = set()
    for source in (819,):
        for left in block_permutations:
            for mid in block_permutations:
                for right in block_permutations:
                    p = [*left, *(4+i for i in mid), *(8+i for i in right)]
                    orb.add(apply(source ^ 15, p, 15))
    assert len(outer) == 216 and orb == outer
    print('core pin: all 216 outer words are conjugate to 819; all other words lie within radius four')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('palettes', type=Path)
    p.add_argument('--colors', type=int, required=True)
    p.add_argument('--core-pin', action='store_true')
    args = p.parse_args()
    verify(args.palettes, args.colors)
    if args.core_pin:
        verify_core_pin()
