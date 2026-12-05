"""Replay the Figure 2 support argument, three r=5 seeds and one check past the cutoff."""

import argparse
from collections import Counter
import json
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / name) for name in ('code', 'redteam-4', 'redteam-v2')]
from boundaries import confirm_local_complex, mirror_permutation
from closed_tangle import EXTERIOR, H, V, apply_surface, closure
from compare import intervals, matrix_paths
from compute import digest
from figure2 import derive
from jones_span import bracket
from stage3_verify import box_preserving_match, jones_ray
from stage4_verify import apply, blocks, decode, rank
from stage5_tangle import diagram

DATA = ROOT / 'data'


def diagrams():
    rows = []
    for n in range(-1, -5, -1):
        pd, signs = derive(n, r=5)
        mirrored, _ = derive(-n, r=5, mirror=True)
        assert signs == [1]*6 + [-1]*11 + [1]*(5-2*n)
        box_preserving_match(pd, mirrored, 22)
        rows.append(dict(id=f'C_5_{n:+d}', r=5, n=n, pd=pd))
    return rows


def horizontal_surface_checks():
    wires = {frozenset(wire) for wire in EXTERIOR}
    assert {frozenset(map(mirror_permutation, wire)) for wire in EXTERIOR} == wires
    parity_walks = [[16, 5, 10, 12, 11, 19, 13, 2, 4, 3],
                    [16, 5, 3, 4, 10, 19, 13, 11, 12, 2]]
    for r, expected in zip((4, 5), parity_walks, strict=True):
        # The strand matchings depend only on parity.
        _, _, negative, _, down = diagram(r, -1)
        assert negative == [False, True, True, False, False]
        assert [4*box+port for box, port in down] == expected
        assert sorted((port, value) for (box, port), value in down.items() if box == 4) == [
            (0, True), (3, False)]
    tested_marks = 0
    for pattern in product((H, V), repeat=4):
        shapes = pattern + (H,)
        p = sum(pattern[i] == V for i in (0, 3))
        m = sum(pattern[i] == V for i in (1, 2))
        circles = closure(shapes)[0]
        assert len(circles) == (p+m if p+m else 2)
        largest_delta = -1-p+m + len(circles)-1
        assert largest_delta <= 2 and (largest_delta == 2) == (m == 2)
        if m != 2:
            continue
        source = (pattern[0], H, V, pattern[3], H)
        old = closure(source)[0]
        assert len(old) + 1 == len(circles)
        for port in range(20):
            source_mark = next(i for i, circle in enumerate(old) if port in circle)
            target_mark = next(i for i, circle in enumerate(circles) if port in circle)
            labels = (1 << len(old))-1 ^ (1 << source_mark)
            result = {key: value for key, value in
                      apply_surface(source, shapes, (0,)*5, labels).items()
                      if not key & (1 << target_mark)}
            assert result == {(1 << len(circles))-1 ^ (1 << target_mark): 1}
            tested_marks += 1
    return tested_marks


def certificate(degrees, action, h, power):
    source = [i for i, degree in enumerate(degrees) if degree == (h, -2*h)]
    target_h = h-2*power
    target = [i for i, degree in enumerate(degrees) if degree == (target_h, -2*target_h)]
    basis = []
    indices = []
    for i in source:
        column = {i: 1}
        for _ in range(power):
            column = apply(action, column, 3)
        assert column.keys() <= set(target)
        if rank(basis + [column], 3) > len(basis):
            basis.append(column)
            indices.append(i)
            if len(basis) == len(target):
                break
    assert len(basis) == len(target) > 0
    minor = [[column.get(row, 0) for column in basis] for row in target]
    return dict(source_h=h, power=power, target_h=target_h, row_ids=target,
                column_ids=indices, minor_mod_3=minor)


def read_jsonl(path, key):
    result = {}
    for line in path.read_text().splitlines():
        record = json.loads(line)
        index = key(record)
        assert index not in result
        result[index] = record
    return result


def verify():
    for k in (2, 4, 6, 8):
        confirm_local_complex(k)
    column = read_jsonl(DATA / 'stage6-columns.jsonl', lambda row: row['r'])
    assert sorted(column) == list(range(2, 9))
    column_receipt = {}
    for r, record in column.items():
        diagonal = Counter()
        for h, q, dimension in record['support']:
            diagonal[q+2*h] += dimension
        assert set(diagonal) == {-2, 0}
        minimum = min(h for h, q, _ in record['support'] if q+2*h == 0)
        assert minimum == -1
        column_receipt[r] = dict(minimum_h_on_zero_diagonal=minimum,
                                  dimensions=dict(sorted(diagonal.items())))
    frozen = diagrams()
    assert frozen == json.loads((DATA / 'stage6-diagrams.json').read_text())
    python = read_jsonl(DATA / 'stage6-tangle.jsonl', lambda row: row['n'])
    yui = read_jsonl(DATA / 'stage6-yui.jsonl', lambda row: row['id'])
    assert python.keys() == {r['n'] for r in frozen}
    assert yui.keys() == {r['id'] for r in frozen}
    cases = []
    for row in frozen:
        n = row['n']
        p = python[n]
        y = yui[row['id']]
        assert p['r'] == 5 and y['field'] == 3 and y['pd_sha256'] == digest(row['pd'])
        degrees, _, action, _ = decode(y)
        assert matrix_paths(y) == p['paths']
        decomposition = intervals(p['paths'])
        assert decomposition == blocks(degrees, action, 3)
        assert min(h-length+1 for h, q, length in decomposition if q+2*h == 0 and length < 3) == 1
        diagonal = Counter()
        for h, q, dimension, _, _ in p['paths']:
            diagonal[q+2*h] += dimension
        assert diagonal == {-2: -208*n, 0: 1-208*n}
        assert min(h for h, q, *_ in p['paths'] if 2*h+q == 0) == -1
        low = [line for line in p['paths'] if line[0] <= 3 and 2*line[0]+line[1] == 0]
        minors = [certificate(degrees, action, 2, 1), certificate(degrees, action, 3, 2)]
        cases.append(dict(n=n, pd_sha256=y['pd_sha256'], low_zero_diagonal=low,
                          dimensions=dict(sorted(diagonal.items())), surjectivity_minors=minors))
    assert cases[-1]['low_zero_diagonal'] == cases[-2]['low_zero_diagonal']
    jones = jones_ray([dict(bracket(row['pd'])) for row in frozen])
    assert jones['breadth_at_s_1_to_8'] == [22, 24, 26, 28]
    return dict(horizontal_split_controls=horizontal_surface_checks(), column_receipt=column_receipt,
                seeds=[-1, -2, -3], beyond_seed=-4, cases=cases, jones=jones)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--diagrams', action='store_true')
    if parser.parse_args().diagrams:
        print(json.dumps(diagrams(), separators=(',', ':')))
    else:
        print(json.dumps(verify(), indent=2))


if __name__ == '__main__':
    main()
