#!/usr/bin/env python3
"""Cross-check exact degree logs and conventional Jones inputs."""

from fractions import Fraction
import json
from pathlib import Path

from jones import braid, habiro, multiply, quantum_integer


DATA = Path(__file__).resolve().parents[1] / 'data'


def read_rows(path):
    return {(r['knot'], r['n']): r for r in map(json.loads, path.read_text().splitlines())}


def degrees(row):
    return Fraction(row['d_minus']), Fraction(row['d_plus'])


def check():
    inputs = json.loads((DATA / 'braids.json').read_text())
    windows = read_rows(DATA / 'three-strand.jsonl')
    for path in sorted(DATA.glob('window-10_*.jsonl')):
        windows.update(read_rows(path))
    controls = read_rows(DATA / 'control-window.jsonl')
    assert len(controls) == 16
    for knot in ('4_1', '3_1'):
        case = inputs[knot]
        for n in range(1, 9):
            polynomial = habiro(knot, n)
            assert polynomial == braid(n, case['word'], case['strands'])
            assert polynomial == braid(n, case['word'], case['strands'], full_trace=True)
            if knot == '4_1':
                high = Fraction(2 * n*n - n - 1, 2)
                expected = -high, high
            else:
                expected = Fraction(n - 1, 2), Fraction(3 * (n*n - 1), 2)
            assert expected == degrees(controls[knot, n])
    print('16 Habiro / broken-trace / full-trace polynomial comparisons and degree checks')
    count = 0
    for knot, case in inputs.items():
        if 'atlas_reduced_n2' not in case:
            continue
        reduced = {4 * int(k): v for k, v in case['atlas_reduced_n2'].items()}
        expected = multiply(reduced, quantum_integer(2))
        assert expected == braid(2, case['word'], case['strands']), knot
        count += 1
    print(f'{count} complete ordinary Jones polynomial comparisons to Knot Atlas')
    count = 0
    for path in sorted(DATA.glob('full-polynomial-10_*.jsonl')) + sorted(DATA.glob('initial-window-*.jsonl')):
        for key, row in read_rows(path).items():
            assert degrees(row) == degrees(windows[key]), (path.name, key)
            count += 1
    print(f'{count} archived overlap comparisons to the optimized degree windows')
    residues = {}
    for n in range(1, 13):
        low, high = degrees(windows['10_125', n])
        b = Fraction(-7, 10) if n % 5 == 0 else Fraction(-1, 2)
        residual = high - Fraction(8, 5) * n*n - b * n
        assert residues.setdefault(n % 5, residual) == residual
        assert low == -Fraction(5, 2) * n*n + 3*n - Fraction(1, 2)
    assert residues == {0: Fraction(-3, 2), 1: Fraction(-11, 10), 2: Fraction(-9, 10),
                        3: Fraction(-9, 10), 4: Fraction(-11, 10)}
    print('10_125 colors 1–12 agree with the published asymptotic coefficients and constant residues')
    for knot in inputs:
        colors = sorted(n for k, n in windows if k == knot)
        if colors:
            assert colors == list(range(1, max(colors) + 1))
            print(f'{knot} colors 1–{max(colors)}')


if __name__ == '__main__':
    check()
