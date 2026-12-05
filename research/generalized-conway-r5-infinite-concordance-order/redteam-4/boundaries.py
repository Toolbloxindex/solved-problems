"""Check Figure 2 symmetry, local normal form and the two degree windows."""

from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from closed_tangle import EXTERIOR, H, V, block
from compare import intervals


def mirror_permutation(endpoint):
    box, corner = divmod(endpoint, 4)
    if box == 4:
        return 16 + (3-corner)
    return 4*((box+2) % 4) + corner


def confirm_local_complex(k):
    terms, differential, _, _ = block(k, H)
    assert [(shape, degree, raw_shift-k) for shape, degree, raw_shift in terms] == [
        *(( (H, 0), j, -2*j-1) for j in range(k)), ((V, 0), k, -2*k)]
    assert differential == {
        **{(j, j+1): {1: -(-1)**(k-j-2), 2: 1} for j in range(k-1)},
        (k-1, k): {0: 1},
    }


def main():
    assert {frozenset(map(mirror_permutation, wire)) for wire in EXTERIOR} == {
        frozenset(wire) for wire in EXTERIOR}
    for k in range(1, 25):
        confirm_local_complex(k)
    print('Exterior mirror symmetry and all local shifts, dot maps and terminal maps through k=24 checked.')
    rows = {record['n']: record['paths']
            for filename in ('independent.jsonl', 'beyond.jsonl')
            for record in map(json.loads, (HERE / filename).read_text().splitlines())}
    assert rows.keys() == set(range(-12, 0))
    for n in range(-9, -12, -1):
        k = -2*n
        old, new = rows[n], rows[n-1]
        low_old = {(h, q): d for h, q, d, _, _ in old if h <= k-9}
        low_new = {(h, q): d for h, q, d, _, _ in new if h <= k-9}
        shifted_high = {(h+2, q-4): d for h, q, d, _, _ in old if h >= 8}
        high_new = {(h, q): d for h, q, d, _, _ in new if h >= 10}
        assert low_old == low_new and shifted_high == high_new
        print(f'{k} -> {k+2}: unshifted and shifted homology dimension windows match')
    for n in range(-6, -12, -1):
        assert [row for row in rows[n] if row[0] <= 3] == [
            row for row in rows[n-1] if row[0] <= 3]
    print('Dimensions and E and E^2 ranks at h <= 3 agree for successive k=12 through k=24.')
    for n in (-11, -12):
        diagonal = Counter()
        for h, q, d, _, _ in rows[n]:
            diagonal[q+2*h] += d
        blocks = intervals(rows[n])
        center = min(h-l+1 for h, q, l in blocks if q+2*h == 0 and l <= 2)
        assert diagonal == {-2: -48*n, 0: 1-48*n} and center == 1
        print(n, dict(sorted(diagonal.items())), center)


if __name__ == '__main__':
    main()
