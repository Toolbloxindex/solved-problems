#!/usr/bin/env python3
"""Find a U(5,6) grid that extends to some, but not all, fifth rows."""
from itertools import permutations
from pathlib import Path
from random import Random
import subprocess
import sys


def main(checker, hosts, raw):
    permutations5 = list(permutations(range(5)))
    rows = (tuple(range(5)),) * 3 + ((0, 1, 2, 3, 5),)
    fifths = list(permutations5)
    candidates = [tuple(x for x in range(6) if x != missing) for missing in range(6)]
    rng = Random(865)
    for _ in range(100_000):
        ids = rng.choices(range(120), k=3)
        grid = [rows[0]] + [tuple(row[i] for i in permutations5[k])
                            for row, k in zip(rows[1:], ids)]
        columns = list(map(set, zip(*grid)))
        if any(len(col) != 4 for col in columns):
            continue
        success = [sum(1 << x for x in fifth) for fifth in candidates
                   if any(all(fifth[k] not in c for k, c in zip(p, columns)) for p in fifths)]
        if 0 < len(success) < len(candidates):
            break
    else:
        raise RuntimeError('no mixed grid found')
    print(f'row masks (31,31,31,47), permutation bytes {ids}, '
          f'column masks {[sum(1 << x for x in c) for c in columns]}, matchable fifths {success}')
    raw = Path(raw)
    before = raw.read_bytes()
    # The free host and the all-equal U(5,6) row multiset each take one record.
    offset = len(b'ROTA-CORANK3-v1\n') + 6
    damaged = raw.with_name('mixed-control.bin')
    damaged.write_bytes(before[:offset] + bytes(ids) + before[offset + 3:])
    result = subprocess.run([checker, hosts, str(damaged)], capture_output=True, text=True)
    assert result.returncode == 1 and 'in host 1 at record 1 rows 31,31,31,47' in result.stderr
    print(result.stderr.strip())


if __name__ == '__main__':
    main(*sys.argv[1:])
