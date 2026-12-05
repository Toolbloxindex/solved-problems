#!/usr/bin/env python3
"""Verify returned alphabets directly with tuple subsets (not map support masks)."""
from collections import deque
from pathlib import Path
import re

for prefix in sorted(Path('data/stage3').glob('n*-t*-k*.ids')):
    n, t, k = map(int, re.fullmatch(r'n(\d+)-t(\d+)-k(\d+)', prefix.stem).groups())
    alphabet = list(map(int, prefix.read_text().split()))
    word = list(map(int, prefix.with_suffix('.word').read_text().split()))
    assert len(set(alphabet)) == len(alphabet) == k
    full = tuple(range(n))
    table = {}
    for a in alphabet:
        assert 0 <= a < n**n
        f = tuple(a // n**i % n for i in full)
        assert f != full
        table[a] = f
    assert len(word) == t
    s = full
    for a in word:
        s = tuple(sorted({table[a][i] for i in s}))
    assert len(s) == 1
    d = {full: 0}
    todo = deque([full])
    while todo:
        s = todo.popleft()
        if len(s) == 1:
            assert d[s] == t
            break
        for f in table.values():
            r = tuple(sorted({f[i] for i in s}))
            if r not in d:
                d[r] = d[s] + 1
                todo.append(r)
    else:
        raise AssertionError('no reset')
    print(f'PASS n={n} k={k} t={t}')
