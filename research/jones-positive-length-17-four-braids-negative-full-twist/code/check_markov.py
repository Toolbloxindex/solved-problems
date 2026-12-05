#!/usr/bin/env python3
"""Replay topological certificates without using the Jones or move-search code."""
from pathlib import Path
import json
import sys


def verify(obj):
    n = obj['n']
    w = list(obj['word'])
    assert type(n) is int and 1 <= n <= 4 and len(w) <= 5
    assert all(type(g) is int and 1 <= abs(g) < n for g in w)
    for rule, i in obj['moves']:
        if rule == 'cycle':
            assert i == 0 and len(w) > 1
            w = w[1:] + w[:1]
        elif rule == 'destabilize':
            assert n > 1 and i == len(w)-1 and abs(w[i]) == n-1
            assert all(abs(g) <= n-2 for g in w[:i])
            n -= 1
            w.pop()
        elif rule in ('cancel','commute','braid','mixed'):
            assert 0 <= i < len(w)-1
            a,b = w[i:i+2]
            if rule == 'cancel':
                assert a+b == 0
                del w[i:i+2]
            elif rule == 'commute':
                assert abs(abs(a)-abs(b)) >= 2
                w[i:i+2] = [b,a]
            elif rule == 'braid':
                assert i+2 < len(w) and w[i+2] == a and a*b > 0 and abs(a-b) == 1
                w[i:i+3] = [b,a,b]
            else:
                assert i+2 < len(w) and w[i+2] == -a and abs(abs(a)-abs(b)) == 1
                # For same-sign adjacent generators X,Y, XYX=YXY gives
                # XYX^-1=Y^-1XY and XY^-1X^-1=Y^-1X^-1Y.
                same = (a > 0) == (b > 0)
                w[i:i+3] = [-b,a,b] if same else [b,-a,-b]
        else:
            raise ValueError(rule)
    assert (n,w) == (1,[])
    return obj['n'],tuple(obj['word'])


if __name__ == '__main__':
    seen = set()
    for line in Path(sys.argv[1]).read_text().splitlines():
        k = verify(json.loads(line))
        assert k not in seen
        seen.add(k)
    print(f'{len(seen)} distinct Markov certificates passed')
