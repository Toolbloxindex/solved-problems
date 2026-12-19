"""Small hostile examples and rational reserve certificates."""
import json
from pathlib import Path
from collections import Counter

from charging import classify
from local import inspect
from obstructions import terminal_example
from reserve import rows as original, verify
from revised import rows


def outside(t, path):
    E = [(0, 3 if path else 4), (0, 4), (3, 1), (3, 1), (3, 2), (3, 2)]
    E += ([(3, v) for v in (4, 5, 6, 7)]+[(v, 4) for v in (5, 6, 7)])*(t//4)
    return 8, E, 0, 1, 2


def fixtures(t):
    for n in (3, 5):
        yield 'old'+str(n), terminal_example(t, n)
    yield 'fixed', (3, [(0, 1)]*2+[(0, 2)]*(t-3)+[(1, 2)], 1, 2, 0)
    for path in (False, True):
        yield 'outside'+str(int(path)), outside(t, path)


def verify_fixed(G, D, k):
    # Frozen asymmetric scheme from local.construct_sat, before the revision.
    # A unique blue edge would have to belong to two indices.
    assert len(D) == 2
    n, E, h, x, y = G
    assert [I for I, C in D] == [1, 3] and (h, x, y) == (1, 2, 0)
    common = set(D[0][1]) & set(D[1][1])
    assert common
    for i in common:
        colors = []
        for I, C in D:
            assert i in C
            assert len(C)-1 >= (k-1 if I == 1 else 1)
            roots = [x, h, y]+[h]*(k-3)
            forced = [j for j, v in enumerate(roots) if I >> v & 1
                      and not (I == 3 and (j >= 2 or j == 0))]
            assert len(forced) == 1
            colors.extend(forced)
        assert colors == [2, 1]


def certificates(build=False):
    data = Path('revised_certs.json')
    cache = {} if build else json.loads(data.read_text())
    tally = Counter()
    keys = set()
    for t in (8, 12, 16, 20):
        k = t//4+1
        for label, G in fixtures(t):
            D, _ = inspect(G, t)
            if label == 'fixed':
                verify_fixed(G, D, k)
            if label.startswith('outside'):
                assert classify(G, D, t)[0] == 'outside'
            for old in (False, True):
                if old and label == 'fixed':
                    continue
                key = f'{label}_{t}_{int(old)}'
                keys.add(key)
                R = original(G, k) if old else list(rows(G, D, k))
                if build:
                    from reserve import solve
                    cache[key] = solve(*G[:2], R)
                value = verify(*G[:2], R, cache[key])
                if old:
                    assert value == 0
                else:
                    assert value > 0
                tally['old zero' if old else 'revised positive'] += 1
    assert set(cache) == keys
    if build:
        data.write_text(json.dumps(cache, separators=(',', ':'))+'\n')
    print("New exact LP checks", dict(tally))


if __name__ == '__main__':
    import sys
    certificates('build' in sys.argv)
