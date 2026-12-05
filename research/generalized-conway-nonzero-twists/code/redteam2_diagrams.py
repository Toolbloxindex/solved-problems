"""Independent half-edge transcription and Jones-growth test for GP Figure 2."""

from collections import defaultdict
from itertools import product
import json
from pathlib import Path


BL, BR, TR, TL = range(4)
ROOT = Path(__file__).resolve().parents[1]
# Directly read left panel of Fig. 2, using geometric corner names.
WIRES = (
    ('A', TL, 'T', TL), ('D', TR, 'T', TR),
    ('B', TR, 'T', BL), ('C', TL, 'T', BR),
    ('A', TR, 'B', TL), ('C', TR, 'D', TL),
    ('A', BL, 'D', BR), ('A', BR, 'B', BL),
    ('B', BR, 'C', BL), ('C', BR, 'D', BL),
)


def figure(n, mirror):
    sizes = dict(zip('ABCDT', (4, -3, -4, 3, 2 * n), strict=True))
    rows = {name: [[-1] * 4 for _ in range(abs(size))] for name, size in sizes.items()}
    edge = 0

    def connect(left, i, right, j):
        nonlocal edge
        assert left[i] == right[j] == -1
        left[i] = right[j] = edge
        edge += 1

    for box in rows.values():
        for above, below in zip(box, box[1:]):
            connect(above, BL, below, TL)
            connect(above, BR, below, TR)
    for a, i, b, j in WIRES:
        connect(rows[a][-1 if i < 2 else 0], i, rows[b][-1 if j < 2 else 0], j)
    # Odd rotation fixes the CCW order and exchanges the two over/under diagonals.
    return [crossing[rotate:] + crossing[:rotate]
            for box, size in sizes.items() for crossing in rows[box]
            for rotate in [int((size > 0) != mirror)]]


def mates(pd):
    darts = defaultdict(list)
    for c, crossing in enumerate(pd):
        for i, label in enumerate(crossing):
            darts[label].append(4 * c + i)
    out = [-1] * (4 * len(pd))
    for a, b in darts.values():
        out[a], out[b] = b, a
    return out


def rotor(d):
    return (d // 4) * 4 + (d + 1) % 4


def isomorphism(left, right):
    """Follow the rotation and edge permutations, retaining under/over parity."""
    left, right = mates(left), mates(right)
    for start in range(0, len(right), 2):
        seen = {0: start}
        todo = [0]
        while todo:
            dart = todo.pop()
            image = seen[dart]
            for a, b in ((left[dart], right[image]), (rotor(dart), rotor(image))):
                if a in seen and seen[a] != b:
                    break
                if a not in seen:
                    seen[a] = b
                    todo.append(a)
            else:
                continue
            break
        else:
            assert len(set(seen.values())) == len(seen) == len(left) == len(right)
            return seen
    raise AssertionError('no crossing-preserving planar isomorphism')


def oriented_walk(pd):
    edge = mates(pd)
    dart = 0
    path = []
    while True:
        path.append(dart)
        dart = edge[dart ^ 2]
        if dart == 0:
            break
        assert len(path) < 2 * len(pd)
    assert len(path) == 2 * len(pd)
    return path


def bracket_closures(pd, value, prime):
    """Evaluate L(I), L(U) by 2**14 outside states and two boundary closures."""
    outside = pd[:14]
    ports = (pd[14][3], pd[14][2], pd[-1][0], pd[-1][1])
    # Recover physical corner positions after the odd rotation used in figure().
    # The chosen diagrams have the top box rotated by zero on both rays.
    assert len(set(ports)) == 4
    delta = (-value**2 - pow(value, -2, prime)) % prime
    weights = [pow(value, 14 - 2 * w, prime) for w in range(15)]
    loop_weights = [pow(delta, c, prime) for c in range(17)]
    labels = sorted({e for crossing in outside for e in crossing})
    index = {e: i for i, e in enumerate(labels)}
    smooth = [[((index[a], index[b]), (index[c], index[d])),
               ((index[a], index[d]), (index[b], index[c]))]
              for a, b, c, d in outside]
    ports = tuple(index[p] for p in ports)
    ix = (ports[0], ports[2], ports[1], ports[3])
    flat = (ports[0], ports[1], ports[2], ports[3])
    out = [0, 0]
    for state in product((0, 1), repeat=14):
        parent = list(range(len(labels)))

        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i

        for crossing, bit in zip(smooth, state, strict=True):
            for a, b in crossing[bit]:
                parent[root(a)] = root(b)
        components = sum(i == p for i, p in enumerate(parent))
        weight = weights[sum(state)]
        for mode, (a, b, c, d) in enumerate((ix, flat)):
            p, q, r, s = map(root, (a, b, c, d))
            closed = components - int(p != q)
            r, s = (q if z == p else z for z in (r, s))
            closed -= int(r != s)
            out[mode] += weight * loop_weights[closed]
    i, u = (v % prime for v in out)
    return i, u, (delta * i - u) % prime


def main():
    inputs = json.loads((ROOT / 'data/stage2-diagrams.json').read_text())
    for row in inputs:
        n = row['n']
        own = figure(n, n > 0)
        pd = row['pd']
        map_to_frozen = isomorphism(own, pd)
        assert {map_to_frozen[i] // 4 for i in range(56, len(pd) * 4)} == set(range(14, len(pd)))
        path = oriented_walk(pd)
        sign = [True] * len(pd)
        for dart in path:
            if dart % 4 == 1:
                sign[dart // 4] = False
            assert dart % 4 != 2
        assert sum(sign[:14]) == 7 and all(sign[14:])
        # The two traversals of a top-box braid have opposite directions.
        indices = [p // 4 for p in path]
        starts = [i for i in range(len(indices)) if indices[i] >= 14 > indices[i - 1]]
        k = len(pd) - 14
        runs = [indices[i:i + k] for i in starts]
        assert sorted(runs) == [list(range(14, len(pd))), list(range(len(pd)-1, 13, -1))]
        if abs(n) == 1:
            i, u, p = bracket_closures(own, 2, 101)
            assert p and u
            print(f'n={n:+}: L(I)={i}, L(U)={u}, delta*L(I)-L(U)={p} mod 101 at A=2')
    print(f'{len(inputs)} Figure 2 planar matches, sign counts and antiparallel traversals')


if __name__ == '__main__':
    main()
