"""Weighted simple dual contours with both single and paired constraints."""
from array import array
from collections import deque
from fractions import Fraction
from math import isqrt

from words import DIST, LEFT, Trees

ACTIVITY = Fraction(189, 40)
Q = ACTIVITY/(1+ACTIVITY)
PAIR = 1-Q*(1-Q)**2
D = 694154666
R = 1 << 30


def forbidden(trees):
    visited = {0}

    def visit(x, d, remaining, u, v):
        if x == 0:
            return -1
        if x in visited or DIST[x] > remaining:
            return 0
        visited.add(x)
        left = LEFT[d]
        a = 0 if u == v == 0 else visit(x+left, left, remaining-1, v, 0)
        b = 0 if u == v == 1 else visit(x-left, -left, remaining-1, v, 1)
        visited.remove(x)
        return trees.add(a, b)

    return visit(1, 1, 39, 2, 2)


def paths():
    trees = Trees(2)
    root_id = forbidden(trees)
    root = trees.nodes[root_id]
    assert min(root) > 0
    nodes = trees.nodes
    initial = ((), 0)
    pending = deque([initial])
    ids = {initial: 0}
    edges = 0
    rows = array("i")
    while pending:
        active, suffix = pending.popleft()
        row = []
        for bit in (0, 1):
            w = suffix*2+bit
            if w % 8 in (0, 7):
                continue
            advanced = tuple(c for j in active if (c := nodes[j][bit]))
            if -1 in advanced:
                continue
            state = (advanced+(root[bit],), w % 128)
            if state not in ids:
                ids[state] = len(ids)
                pending.append(state)
            row.extend((ids[state], w))
            edges += 1
        rows.extend(row+[-1]*(4-len(row)))
    print("Contour states", len(ids), "edges", edges, flush=True)
    assert len(rows) == 4*len(ids) == 4*1963719 and edges == 2993307
    return rows


def factors():
    out = [0]
    for w in range(256):
        e = 2*(w % 4 == 3)-2*(w % 32 == 27)-(w % 64 == 12)
        candidate = w % 32//4 == 2 and w % 128//32 != 3 and w % 4 != 3
        f = candidate-(w % 128 in (26, 44))
        assert -1 <= e <= 2 and -1 <= f <= 1
        square = Q**e * PAIR**f
        t = 1+isqrt(D**2*square.numerator//square.denominator)
        assert t*t >= D**2*square
        out.append(t)
    return out


def vector(rows):
    weights = factors()
    it = iter(rows)
    matrix = [(a+1, weights[b+1], c+1, weights[d+1])
              for a, b, c, d in zip(it, it, it, it)]
    assert len(matrix)*4 == len(rows)
    v = [0]+[10**14]*len(matrix)
    for _ in range(64):
        v = [0]+[1+((b*v[a]+d*v[c]) >> 30) for a, b, c, d in matrix]
    worst = max((b*v[a]+d*v[c]+v[t]-1)//v[t]
                for t, (a, b, c, d) in enumerate(matrix, 1))
    print("Positive vector", min(v[1:]), max(v), "max scaled ratio", worst)
    assert min(v[1:]) > 0 and max(v) <= 2*10**14
    assert worst <= R


def estimates():
    gain = Q**2*PAIR**3/(1+ACTIVITY)
    assert (1+gain)**2 * PAIR**3 > 1
    assert PAIR**8 > Fraction(1, 2)
    assert Q <= PAIR
    assert (Q**3*PAIR**2)**7 > Fraction(1, 100**2)
    k = 2000000
    start = 300*k
    assert Fraction(R, D)**4 < (1+ACTIVITY)*Fraction(k-1, k)**4
    assert 3*2*100*16*2*10**14*(start+1)**2*2*k**3 < 2**300
    print("Fourth power gap", 229*D**4-40*R**4)


if __name__ == "__main__":
    estimates()
    vector(paths())
