#!/usr/bin/env python3
"""Reconstruct the orbit cover, check color witnesses and unit inferences, emit SAT proofs.
Only the standard library; does not import or run any search code.
"""
import argparse
from collections import defaultdict
from itertools import combinations, permutations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
N = 12
Q = 13
ROOTS = (
    (0, 63, 455, 729, 874), (0, 63, 455, 729, 1258), (0, 63, 455, 729, 3147),
    (0, 63, 455, 504), (0, 63, 455, 729), (0, 63, 455, 1611), (0, 63, 455, 3591),
    (0, 63, 455), (0, 63),
)
SUPPORT = tuple(frozenset(j for j in range(N) if (x >> j) & 1) for x in range(2**N))


def d(u, v):
    return len(SUPPORT[u].symmetric_difference(SUPPORT[v]))


def key(rows):
    """Unordered column splits, minimal over all relabelings of the rows."""
    m = len(rows)
    all_rows = 2**m-1
    return min(tuple(sorted(min(side, all_rows-side) for side in (
        sum(2**i for i, u in enumerate(order) if j in SUPPORT[u])
        for j in range(N)))) for order in permutations(rows))


def check_roots():
    # One edge orbit, since an XOR followed by a permutation makes it (0,63).
    assert ROOTS[-1] == (0, 63)
    for m in range(2, 6):
        roots = [R for R in ROOTS if len(R) == m]
        for R in roots:
            assert len(set(R)) == m and all(d(x, y) == 6 for x, y in combinations(R, 2))
        keys = {key(R) for R in roots}
        assert len(roots) == len(keys)
        if m > 2:
            # Every K_m has a K_{m-1}. Normalize that subclique first.
            reached = {key((*R, x)) for R in ROOTS if len(R) == m-1
                       for x, S in enumerate(SUPPORT) if len(S) == 6
                       and all(d(x, y) == 6 for y in R)}
            assert reached == keys, (m, len(reached), len(keys))
        print(f'K{m}: {len(keys)} full cube-isometry orbits', flush=True)


def bitset(items):
    return sum(1 << i for i in items)


def setbits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def clause(c):
    return ' '.join(str(x) for x in (*c, 0)) + '\n'


def root_replay(index, output):
    R = ROOTS[index]
    m = len(R)
    V = tuple(x for x, S in enumerate(SUPPORT) if len(S) % 2 == 0
              and all(d(x, s) <= 6 for s in R) and (m == 5 or any(d(x, s) < 6 for s in R)))
    by = {x: i for i, x in enumerate(V)}
    rf = tuple(by[x] for x in R)
    rs = set(rf)
    D = len(V)
    all_v = (1 << D)-1
    t = HERE / f'n12-r{index}'
    geom = json.loads(t.with_suffix('.group.json').read_text())
    assert all(sorted(p) == list(range(N)) and 0 <= a < 2**N for p, a in geom)
    geom = {(tuple(p), a) for p, a in geom}
    assert (tuple(range(N)), 0) in geom

    def permute(x, p):
        return sum(2**p[i] for i in SUPPORT[x])

    # Ensure that earlier inferred clauses are closed under all recorded maps.
    for p, a in geom:
        for q, b in geom:
            assert (tuple(p[j] for j in q), permute(b, p) ^ a) in geom

    group = []
    for p, a in sorted(geom):
        assert {permute(x, p) ^ a for x in R} == set(R)
        g = tuple(by[permute(x, p) ^ a] for x in V)
        assert len(set(g)) == D
        group.append(g)
    assert len(set(group)) == len(group)

    near = []
    adj = []
    base = [(i+1,) for i in rf]
    for i, x in enumerate(V):
        ds = [d(x, y) for y in V]
        near.append(bitset(j for j, z in enumerate(ds) if z <= 6))
        adj.append(bitset(j for j, z in enumerate(ds) if z == 6))
        base.extend((-j-1, -i-1) for j, z in enumerate(ds[:i]) if z > 6)

    learned = set()
    unit = defaultdict(int)
    cuts = []
    proof = []
    rows = 0
    max_color = max_fan = 0
    with t.with_suffix('.tree.jsonl').open() as f:
        for l in f:
            rows += 1
            row = json.loads(l)
            A = tuple(sorted(by[x] for x in row['extras']))
            assert len(set(A)) == len(A) and not (rs & set(A))
            anchors = tuple(rf) + A
            assert all((near[i] >> j) & 1 for i, j in combinations(anchors, 2))
            if m < 5:
                assert all(not all((adj[i] >> j) & 1 for i, j in combinations(T, 2))
                           for T in combinations(anchors, m+1))
            E = all_v
            for i in anchors:
                E &= near[i]
            if m < 5:
                for T in combinations(anchors, m):
                    if all((adj[i] >> j) & 1 for i, j in combinations(T, 2)):
                        adjacent = all_v
                        for i in T:
                            adjacent &= adj[i]
                        E &= ~adjacent
            cs = row['colors']
            C = {by[x]: c for x, c in cs}
            assert len(C) == len(cs)
            assert all(type(c) is int and 0 <= c < Q and (E >> i) & 1 for i, c in C.items())
            assert all(i in C for i in anchors)
            shades = [0]*Q
            for i, c in C.items():
                assert not (shades[c] & adj[i]), (index, rows, V[i], c)
                shades[c] |= 1 << i
            max_color = max(max_color, sum(bool(s) for s in shades))
            H = E & ~bitset(C)
            assert set(row['holes']) <= {V[i] for i in setbits(H)}
            max_fan = max(max_fan, H.bit_count())
            if H:
                excluded = 0
                for k in range(len(A)+1):
                    for B in combinations(A, k):
                        if B in learned:  # Conflict already under the assumptions A.
                            excluded = all_v
                        excluded |= unit.get(B, 0)
                assert not (H & ~excluded), (index, rows, tuple(V[i] for i in setbits(H & ~excluded)))
            images = defaultdict(set)
            for g in group:
                B = tuple(sorted(g[i] for i in A))
                images[B].add(tuple(sorted(g[i]+1 for i in setbits(H))))
            for B in sorted(images):
                negative = tuple(-i-1 for i in B)
                cuts.extend(negative + miss for miss in sorted(images[B]))
                proof.append(negative)
                learned.add(B)
                for j, b in enumerate(B):
                    unit[B[:j]+B[j+1:]] |= 1 << b
            assert A or next(f, None) is None, 'empty anchor record must be last'
    assert () in learned and proof[-1] == ()
    # Nothing before the final record needs the empty clause.
    print(f'r{index} R={R} V={D} group={len(group)} rows={rows} '
          f'qmax={max_color} Hmax={max_fan} base={len(base)} cuts={len(cuts)} rup={len(proof)}', flush=True)
    if output:
        output.mkdir(parents=True, exist_ok=True)
        with (output / f'r{index}.cnf').open('w') as f:
            f.write(f'p cnf {D} {len(base)+len(cuts)}\n')
            f.writelines(clause(c) for coll in (base, cuts) for c in coll)
        with (output / f'r{index}.rup').open('w') as f:
            f.writelines(clause(c) for c in proof)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--emit', type=Path)
    parser.add_argument('roots', type=int, nargs='*')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    check_roots()
    for i in args.roots or range(len(ROOTS)):
        root_replay(i, args.emit)
    print('PASS: exact orbit enumeration, covers, isometries, and unit-propagation inferences', flush=True)


if __name__ == '__main__':
    main()
