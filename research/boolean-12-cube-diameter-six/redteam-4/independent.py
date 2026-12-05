#!/usr/bin/env python3
"""Independent exact checker for the diameter-six stage-4 records.
Uses one fixed triangle, pointed incidence counts, ordinary adjacency sets,
recursive clique intersections and direct checks of every image inference.
No imports of campaign checkers/generators and no solver statuses as input.
"""
from collections import defaultdict
from itertools import combinations, permutations
from pathlib import Path
import hashlib
import json
import tarfile

STAGE = Path(__file__).resolve().parents[1] / 'stage-4'
ROOTS = (
    (0, 63, 455, 729, 874), (0, 63, 455, 729, 1258), (0, 63, 455, 729, 3147),
    (0, 63, 455, 504), (0, 63, 455, 729), (0, 63, 455, 1611),
    (0, 63, 455, 3591), (0, 63, 455), (0, 63),
)
CUBE = range(4096)
EVEN = [x for x in CUBE if x.bit_count() % 2 == 0]


def d(a, b):
    return (a ^ b).bit_count()


def profile(rows):
    # Map each possible origin to 0; compare numbers of coordinates lying
    # in exactly each atom of the remaining pointed supports.
    def pointed(order):
        counts = [0] * (1 << len(order))
        for j in range(12):
            counts[sum(((x >> j) & 1) << i for i, x in enumerate(order))] += 1
        return tuple(counts)
    return min(pointed(order) for a in rows
               for order in permutations([x ^ a for x in rows if x != a]))


def verify_orbits():
    # One edge by distance. With the first endpoint of any triangle sent to
    # zero, the two other supports have size 6 and overlap in 3 coordinates.
    # The four pointed atom sizes are all 3, so every triangle normalizes to T.
    T, = (r for r in ROOTS if len(r) == 3)
    assert ROOTS[-1] == (0, 63) and T == (0, 63, 455)
    for r in ROOTS:
        assert len(set(r)) == len(r) and all(d(x, y) == 6 for x, y in combinations(r, 2))
    W = [x for x in CUBE if all(d(x, t) == 6 for t in T)]
    edges = [(x, y) for x, y in combinations(W, 2) if d(x, y) == 6]
    print(f'fixed triangle extensions: {len(W)} K4 sets, {len(edges)} K5 sets')
    for k, families in ((4, ((x,) for x in W)), (5, edges)):
        actual = {profile(T + f) for f in families}
        representatives = [profile(r) for r in ROOTS if len(r) == k]
        assert len(representatives) == len(actual) and set(representatives) == actual
        print(f'K{k}: {len(actual)} full orbits')
    for k, R in enumerate(ROOTS[:3]):
        extra = next((x for x in CUBE if all(d(x, r) == 6 for r in R)), None)
        if extra is not None:
            # K5 is a lower threshold, not a maximum. Check odd-parity transport too.
            odd = tuple(x ^ 1 for x in (*R, extra))
            assert all(x.bit_count() % 2 == 1 for x in odd)
            assert all(d(x, y) == 6 for x, y in combinations(odd, 2))
            print('K6 boundary: r%d plus %d; odd copy %s' % (k, extra, odd))
            break
    else:
        raise AssertionError('Expected an actual K6')


def cliques(vertices, k, adj):
    if k == 0:
        yield ()
    else:
        left = set(vertices)
        while len(left) >= k:
            a = left.pop()
            for tail in cliques(left & adj[a], k-1, adj):
                yield (a, *tail)


def dimacs(parts):
    return (' '.join(map(str, (*parts, 0))) + '\n').encode('ascii')


def verify(r, archive):
    root = ROOTS[r]
    n = len(root)
    D = [x for x in EVEN if max(d(x, a) for a in root) <= 6
         and (n == 5 or min(d(x, a) for a in root) < 6)]
    ids = {x: i+1 for i, x in enumerate(D)}
    ids_set = set(ids.values())
    root_ids = set(map(ids.__getitem__, root))
    adj = {i: set() for i in ids_set}
    bad = {i: set() for i in ids_set}
    base = [(ids[x],) for x in root]
    for j, y in enumerate(D, 1):
        for i, x in enumerate(D[:j-1], 1):
            distance = d(x, y)
            if distance == 6:
                adj[i].add(j)
                adj[j].add(i)
            elif distance > 6:
                bad[i].add(j)
                bad[j].add(i)
                base.append((-i, -j))

    maps = []
    for p, a in json.loads((STAGE / f'n12-r{r}.group.json').read_text()):
        assert sorted(p) == list(range(12)) and type(a) is int and a in EVEN
        def transform(w):
            # Send each old bit to p[old], then apply the translation.
            return a ^ sum(((w >> j) & 1) << p[j] for j in range(12))
        image = (None, *(ids[transform(w)] for w in D))
        assert set(image[1:]) == ids_set and {image[i] for i in root_ids} == root_ids
        maps.append(image)
    assert (None, *range(1, len(D)+1)) in maps
    assert len(set(maps)) == len(maps)

    learned = set()
    units = defaultdict(set)
    cuts = bytearray()
    trace = bytearray()
    missed_if_no_clique_trim = 0
    first_stress = None
    records = additions = ncuts = 0
    for line in (STAGE / f'n12-r{r}.tree.jsonl').open():
        record = json.loads(line)
        records += 1
        assert frozenset() not in learned
        A = {ids[x] for x in record['extras']}
        assert len(A) == len(record['extras']) and not A & root_ids
        S = A | root_ids
        assert not S.intersection(set().union(*(bad[x] for x in S)))
        E = ids_set.difference(*(bad[x] for x in S))
        removed = set()
        if n < 5:
            assert next(cliques(S, n+1, adj), None) is None
            for Q in cliques(S, n, adj):
                removed.update(set.intersection(*(adj[x] for x in Q)))
            removed.intersection_update(E)
            E.difference_update(removed)
        colors = {ids[x]: c for x, c in record['colors']}
        assert len(colors) == len(record['colors']) and S <= colors.keys() <= E
        buckets = [set() for _ in range(13)]
        for i, c in colors.items():
            assert type(c) is int and 0 <= c < len(buckets)
            assert not (adj[i] & buckets[c]), (r, records, D[i-1], c)
            buckets[c].add(i)
        H = E - colors.keys()
        # Ignore search diagnostics. Form all images of the actual conditional cut.
        imaged = defaultdict(set)
        for g in maps:
            key = tuple(sorted(g[i] for i in A))
            imaged[key].add(tuple(sorted(g[i] for i in H)))
        for key, hole_sets in sorted(imaged.items()):
            B = frozenset(key)
            subs = [frozenset(s) for size in range(len(key)+1) for s in combinations(key, size)]
            conflict = any(s in learned for s in subs)
            allowed = set().union(*(units.get(s, ()) for s in subs)) if not conflict else set()
            assert conflict or any(allowed.issuperset(holes) for holes in hole_sets), (r, records, key)
            # Falsify the simplified reduction that ignores all contextual clique exclusions:
            # find an identity-world candidate not negated by earlier short no-goods.
            if B == A and removed and not conflict:
                stress = removed - allowed
                missed_if_no_clique_trim += len(stress)
                if stress and first_stress is None:
                    h = min(stress)
                    Q = sorted(next(cliques(S & adj[h], n, adj)))
                    first_stress = (records, sorted(D[i-1] for i in A), D[h-1], [D[i-1] for i in Q])
            neg = tuple(-i for i in key)
            for holes in sorted(hole_sets):
                cuts.extend(dimacs((*neg, *holes)))
                ncuts += 1
            trace.extend(dimacs(neg))
            additions += 1
        # Only earlier records, not earlier images of the current record, justify a block.
        for key in imaged:
            B = frozenset(key)
            learned.add(B)
            for i in B:
                units[B - {i}].add(i)
    assert frozenset() in learned and trace.endswith(b'\n0\n')
    initial = f'p cnf {len(D)} {len(base)+ncuts}\n'.encode() + b''.join(map(dimacs, base))
    cnf = initial + cuts
    for suffix, rebuilt in [('cnf', cnf), ('rup', trace)]:
        with archive.extractfile(f'./r{r}.{suffix}') as f:
            assert rebuilt == f.read(), (r, suffix)
    print(f'r{r}: {len(D)} vertices; {records} records; {ncuts} cuts; {additions} RUP; '
          f'byte-identical CNF/RUP; sha256 {hashlib.sha256(cnf).hexdigest()}', flush=True)
    if first_stress:
        print(f'  contextual-exclusion stress count {missed_if_no_clique_trim}; first '
              f'(record, extras, omitted word, completing clique)={first_stress}', flush=True)
    return records, ncuts, additions


def main():
    if not __debug__:
        raise SystemExit('Enable assertions')
    verify_orbits()
    with tarfile.open(STAGE / 'sat-proof-pairs.tar.gz') as ar:
        outcomes = [verify(i, ar) for i in range(9)]
    print('PASS: independent reconstruction and image-unit reasons; totals', tuple(map(sum, zip(*outcomes))))


if __name__ == '__main__':
    main()
