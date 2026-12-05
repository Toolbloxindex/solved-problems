#!/usr/bin/env python3
"""Check host completeness independently by simple rank-preserving extensions.

Uses Crapo's modular-cut correspondence (Mayhew--Royle, section 3, Thm. 1).
"""
import sys
from collections import defaultdict
from functools import lru_cache
from itertools import combinations


def extensions(n, bases):
    E = (1 << n) - 1
    r = [max((x & b).bit_count() for b in bases) for x in range(E + 1)]
    K = [sum(1 << i for i in range(n) if r[x | (1 << i)] == r[x])
         for x in range(E + 1)]
    F = [x for x in range(E + 1) if K[x] == x]
    idf = {x: j for j, x in enumerate(F)}
    up = [sum(1 << j for j, y in enumerate(F) if x & y == x) for x in F]
    pairs = [[(j, idf[x & y]) for j, y in enumerate(F)
              if r[x] + r[y] == r[x | y] + r[x & y]] for x in F]

    def close(C, i, D):
        todo = up[i] & ~C
        while todo:
            if todo & D:
                return None
            bit = todo & -todo
            todo ^= bit
            C |= bit
            for y, z in pairs[bit.bit_length() - 1]:
                if C >> y & 1:
                    todo |= up[z] & ~C
        return C

    all_flats = (1 << len(F)) - 1
    def cuts(C, D):
        rem = all_flats & ~(C | D)
        if not rem:
            yield C
            return
        bit = 1 << (rem.bit_length() - 1)
        yield from cuts(C, D | bit)
        cl = close(C, bit.bit_length() - 1, D)
        if cl is not None:
            yield from cuts(cl, D)

    forbidden = sum(1 << i for i, x in enumerate(F) if r[x] <= 1)
    add = [(x | (E + 1), 1 << idf[K[x]]) for x in range(E + 1)
           if x.bit_count() == 4 and r[x] == 4]
    for c in cuts(1 << idf[E], forbidden):
        yield bases + tuple(b for b, f in add if not c & f)


def sig(n, bs):
    # Point signatures contain degree and sorted pair codegrees.
    nb = [[b for b in bs if b >> i & 1] for i in range(n)]
    return tuple((len(a), tuple(sorted(sum(b >> j & 1 for b in a) for j in range(n) if i != j)))
                 for i, a in enumerate(nb))


def make_lookup(n, hs):
    groups = defaultdict(list)
    for h, b in hs:
        s = sig(n, b)
        groups[tuple(sorted(s))].append((h, s, b))

    @lru_cache(None)
    def lookup(b):
        s = sig(n, b)
        S = tuple(sorted(s))
        candidates = groups.get(S, [])
        target = set(b)
        for h, t, c in candidates:
            if c == b:
                return h
            opt = [[i for i, tk in enumerate(t) if tk == sk] for sk in s]
            cs = set(c)
            # Use constraints of both bases and nonbases during point assignment.
            allowed = [[] for _ in range(n)]
            order = sorted(range(n), key=lambda j: (len(opt[j]), j))
            pos = {j: a for a, j in enumerate(order)}
            for z in combinations(range(n), n - 5):
                mask = sum(1 << i for i in z)
                if z:
                    allowed[max(pos[j] for j in z)].append((z, (((1 << n)-1)^mask) in target))
            complements = {((1 << n)-1)^x for x in cs}
            p = [0]*n
            def match(k, used):
                if k == n:
                    return True
                j = order[k]
                for a in opt[j]:
                    if used >> a & 1:
                        continue
                    p[j] = 1 << a
                    if all((sum(p[i] for i in z) in complements) == ok for z, ok in allowed[k]):
                        if match(k+1, used | p[j]):
                            return True
                return False
            if match(0, 0):
                return h
        raise ValueError(f'extension has no representative: {n=} {b=}')

    return lookup


def main(path):
    hosts = defaultdict(list)
    for ln in open(path, encoding='ascii'):
        h, n, m, *b = map(int, ln.split())
        assert len(b) == m
        hosts[n].append((h, tuple(b)))
    assert hosts[5] == [(0, (31,))]
    for n in range(6, 9):
        seen = set()
        lookup = make_lookup(n, hosts[n])
        count = 0
        for _, bs in hosts[n-1]:
            for b in extensions(n-1, bs):
                count += 1
                seen.add(lookup(b))
        assert seen == {h for h, _ in hosts[n]}
        print(f'n={n} simple extensions={count} all {len(seen)} representatives reached', flush=True)


if __name__ == '__main__':
    main(sys.argv[1])
