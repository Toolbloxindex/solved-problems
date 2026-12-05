#!/usr/bin/env python3
"""Enumerate simple rank-five hosts on 5,...,8 elements via dual simplifications."""
from collections import Counter
from itertools import combinations, permutations, product


def pmask(it):
    return sum(1 << i for i in it)


def orbit_lines(lines, k):
    # Adjacent transpositions generate the full symmetric group.
    def adj(x, i):
        return x ^ ((((x >> i) ^ (x >> (i + 1))) & 1) * (3 << i))
    queue = [lines]
    seen = {lines}
    for entry in queue:
        for i in range(k - 1):
            y = tuple(sorted(adj(x, i) for x in entry))
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def choices(lines, used=0, start=0):
    yield ()
    for i in range(start, len(lines)):
        if not lines[i] & used:
            for tail in choices(lines, used | lines[i], i + 1):
                yield (lines[i],) + tail


def simple_rank3():
    prev = [()]
    yield 3, prev
    for k in range(4, 9):
        e = 1 << (k - 1)
        prior = e - 1
        seen, reps = set(), []
        def insert(ls):
            if ls not in seen:
                orbit = orbit_lines(ls, k)
                seen.update(orbit)
                reps.append(min(orbit))
        insert((prior,))  # deleting e lowers the rank (e is a coloop)
        for ls in prev:
            pairs = [pmask(ab) for ab in combinations(range(k - 1), 2)]
            all_lines = ls + tuple(p for p in pairs if all(p & l != p for l in ls))
            for picked in choices(all_lines):
                added = tuple(l | e for l in picked)
                insert(tuple(sorted(tuple(l for l in ls if l not in picked) + added)))
        prev = sorted(reps)
        yield k, prev


def composition(n, k):
    if not k:
        if not n:
            yield ()
    else:
        for i in range(1, n - k + 2):
            for tail in composition(n - i, k - 1):
                yield (i,) + tail


def line_autos(k, ls):
    if not ls:
        return list(permutations(range(k)))
    idx = [tuple(i for i in range(k) if l >> i & 1) for l in ls]
    return [p for p in permutations(range(k))
            if tuple(sorted(pmask(p[i] for i in line) for line in idx)) == ls]


def hosts():
    rank3 = dict(simple_rank3())
    assert [len(rank3[k]) for k in range(3, 9)] == [1, 2, 4, 9, 23, 68]
    for n in range(5, 9):
        d = n - 5
        full = (1 << n) - 1
        counts = Counter()
        hs = []
        for k in range(d, n + 1):
            if d <= 1 and k != d:
                continue
            for ls in rank3[k] if d == 3 else [()]:
                bd = [sub for sub in combinations(range(k), d)
                      if all(pmask(sub) & l != pmask(sub) for l in ls)]
                # k=n forces the all-one tuple; no expensive automorphisms needed.
                perms = line_autos(k, ls) if 0 < k < n and ls else None
                for nr in range(k, n + 1):
                    for w in composition(nr, k):
                        if not ls and w != tuple(sorted(w)):
                            continue
                        if perms and any(tuple(w[i] for i in p) < w for p in perms):
                            continue
                        cs, offset = [], 0
                        for a in w:
                            cs.append(range(offset, offset + a)); offset += a
                        bs = tuple(sorted(full ^ pmask(sel) for b in bd
                                          for sel in product(*(cs[i] for i in b))))
                        counts['dual'] += 1
                        if all(any(pmask(ij) & b == pmask(ij) for b in bs)
                               for ij in combinations(range(n), 2)):
                            hs.append(bs)
                            counts['simple'] += 1
        assert counts['dual'] == [1, 6, 37, 325][d], (n, counts)
        assert counts['simple'] == [1, 4, 22, 217][d], (n, counts)
        assert len(set(hs)) == len(hs)
        for h in sorted(hs):
            yield (n, h)


if __name__ == '__main__':
    for i, (n, bs) in enumerate(hosts()):
        print(i, n, len(bs), *bs)
