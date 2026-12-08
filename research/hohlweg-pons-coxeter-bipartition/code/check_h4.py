#!/usr/bin/env python3
"""Independent H4 replay using signed permutations of its positive roots."""
from collections import defaultdict, deque
import csv
import sys


def sign(pair):
    # 2(a + b phi) = (2a + b) + b sqrt(5).
    a, b = pair
    x = 2 * a + b
    if x == 0:
        return (b > 0) - (b < 0)
    if x > 0:
        return 1 if b >= 0 or x * x > 5 * b * b else -1
    return -1 if b <= 0 or x * x > 5 * b * b else 1


def negative(root):
    signs = {sign(pair) for pair in root} - {0}
    assert signs in ({1}, {-1})
    return signs == {-1}


def negate(root):
    return tuple((-a, -b) for a, b in root)


def reflect(root, s):
    a, b = root[s]
    a, b = -a, -b
    for t in (s - 1, s + 1):
        if 0 <= t < 4:
            p, q = root[t]
            if {s, t} == {0, 1}:
                p, q = q, p + q
            a, b = a + p, b + q
    v = list(root)
    v[s] = a, b
    return tuple(v)


def root_permutations():
    simple = tuple(tuple((int(i == j), 0) for i in range(4)) for j in range(4))
    roots = set(simple)
    pending = list(simple)
    while pending:
        for s in range(4):
            candidate = reflect(pending[-1], s)
            if candidate not in roots:
                roots.add(candidate)
                pending.insert(0, candidate)
                assert len(roots) <= 120
        pending.pop()
    positive = sorted(root for root in roots if not negative(root))
    assert len(roots) == 120 and len(positive) == 60
    index = {v: i for i, v in enumerate(positive, start=1)}
    signed_index = index | {negate(v): -i for v, i in index.items()}
    generators = [tuple(signed_index[reflect(v, s)] for v in positive) for s in range(4)]
    return generators, [index[v] - 1 for v in simple]


def build_group():
    generators, simple_slots = root_permutations()
    identity = tuple(range(1, 61))
    seen = {identity}
    pending = deque([identity])
    masks = {}
    by_length = defaultdict(list)
    while pending:
        w = pending.popleft()
        mask = sum(1 << (-image - 1) for image in w if image < 0)
        descents = sum(w[i] < 0 for i in simple_slots)
        assert mask not in masks
        masks[mask] = descents
        by_length[mask.bit_count()].append(mask)
        for s in generators:
            ws = tuple(w[i - 1] if i > 0 else -w[-i - 1] for i in s)
            if ws not in seen:
                pending.append(ws)
                seen.add(ws)
                assert len(seen) <= 14400
    assert len(seen) == 14400 and max(by_length) == 60
    return masks, by_length


def replay():
    masks, by_length = build_group()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("length", "elements", "bip_elements", "pairs", "violations"))
    for length in range(61):
        bip_elements = pairs = violations = 0
        for w in by_length[length]:
            count = 0
            for k in range(1, length // 2 + 1):
                for u in by_length[k]:
                    if u & w != u:
                        continue
                    v = w ^ u
                    if 2 * k == length and u >= v:
                        continue
                    v_descents = masks.get(v)
                    if v_descents is None:
                        continue
                    count += 1
                    violations += masks[w] != masks[u] + v_descents
            pairs += count
            bip_elements += bool(count)
        writer.writerow((length, len(by_length[length]), bip_elements, pairs, violations))
        sys.stdout.flush()


if __name__ == "__main__":
    replay()
