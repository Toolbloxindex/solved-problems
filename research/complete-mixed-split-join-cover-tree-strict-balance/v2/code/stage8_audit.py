#!/usr/bin/env python3
"""Exact bounded regressions for the three-pair forest equality theorem."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

from exact import all_counts, count
from stage2_audit import adjacency, closure, forests, sig, trees
from stage4_audit import list_extensions
from stage5_audit import batch, recognize


def classify(n, edges):
    up, _ = closure(n, edges)
    out = Counter(x for x, _ in edges)
    into = Counter(y for _, y in edges)
    pairs = {(s, t) for s in range(n) if out[s] >= 2
             for t in range(n) if into[t] >= 2 and up[s] >> t & 1}
    old_pairs, fed, shared = recognize(n, edges)
    assert pairs == set(old_pairs)
    if len(pairs) != 3:
        return len(pairs), 'other'
    if shared or fed:
        return 3, 'stage5'
    s, = (x for x, d in Counter(x for x, _ in pairs).items() if d == 2)
    t, = (y for y, d in Counter(y for _, y in pairs).items() if d == 2)
    u, = {x for x, _ in pairs} - {s}
    v, = {y for _, y in pairs} - {t}
    assert pairs == {(s, t), (s, v), (u, t)}
    ends = (up[s] >> u & 1, up[v] >> t & 1)
    assert ends in ((0, 0), (1, 1))
    return 3, 'serial' if ends == (1, 1) else 'stage7'


def equality_keys(n):
    t = [(0, 1)]
    if n < 3:
        return set()
    if n == 3:
        return {tuple(sorted((sig(adjacency(2, t)), '()')))}
    left = t + [(1, 3), (2, 3)] + [(i, i + 1) for i in range(3, n - 1)]
    keys = {(sig(adjacency(n, left)),),
            (sig(adjacency(n, [(y, x) for x, y in left])),)}
    if n >= 7:
        right = left[:3] + [(i, i + 1) for i in range(3, n - 4)]
        right += [(n - 4, n - 3), (n - 4, n - 1), (n - 3, n - 2)]
        keys.add((sig(adjacency(n, right)),))
    return keys


def census(binary):
    _, oriented = trees(10)
    labels = {}
    print('order,trees,exactly_three,stage5,stage7,serial,min_serial_balance')
    checked = 0
    for n in range(1, 11):
        selected = []
        for size, edges, key in oriented[n]:
            num, family = classify(size, edges)
            labels[key] = num
            if num == 3:
                selected.append((edges, family))
        totals = Counter(family for _, family in selected)
        serial_scores = []
        samples = Counter()
        for (edges, family), (total, smaller, x, y, _) in zip(
            selected, batch(binary, [(n, edges) for edges, _ in selected]), strict=True
        ):
            assert total < 3 * smaller
            if family == 'serial':
                serial_scores.append(Fraction(smaller, total))
            if samples[family] < 8:
                e, pairs = all_counts(n, edges)
                assert total == e and smaller == min(pairs[x, y], pairs[y, x])
                assert smaller == max(min(k, e - k) for k in pairs.values())
                if n <= 8:
                    assert (e, pairs) == list_extensions(n, edges)
                samples[family] += 1
                checked += 1
        print(n, len(oriented[n]), len(selected), totals['stage5'], totals['stage7'],
              totals['serial'], min(serial_scores, default='-'), sep=',')
    print('independent all-pair recounts in the three-pair census:', checked)
    choices = sorted((row for group in oriented for row in group), key=lambda row: row[0])
    print('order,eligible_forests,nonchains,equalities')
    for n in range(1, 10):
        cases = [(edges, keys) for edges, _, keys in forests(n, choices)
                 if all(labels[key] <= 3 for key in keys)]
        equal = set()
        nonchains = 0
        for (_, keys), (total, smaller, _, _, _) in zip(
            cases, batch(binary, [(n, edges) for edges, _ in cases]), strict=True
        ):
            if smaller:
                nonchains += 1
                assert 3 * smaller >= total
            if 3 * smaller == total:
                equal.add(keys)
        assert equal == equality_keys(n)
        print(n, len(cases), nonchains, len(equal), sep=',')


def serial(lengths, sizes):
    """Signed graft sizes encode chains (nonnegative) or a terminal T."""
    left, middle, right = lengths
    s, v, u, t = 0, left, left + middle, sum(lengths)
    n = t + 1
    edges = [(i, i + 1) for i in range(t)]
    grafts = []
    for size, root, inward in zip(sizes, (s, s, v, u, t, t),
                                  (True, False, True, False, True, False), strict=True):
        labs = tuple(range(n, n + abs(size)))
        n += abs(size)
        blocks = [((a,), (a,)) for a in labs]
        if size < 0:
            assert size <= -3
            a, b, c = labs[:3] if inward else labs[-3:]
            edges.append((a, b))
            block = ((a, c), (b, c))
            blocks = [block] + blocks[3:] if inward else blocks[:-3] + [block]
        blocks = blocks + [((root,), (root,))] if inward else [((root,), (root,))] + blocks
        for (_, maxima), (minima, _) in zip(blocks, blocks[1:]):
            edges.extend(product(maxima, minima))
        grafts.append(labs)
    assert len(edges) == n - 1 and classify(n, edges) == (3, 'serial')
    return n, tuple(edges), (s, v, u, t), grafts


def check_tail(n, edges, spine, grafts, total, pairs):
    _, _, u, t = spine
    inward, outward, w = grafts[2], grafts[3], grafts[4][0]
    ups, _ = closure(n, edges)
    a = inward[0]
    private = {a} | {i for i in range(n) if (ups[a] & ~ups[w]) >> i & 1}
    tail = (*outward, u + 1)
    prefix = sorted(private - set(tail), key=lambda i: -(ups[i] & sum(1 << j for j in private)).bit_count())
    assert t == u + 2 and len(prefix) >= 2 and prefix[0] == a and prefix[-1] == u
    profiles = {}
    recovered = Counter()
    for tail_order in permutations(tail):
        order = (*prefix, *tail_order)
        constrained = edges + tuple(zip(order, order[1:]))
        profile = []
        for i in range(len(order) + 1):
            cuts = (((order[i - 1], w),) if i else ())
            cuts += (((w, order[i]),) if i < len(order) else ())
            profile.append(count(n, constrained + cuts))
        if any(profile):
            assert profile[0] > 0 and profile == sorted(profile, reverse=True)
            pos = tail_order.index(u + 1)
            assert profile == profiles.setdefault(pos, profile)
        for j, vertex in enumerate(order, 1):
            recovered[vertex] += sum(profile[:j])
    assert all(value == pairs[w, vertex] for vertex, value in recovered.items())
    assert len(profiles) == len(tail)
    if len(grafts[4]) > 1:
        assert 2 * pairs[w, a] > sum(sum(row[:2]) for row in profiles.values()) * (1 if len(outward) == 1 else 3)
    assert sum(map(sum, profiles.values())) * (1 if len(outward) == 1 else 3) == total
    return len(profiles)


def check_prime(n, edges, spine, grafts):
    s, _, _, t = spine
    b, a, c, w = (grafts[i][0] for i in (1, 2, 3, 4))
    labels = (s, b, a, c, t, w)
    _, comp = closure(n, edges)
    induced = {(x, y) for x, y in combinations(labels, 2) if comp[x] >> y & 1}
    assert induced == {(s, b), (s, c), (s, t), (a, c), (a, t), (t, w)}
    assert all(not (comp[x] >> y & 1) for x, y in combinations((a, b, w), 2))
    for k in range(2, 6):
        for module in combinations(labels, k):
            assert any(0 < sum(comp[x] >> y & 1 for y in module) < k
                       for x in set(labels) - set(module))


def controls(binary):
    print('path_lengths,graft_sizes,order,extensions,witness,x_before_y,conditional_profiles')
    fixtures = (
        ((1, 0, 1), (0, 1, 1, 1, 1, 0)),
        ((1, 4, 1), (1, 1, 1, 1, 1, 2)),
        ((2, 0, 1), (2, 1, -4, 1, 1, 1)),
        ((1, 2, 2), (0, 1, 1, 1, 1, 0)),
        ((2, 3, 2), (0, 1, 1, 1, 2, 1)),
        ((2, 0, 2), (1, 2, 1, -4, 1, 1)),
        ((2, 1, 2), (1, 1, -4, -4, 2, 1)),
        ((2, 5, 2), (1, 1, 1, -4, 2, 1)),
        ((3, 2, 3), (-3, 1, -4, 1, 1, 1)),
    )
    for lengths, sizes in fixtures:
        n, edges, spine, grafts = serial(lengths, sizes)
        check_prime(n, edges, spine, grafts)
        e, pairs = all_counts(n, edges)
        (total, smaller, x, y, _), = batch(binary, [(n, edges)])
        assert e == total and min(pairs[x, y], pairs[y, x]) == smaller
        assert smaller == max(min(k, e - k) for k in pairs.values())
        assert 3 * smaller > total
        if e < 1000:
            assert (e, pairs) == list_extensions(n, edges)
        rows = 0
        if lengths[2] == 2:
            rows = check_tail(n, edges, spine, grafts, e, pairs)
        print(lengths, sizes, n, e, (x, y), pairs[x, y], rows, sep=' | ')


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--binary', required=True)
    args = cli.parse_args()
    census(args.binary)
    controls(args.binary)


if __name__ == '__main__':
    main()
