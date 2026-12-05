#!/usr/bin/env python3
"""Independent exact checks for the serial three-pair proof, using named covers."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations


def reach(labels, edges):
    above = {x: {v for u, v in edges if u == x} for x in labels}
    for middle in labels:
        for x in labels:
            if middle in above[x]:
                above[x].update(above[middle])
    return above


def strict_pairs(labels, edges):
    above = reach(labels, edges)
    out = Counter(x for x, _ in edges)
    into = Counter(y for _, y in edges)
    return {(x, y) for x in labels if out[x] >= 2 for y in above[x] if into[y] >= 2}


def counts(labels, edges):
    """Partition by last vertex and recurse, accumulating all comparisons."""
    labels = sorted(labels)
    index = {x: i for i, x in enumerate(labels)}
    n = len(labels)
    successor = [0] * n
    for x, y in edges:
        successor[index[x]] |= 1 << index[y]

    @cache
    def delete(remaining):
        if remaining == 0:
            return 1, (0,) * (n * n)
        total = 0
        before = [0] * (n * n)
        for j in range(n):
            end = 1 << j
            if not remaining & end or remaining & successor[j]:
                continue
            smaller = remaining ^ end
            ways, internal = delete(smaller)
            total += ways
            for k, value in enumerate(internal):
                before[k] += value
            for i in range(n):
                if smaller & (1 << i):
                    before[i * n + j] += ways
        return total, tuple(before)

    total, before = delete((1 << n) - 1)
    delete.cache_clear()
    return total, {(x, y): before[index[x] * n + index[y]] for x in labels for y in labels}


def extensions(remaining, edges):
    if not remaining:
        yield ()
    for x in sorted(remaining):
        if not any(a == x and b in remaining for a, b in edges):
            for prefix in extensions(remaining - {x}, edges):
                yield (*prefix, x)


def slot_profiles(labels, edges, x, c, expected_orders):
    above = reach(labels, edges)
    private = {c} | (above[c] - above[x])
    assert all(x not in above[y] and y not in above[x] for y in private)
    profiles = defaultdict(Counter)
    orders = set(extensions(labels, edges))
    images = set()
    for order in orders:
        private_order = tuple(y for y in order if y in private)
        i = sum(order.index(y) < order.index(x) for y in private)
        profiles[private_order][i] += 1
        if i:
            left, right = order.index(private_order[i - 1]), order.index(x)
            swapped = (*order[:left], x, *order[left + 1:right], order[left], *order[right + 1:])
            assert swapped in orders and swapped not in images
            assert tuple(y for y in swapped if y in private) == private_order
            images.add(swapped)
    assert len(profiles) == expected_orders
    actual = {key: tuple(p[i] for i in range(len(private) + 1)) for key, p in profiles.items()}
    for values in actual.values():
        assert values[0] > 0 and list(values) == sorted(values, reverse=True)
    total, before = counts(labels, edges)
    assert total == len(orders)
    for y in private:
        assert before[x, y] == sum(sum(p[:order.index(y) + 1]) for order, p in actual.items())
    return actual


def prime_six(labels, edges):
    above = reach(labels, edges)
    for six in combinations(sorted(labels), 6):
        for size in range(2, 6):
            if any(all(len({(v in above[u], u in above[v]) for u in group}) == 1
                       for v in set(six) - set(group)) for group in combinations(six, size)):
                break
        else:
            return six
    raise AssertionError('No prime induced six-point order')


def serial(spine, extras):
    edges = (*zip(spine, spine[1:]), *(tuple(word) for word in extras.split()))
    labels = set(spine) | {x for edge in edges for x in edge}
    u = 'u' if 'u' in spine else 'v'
    assert len(edges) == len(labels) - 1
    assert strict_pairs(labels, edges) == {('s', 'v'), ('s', 't'), (u, 't')}
    return labels, edges


def main():
    for spine, extra in [
        ('svt', 'sb av vf wt'), ('svt', 'As sb av vf wt'),
        ('syvut', 'sb av uf wt'), ('syvut', 'sb ac ce de ev uf wt'),
        ('syxvut', 'sb av uf wt'), ('syxvut', 'sb ac ce de ev uf wt'),
        ('svyt', 'sb av vf wt'), ('svyt', 'sb av vf fg gi fh wt'),
        ('svyt', 'sb av vf fg gi fh wW Wt'),
        ('syvruzt', 'As sb ac ce de ev uf fg gi fh wt tD DE'),
        ('syvklmnopqruzt', 'sb av uf wt'),
    ]:
        labels, edges = serial(spine, extra)
        total, before = counts(labels, edges)
        score = max(min(k, total - k) for k in before.values())
        assert 3 * score > total
        comparison = Fraction(before['w', 'v'], total)
        print(f'{spine} [{extra}] n={len(labels)} extensions={total} balance={Fraction(score, total)} p(w,v)={comparison}')
        if spine == 'svyt':
            profiles = slot_profiles(labels, edges, 'w', 'a', 15 if 'g' in labels else 2)
            for key, values in sorted(profiles.items()):
                print(' ', ''.join(key), values)
            if 'g' in labels:
                by_extra = defaultdict(set)
                for order, values in profiles.items():
                    by_extra[order.index('y')].add(values)
                assert all(len(group) == 1 for group in by_extra.values())
                summed_gap = 0
                for order, values in profiles.items():
                    ranks = sorted(order.index(label) for label in 'ghi')
                    summed_gap += sum(values[ranks[0] + 1:ranks[-1] + 1])
                assert 3 * (before['w', 'h'] - before['w', 'g']) == summed_gap
                assert 3 * (before['w', 'i'] - before['w', 'h']) == summed_gap < total
            if 'W' in labels:
                assert sum(p[0] for p in profiles.values()) > sum(p[1] for p in profiles.values())
        if len(labels) >= 15:
            above = reach(labels, edges)
            triple = next(a for a in combinations(sorted(labels), 3)
                          if all(y not in above[x] and x not in above[y] for x, y in combinations(a, 2)))
            print('  antichain', ''.join(triple), 'prime induced order', ''.join(prime_six(labels, edges)))

    for labels, edge_words, expected in [
        ('abc', 'ab', Fraction(1, 3)), ('abcd', 'ab bd cd', Fraction(1, 3)),
        ('abcd', 'ab da dc', Fraction(1, 3)), ('abcdefg', 'ab bd cd de dg ef', Fraction(1, 3)),
        ('abcd', 'ab cd', Fraction(1, 2)),
    ]:
        total, before = counts(labels, [tuple(word) for word in edge_words.split()])
        score = Fraction(max(min(k, total - k) for k in before.values()), total)
        assert score == expected
        print(f'forest [{edge_words}] extensions={total} balance={score}')


if __name__ == '__main__':
    main()
