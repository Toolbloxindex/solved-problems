#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay five-chart profiles via exact multiset meet-in-the-middle."""
from collections import defaultdict, Counter
from itertools import combinations_with_replacement, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data/stage17'


def cyclic_min(word):
    return min(word[r:] + word[:r] for r in range(5))


def totals(histograms):
    return tuple(map(sum, zip(*histograms)))


def profiles():
    groups = defaultdict(list)
    for initial in product(range(5), repeat=4):
        word = (*initial, -sum(initial) % 5)
        if word != cyclic_min(word) or len(set(word)) == 1:
            continue
        half = tuple(3 * (a + b) % 5 for a, b in zip(word, word[1:] + word[:1]))
        h = tuple(seq.count(d) for seq in (word, half) for d in range(5))
        groups[h].append(min(
            (0,) + tuple(sum(rot[:s]) % 5 for s in range(1, 5))
            for r in range(5) for rot in (word[r:] + word[:r],)
        ))
    histograms = sorted(groups)
    pairs = defaultdict(list)
    for i, j in combinations_with_replacement(range(len(histograms)), 2):
        pairs[totals((histograms[i], histograms[j]))].append((i, j))
    targets = [
        tuple(5 * (2 - v) for v in aff) * 2
        for aff in product(range(3), repeat=5) if sum(aff) == 5
    ]
    accepted = set()
    expanded = set()
    for i, j, k in combinations_with_replacement(range(len(histograms)), 3):
        part = totals(histograms[r] for r in (i, j, k))
        for target in targets:
            for a, b in pairs.get(tuple(x - y for x, y in zip(target, part)), ()):
                if b > i:
                    continue
                indices = (a, b, i, j, k)
                assert indices not in accepted
                accepted.add(indices)
                affine = tuple(2 - v // 5 for v in target[:5])
                for words in product(*(groups[histograms[r]] for r in indices)):
                    expanded.add((affine, *sorted(words)))
    return len(histograms), len(accepted), expanded


def text(result):
    n, m, expanded = result
    yield f'{n} {m} {len(expanded)}'
    for row in sorted(expanded):
        yield ' '.join(''.join(map(str, word)) for word in row)


def coefficients(chart):
    return tuple(-sum(v * s**(4 - k) for s, v in enumerate(chart)) % 5
                 for k in (3, 4))


if __name__ == '__main__':
    result = profiles()
    assert '\n'.join(text(result)) + '\n' == (DATA / 'charts.txt').read_text()
    n, m, expanded = result
    assert {row[0] for row in expanded} == {(1, 1, 1, 1, 1)}
    counts = Counter()
    for _, *words in expanded:
        coeff = [coefficients(w) for w in words]
        quartic = sum(q != 0 for _, q in coeff)
        cubic = sum(a != 0 for a, _ in coeff) if quartic == 0 else '-'
        counts[quartic, cubic] += 1
    print('histograms', n, 'multisets', m, 'profiles', len(expanded))
    for (q, a), count in sorted(counts.items()):
        print('quartic', q, 'cubic_if_no_quartic', a, 'profiles', count)
