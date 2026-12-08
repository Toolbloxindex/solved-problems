"""Independent exact replay for the pinned five-letter projection.

Uses one genuine substituted prefix for coverage, enumerates every possible
marker affix directly, and propagates scaled difference vectors directly.
It imports no code from the search or the first checker.
"""
import json
import re
from collections import defaultdict
from pathlib import Path


ALPHABET = '0123456789'
SOURCE = tuple('0' + str(i + 1) if i < 9 else '099' for i in range(10))


def morph(codes, text):
    return ''.join(codes[int(c)] for c in text)


def iterated(text, n):
    for _ in range(n):
        text = morph(SOURCE, text)
    return text


def bilateral(pairs):
    return len({a for a, _ in pairs}) >= 2 and len({b for _, b in pairs}) >= 2


def lifts(codes, pairs):
    lifted = defaultdict(set)
    for a, b in pairs:
        left = codes[int(a)]
        right = codes[int(b)][1:] + '0'
        for i in range(len(left)):
            for j in range(len(right)):
                left_end = len(left) - i
                lifted[left[left_end:], right[:j]].add((left[left_end - 1], right[j]))
    return {xy: frozenset(ext) for xy, ext in lifted.items() if bilateral(ext)}


def occurrence_starts(text, pattern):
    return [match.start() for match in re.finditer(r'(?=' + re.escape(pattern) + ')', text)]


def return_words(text, word, cover):
    starts = occurrence_starts(text, word)
    assert len(starts) >= 2
    longest = max(starts[0] + len(word) - 1, len(text) - starts[-1] - 1,
                  max(b - a + len(word) - 2 for a, b in zip(starts, starts[1:])))
    assert longest + 2 <= cover
    return {text[a:b] for a, b in zip(starts, starts[1:])}


def distance(text, word, cover):
    if not word:
        return 1
    starts = occurrence_starts(text, word)
    best = min(b - a for a, b in zip(starts, starts[1:]))
    assert len(word) + best <= cover
    return best


def inspect_richness(pairs, palindrome):
    left, right = ({pair[i] for pair in pairs} for i in (0, 1))
    assert len(pairs) - len(left) - len(right) + 1 == (
        sum(a == b for a, b in pairs) - 1 if palindrome else 0)


def matrix_action(vector):
    result = [0] * 10
    for column, code in enumerate(SOURCE):
        for letter in code:
            result[int(letter)] += vector[column]
    return result


def audit_chain(seed, extensions, returns, codes, weights, records):
    bookends = []
    seen = {}
    state = (extensions, seed == seed[::-1])
    while state not in seen:
        seen[state] = len(bookends)
        pairs, palindrome = state
        (((left, right), projected),) = lifts(codes, pairs).items()
        inspect_richness(projected, palindrome and left == right[::-1])
        (((x, y), child),) = lifts(SOURCE, pairs).items()
        assert set(x + y) <= {'9'}
        bookends.append((len(left) + 1 + len(right), len(x + y)))
        state = (child, palindrome and x == y)
    cycle = seen[state]
    max_affix = max(a for a, _ in bookends)
    for r in returns:
        record = records.pop((seed, r))
        k = record['constant']
        assert k >= 1 and k * sum(weights) >= max_affix
        assert all(moved - k >= bookend for moved, bookend in
                   zip(matrix_action([k] * 10), (1, 0, 0, 0, 0, 0, 0, 0, 0, 2)))
        delta = [18 * r.count(c) - 17 * seed.count(c) for c in ALPHABET]
        state_index = 0
        for _ in range(record['step'] + 1):
            affix, bookend = bookends[state_index]
            assert sum(a * b for a, b in zip(delta, weights)) >= 17 * affix
            end = delta
            delta = matrix_action(delta)
            delta[0] -= 17
            delta[9] -= 17 * bookend
            state_index = state_index + 1 if state_index + 1 < len(bookends) else cycle
        assert end == record['difference_numerator']
        assert min(end) >= 17 * k


def audit():
    certificate = json.loads(Path('data/stage3-certificate-35-17.json').read_text())
    codes = tuple(json.loads(Path('data/stage3-projection.json').read_text())['projection'])
    assert list(codes) == certificate['projection']
    assert len(codes) == len(set(codes)) == 10
    assert set(''.join(codes)) == set('01234')
    assert all(w[0] == '0' and '0' not in w[1:] and w[1:] == w[:0:-1] for w in codes)
    assert certificate['cutoff'] == '35/17'
    assert 37**4 < 18**5
    weights = tuple(map(len, codes))
    base = iterated('0', 10)
    pairs = frozenset(zip(base, base[1:]))
    assert pairs == frozenset([('0', a) for a in ALPHABET[1:]] +
                              [(a, '0') for a in ALPHABET[1:]] + [('9', '9')])
    tiles = tuple(iterated(c, 12) for c in ALPHABET)
    cover = min(map(len, tiles)) + 1
    project_cover = min(len(morph(codes, t)) for t in tiles) + 1
    assert cover == certificate['source_coverage']
    assert project_cover == certificate['projected_coverage']
    source_text = morph(tiles, base)
    projected_text = morph(codes, source_text)
    records = {(e['seed'], e['return']): e for e in certificate['tail_checks']}
    assert len(records) == len(certificate['tail_checks'])
    tails = len(records)
    exceptions = defaultdict(set)
    for code in codes:
        tile = code + '0'
        for start in range(1, len(tile)):
            for end in range(start, len(tile)):
                exceptions[tile[start:end]].add((tile[start - 1], tile[end]))
    exceptions = {w: ext for w, ext in exceptions.items() if bilateral(ext)}
    last_extensions = frozenset((source_text[i - 1], source_text[i + 1])
                                for i in occurrence_starts(source_text, '9')
                                if 0 < i < len(source_text) - 1)
    assert last_extensions == {('0', '0'), ('0', '9'), ('9', '0')}
    pending = [('', pairs), ('9', last_extensions)]
    seen = set()
    seed_count = 0
    while pending:
        word, ext = pending.pop()
        assert word not in seen
        seen.add(word)
        two_by_two = all(len({pair[i] for pair in ext}) == 2 for i in (0, 1))
        if two_by_two:
            seed_count += 1
            audit_chain(word, ext, return_words(source_text, word, cover), codes, weights, records)
        else:
            for (x, y), graph in lifts(codes, ext).items():
                lifted_word = x + morph(codes, word) + '0' + y
                assert lifted_word not in exceptions
                exceptions[lifted_word] = graph
            for (x, y), graph in lifts(SOURCE, ext).items():
                pending.append((x + morph(SOURCE, word) + '0' + y, graph))
    assert not records
    assert seed_count == certificate['chains']
    assert len(seen) - seed_count == certificate['source_exceptions']
    expected = {item['factor']: item for item in certificate['exceptional_checks']}
    assert exceptions.keys() == expected.keys()
    for word, pairs in exceptions.items():
        inspect_richness(pairs, word == word[::-1])
        assert pairs == {tuple(pair) for pair in expected[word]['extensions']}
        p = distance(projected_text, word, project_cover)
        assert p == expected[word]['period'] and 17 * len(word) <= 18 * p
    witness = '20101101001011010201011010010110102'
    assert len(witness) == 35 and witness[:-17] == witness[17:]
    assert projected_text[34:69] == witness
    assert all(witness[:-p] != witness[p:] for p in range(1, 17))
    print(json.dumps({'exceptional_factors': len(exceptions), 'source_chains': seed_count,
                      'return_invariants': tails, 'witness_offset': 34, 'witness': witness,
                      'critical_exponent': '35/17', 'strict_comparison_gap': 18**5 - 37**4},
                     indent=2))


if __name__ == '__main__':
    audit()
