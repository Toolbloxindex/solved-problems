"""Certify five-letter marker images of u_m at an exact rational exponent.

The bispecial decomposition follows Wu, §§2–4 and the earlier campaign
replay. A componentwise invariant handles the infinite tails for strict
bounds above the source's asymptotic critical exponent.
"""
import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

from certify_wu import bispecial, finite_extensions, left_letters, positions, right_letters
from projections import exponent_interval
from words import image, iterate, lcp, lcs, parikh, phi


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def row(vector):
    return (sum(vector), *vector[:-2], vector[-2] + 2 * vector[-1])


def lifted(pairs, projection):
    """List all bispecial factors x projection(w) 0 y over a decoded w."""
    left = {lcs(projection[int(a)], projection[int(b)])
            for a, b in combinations(left_letters(pairs), 2)}
    right = {lcp(projection[int(a)] + '0', projection[int(b)] + '0')[1:]
             for a, b in combinations(right_letters(pairs), 2)}
    for x, y in sorted(product(left, right)):
        extensions = set()
        for a, b in pairs:
            pre, post = projection[int(a)], projection[int(b)] + '0'
            if pre.endswith(x) and post.startswith('0' + y):
                extensions.add((pre[-len(x) - 1], post[len(y) + 1]))
        if bispecial(extensions):
            yield x, y, frozenset(extensions)


def unmarked(projection):
    extensions = {}
    for word in projection:
        block = word + '0'
        for left in range(1, len(block)):
            for right in range(left, len(block)):
                extensions.setdefault(block[left:right], set()).add((block[left - 1], block[right]))
    return {word: pairs for word, pairs in extensions.items() if bispecial(pairs)}


def rich_test(palindrome, pairs, context):
    order = len(pairs) - len(left_letters(pairs)) - len(right_letters(pairs)) + 1
    require(order == (sum(a == b for a, b in pairs) - 1 if palindrome else 0),
            f'nonrich bispecial {context}: {sorted(pairs)}')


def all_returns_in_pieces(texts, word, cover):
    longest_avoiding = 0
    returns = set()
    for text in texts:
        starts = list(positions(text, word))
        if starts:
            longest_avoiding = max(longest_avoiding, starts[0] + len(word) - 1,
                                   len(text) - starts[-1] - 1)
        else:
            longest_avoiding = max(longest_avoiding, len(text))
        for a, b in zip(starts, starts[1:]):
            longest_avoiding = max(longest_avoiding, b - a + len(word) - 2)
            returns.add(text[a:b])
    assert returns and longest_avoiding + 2 <= cover, (word, longest_avoiding, cover)
    return sorted(returns), longest_avoiding + 2


def shortest_in_pieces(texts, word, cover):
    best = cover + 1
    for text in texts:
        starts = positions(text, word)
        previous = next(starts, None)
        for start in starts:
            best = min(best, start - previous)
            previous = start
    assert best + len(word) <= cover, (word, best, cover)
    return best


def source_data(size, level):
    require(size == 10, 'the checker takes a ten-letter source projection')
    alphabet = '0123456789'
    morphism = phi(size)
    last = alphabet[-1]
    base = iterate(morphism, '0', size)
    bigrams = frozenset(zip(base, base[1:]))
    assert bigrams == ({('0', letter) for letter in alphabet[1:]} |
                       {(letter, '0') for letter in alphabet[1:]} | {(last, last)})
    tiles = tuple(iterate(morphism, a, level) for a in alphabet)
    source_cover = 1 + min(map(len, tiles))
    source = tuple(tiles[int(a)] + tiles[int(b)] for a, b in sorted(bigrams))
    last_extensions = frozenset(finite_extensions(image(morphism, base), last))
    assert last_extensions == {('0', '0'), ('0', last), (last, '0')}
    pending = [('', bigrams), (last, last_extensions)]
    exceptions, chains = [], []
    visited = set()
    while pending:
        word, pairs = pending.pop()
        assert word not in visited
        visited.add(word)
        if len(left_letters(pairs)) == len(right_letters(pairs)) == 2:
            returns, covered = all_returns_in_pieces(source, word, source_cover)
            history = {}
            states = []
            state = (pairs, word == word[::-1])
            while state not in history:
                history[state] = len(states)
                (x, y, child), = lifted(state[0], morphism)
                assert x in ('', last) and y in ('', last)
                states.append((state[0], state[1], len(x) + len(y)))
                state = (child, state[1] and x == y)
            chains.append((word, tuple(states), history[state], returns, covered))
        else:
            exceptions.append((word, pairs))
            for x, y, child in lifted(pairs, morphism):
                pending.append((x + image(morphism, word) + '0' + y, child))
    return alphabet, source, tiles, source_cover, exceptions, chains


def verify(projection, data, cutoff, limit=96):
    alphabet, source, tiles, source_cover, source_exceptions, chains = data
    size = len(alphabet)
    require(len(projection) == len(set(projection)) == size, 'images must be distinct')
    require(all(p.startswith('0') and '0' not in p[1:] and p[1:] == p[:0:-1]
                for p in projection), 'images must be a marker followed by a palindrome')
    require(set(''.join(projection)) == set('01234'), 'image must use exactly five letters')
    h = tuple(map(len, projection))
    q = cutoff - 1
    largest = (Fraction(1), None)
    chain_log = []
    for seed, states, cycle, returns, covered in chains:
        affixes = []
        for pairs, palindrome, extension in states:
            (x, y, extensions), = lifted(pairs, projection)
            rich_test(palindrome and x == y[::-1], extensions, (seed, len(affixes)))
            affixes.append((len(x) + 1 + len(y), extension))
        # M*1 - 1 has first coordinate size-1, last coordinate 2,
        # and all other coordinates zero. It dominates each update bookend.
        constant = max(1, (max(a for a, _ in affixes) + sum(h) - 1) // sum(h))
        assert dot(h, (constant,) * size) >= max(a for a, _ in affixes)
        for r in returns:
            v, ret = parikh(seed, alphabet), parikh(r, alphabet)
            local_max = Fraction(1)
            index = 0
            for n in range(limit + 1):
                affix, bookend = affixes[index]
                length, distance = dot(h, v) + affix, dot(h, ret)
                exponent = 1 + Fraction(length, distance)
                context = {'seed': seed, 'return': r, 'step': n,
                           'length': length, 'period': distance}
                require(exponent <= cutoff, f'chain power {exponent}: {context}')
                if exponent > largest[0]:
                    largest = exponent, context
                local_max = max(local_max, exponent)
                difference = [q.numerator * b - q.denominator * a
                              for a, b in zip(v, ret, strict=True)]
                if min(difference) >= constant * q.denominator:
                    chain_log.append({**context, 'source_coverage_required': covered,
                                      'cycle': cycle, 'states': len(states),
                                      'affixes': affixes, 'constant': constant,
                                      'difference_numerator': difference,
                                      'max_checked_exponent': str(local_max)})
                    break
                v = list(row(v))
                v[0] += 1
                v[-1] += bookend
                ret = row(ret)
                index = index + 1 if index + 1 < len(states) else cycle
            else:
                raise ValueError(f'no tail invariant entry for {seed!r} and {r!r}')

    exceptional = unmarked(projection)
    for w, pairs in source_exceptions:
        for x, y, extensions in lifted(pairs, projection):
            projected_factor = x + image(projection, w) + '0' + y
            assert projected_factor not in exceptional
            exceptional[projected_factor] = extensions
    candidate = tuple(image(projection, piece) for piece in source)
    cover = 1 + min(len(image(projection, block)) for block in tiles)
    checked = []
    for w, pairs in sorted(exceptional.items()):
        rich_test(w == w[::-1], pairs, w)
        distance = shortest_in_pieces(candidate, w, cover) if w else 1
        exponent = 1 + Fraction(len(w), distance)
        require(exponent <= cutoff, f'exceptional power {exponent}: {w!r}, period {distance}')
        if exponent > largest[0]:
            largest = exponent, {'factor': w, 'length': len(w), 'period': distance}
        checked.append({'factor': w, 'period': distance, 'extensions': sorted(pairs)})
    return {'projection': projection, 'cutoff': str(cutoff), 'largest_checked_exponent': str(largest[0]),
            'largest_checked_witness': largest[1], 'source_coverage': source_cover,
            'projected_coverage': cover, 'source_tiles_total_length': sum(map(len, source)),
            'projected_tiles_total_length': sum(map(len, candidate)), 'source_exceptions': len(source_exceptions),
            'chains': len(chains), 'exceptional_checks': checked, 'tail_checks': chain_log}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='+', type=Path, help='projection JSON or search log')
    parser.add_argument('--cutoff', type=Fraction, default=Fraction(2059285, 1000000))
    parser.add_argument('--level', type=int, default=12)
    parser.add_argument('--limit', type=int, default=96)
    parser.add_argument('--max-candidates', type=int, default=0)
    args = parser.parse_args()
    assert args.cutoff < exponent_interval(4)[0]
    data = {}
    projections = {}
    for filename in args.inputs:
        if filename.suffix == '.json':
            item = json.loads(filename.read_text())
            projections[tuple(item['projection'])] = None
        else:
            for line in filename.read_text().splitlines():
                if line.startswith('survivor 10 '):
                    projections[tuple(line.split()[3:])] = None
    failed = {}
    visited = 0
    for candidate in projections:
        size = len(candidate)
        if size not in data:
            data[size] = source_data(size, args.level)
        try:
            checked = verify(candidate, data[size], args.cutoff, args.limit)
        except ValueError as exc:
            key = str(exc).split(':')[0]
            failed[key] = failed.get(key, 0) + 1
        else:
            print(json.dumps(checked, indent=2))
            return
        visited += 1
        if visited == args.max_candidates:
            break
    print(json.dumps({'visited': visited, 'failures': failed}, indent=2))
    if any(path.suffix == '.json' for path in args.inputs):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
