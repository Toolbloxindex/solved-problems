"""Independent Stage 11 certificate audit, with orbit signatures in median coordinates."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path

STAGE = Path(__file__).resolve().parents[1] / 'stage-11'
ANCHORS = (0, 15, 51)
MEDIAN = 3
WORDS = range(1 << 12)
BLOCKS = (3, 12, 48, 4032)


def distance(x, y):
    return (x ^ y).bit_count()


def trim(points, fixed):
    return [word for word in points if all(distance(word, pin) <= 8 for pin in fixed)]


def domain_and_pins():
    base, exceptional = [], []
    for word in WORDS:
        median_relative = word ^ MEDIAN
        weight = median_relative.bit_count()
        if weight % 2:
            continue
        distances = [weight + 2 - 2 * (median_relative & block).bit_count()
                     for block in BLOCKS[:3]]
        assert distances == [distance(word, anchor) for anchor in ANCHORS]
        if max(distances) <= 8:
            (exceptional if distances.count(8) == 1 else base).append(word)
    return base, exceptional


def signature(left, right):
    """Classify an unordered pair, with a repeated point for a singleton."""
    left ^= MEDIAN
    right ^= MEDIAN
    cells = (left & right, left & ~right, right & ~left, ~(left | right))
    profiles = [tuple((cell & block).bit_count() for cell in cells) for block in BLOCKS]
    swapped = [(both, right_only, left_only, neither)
               for both, left_only, right_only, neither in profiles]
    return min((tuple(sorted(view[:3])), view[3]) for view in (profiles, swapped))


def conflicts(words, colors):
    assert len(words) == len(colors) and len(words) == len(set(words))
    assert all(type(color) is int and color in range(13) for color in colors)
    groups = [[] for _ in range(13)]
    for word, color in zip(words, colors, strict=True):
        groups[color].append(word)
    return {(x, y) for group in groups for x, y in combinations(group, 2)
            if distance(x, y) == 8}


def check_split(words, pins, row):
    edge = tuple(row['edge'])
    assert conflicts(words, row['colors']) == {edge}
    child = trim(words, edge)
    assert set(pins + edge) <= set(child)
    assert not conflicts(child, row['child_colors'])

    index = {word: i for i, word in enumerate(words, 1)}
    units = {(index[word],) for word in set(pins + edge)}
    far_pairs = {(-index[x], -index[y]) for x, y in combinations(words, 2)
                 if distance(x, y) > 8}
    outside = tuple(index[word] for word in words if word not in set(child))
    assert outside
    for literal in outside:
        assert any((-endpoint, -literal) in far_pairs or (-literal, -endpoint) in far_pairs
                   for (endpoint,) in units)

    prefix = STAGE / 'nonadjacent-rup' / '-'.join(map(str, pins))
    header, *lines = prefix.with_suffix('.cnf').read_text().splitlines()
    supplied = [tuple(map(int, line.split())) for line in lines]
    claim_clauses = [(index[word],) for word in pins + edge] + list(far_pairs) + [outside]
    assert header.split() == ['p', 'cnf', str(len(words)), str(len(supplied))]
    assert all(clause[-1] == 0 for clause in supplied)
    assert Counter(clause[:-1] for clause in supplied) == Counter(claim_clauses)
    assert prefix.with_suffix('.rup').read_text().split() == ['0']
    # Without the miss clause the pinned points and both ends of the edge are a model.
    positive = {literal for (literal,) in units}
    assert all(any(lit in positive if lit > 0 else -lit not in positive for lit in clause)
               for clause in claim_clauses[:-1])
    print(f'split {pins}: edge={edge}, trim={len(words)}, child={len(child)}, '
          f'miss_literals={len(outside)}, clauses={len(supplied)}')


def check_coverage():
    base, exceptional = domain_and_pins()
    print(f'base={len(base)}, exceptional={len(exceptional)}')
    expected_singletons = Counter(signature(x, x) for x in exceptional)
    classified = {d: Counter() for d in (2, 4, 6, 8, 10, 12)}
    for x, y in combinations(exceptional, 2):
        classified[distance(x, y)][signature(x, y)] += 1
    assert all(len(set(a) & set(b)) == 0 for a, b in combinations(classified.values(), 2))
    print('pairs by distance (labeled, orbits):',
          {d: (sum(c.values()), len(c)) for d, c in classified.items()})
    print('singleton orbit sizes:', sorted(expected_singletons.values()))
    assert not conflicts(base, json.loads((STAGE / 'double13-tabu.json').read_text())['colors'])

    actual_singletons = Counter()
    for row in json.loads((STAGE / 'single-pin.json').read_text()):
        x = row['pin']
        assert x in exceptional
        assert not conflicts(sorted(trim(base, (x,)) + [x]), row['colors'])
        actual_singletons[signature(x, x)] += 1
    assert actual_singletons == Counter(expected_singletons.keys())

    actual_pairs = Counter()
    expected_pairs = classified[2] | classified[4] | classified[6]
    counts = Counter()
    for name in ('pair-pin.jsonl', 'pair-fallback.jsonl', 'pair-warm.jsonl'):
        for line in (STAGE / name).read_text().splitlines():
            row = json.loads(line)
            x, y = pins = tuple(row['pins'])
            assert x < y and x in exceptional and y in exceptional
            if distance(x, y) > 6:
                continue
            actual_pairs[signature(x, y)] += 1
            words = sorted(trim(base, pins) + list(pins))
            if 'edge' in row:
                check_split(words, pins, row)
                counts['split'] += 1
            else:
                assert not conflicts(words, row['colors'])
                counts['full'] += 1
    assert actual_pairs == Counter(expected_pairs.keys())
    broken_inventory = actual_pairs.copy()
    broken_inventory.pop(next(iter(broken_inventory)))
    assert broken_inventory != Counter(expected_pairs.keys())
    print('pair certificate coverage:', dict(counts), 'labeled:', sum(expected_pairs.values()))
    print('negative controls: deleting an orbit row breaks coverage and deleting either '
          'final miss clause leaves a model')


def affine_rank(points):
    # Rank modulo a prime certifies a lower bound for real affine rank.
    basis = {}
    prime = 101
    for word in points[1:]:
        vector = [((word >> i) & 1) - ((points[0] >> i) & 1) for i in range(12)]
        for i in range(12):
            if vector[i] % prime == 0:
                continue
            if i not in basis:
                scale = pow(vector[i], -1, prime)
                basis[i] = [v * scale % prime for v in vector]
                break
            vector = [(v - vector[i] * b) % prime for v, b in zip(vector, basis[i])]
    return len(basis)


def check_example():
    record = json.loads((STAGE / 'boundary.json').read_text())
    words, colors = record['points'], record['colors']
    assert tuple(record['triangle']) == ANCHORS
    assert not conflicts(words, colors)
    assert len({*record['four_clique']}) == 4 and set(record['four_clique']) <= set(words)
    assert all(distance(a, b) == 8 for a, b in combinations(record['four_clique'], 2))
    assert max(distance(a, b) for a, b in combinations(words, 2)) == 8
    adjacent = {word: set() for word in words}
    for x, y in combinations(words, 2):
        if distance(x, y) == 8:
            adjacent[x].add(y)
            adjacent[y].add(x)
    component = {words[0]}
    pending = list(component)
    while pending:
        new = adjacent[pending.pop()] - component
        pending.extend(new)
        component.update(new)
    assert component == set(words)
    radius = min(max(distance(word, center) for word in words) for center in WORDS)
    print(f'example: {len(words)} vertices, {sum(map(len, adjacent.values()))//2} edges, '
          f'{len(set(colors))} colors, affine rank {affine_rank(words)}, minimum cube radius {radius}')

    # Remove all anchors, then make the input odd and reorder coordinates and anchors.
    def move(word):
        return int(f'{word:012b}'[::-1], 2) ^ 1

    outside = [move(word) for word in words if word not in ANCHORS]
    moved_anchors = [move(a) for a in reversed(ANCHORS)]
    assert not set(outside) & set(moved_anchors)
    assert all(word.bit_count() % 2 == 1 for word in outside + moved_anchors)
    assert all(distance(a, b) == 4 for a, b in combinations(moved_anchors, 2))
    assert trim(outside, moved_anchors) == outside
    assert max(distance(x, y) for x, y in combinations(outside, 2)) == 8
    pins = [word for word in outside if sum(distance(word, a) == 8 for a in moved_anchors) == 1]
    assert set(pins) == {move(x) for x in record['pins']} and len(pins) == 2
    assert distance(*pins) <= 6
    print(f'odd example with all anchors external: {len(outside)} vertices, pin distance {distance(*pins)}')


if __name__ == '__main__':
    check_coverage()
    check_example()
