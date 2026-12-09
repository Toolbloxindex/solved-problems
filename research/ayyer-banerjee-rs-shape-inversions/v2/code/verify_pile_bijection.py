"""Finite checks for the two-word Robinson–Schensted bijection."""

from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import permutations
from math import factorial, prod


def inversions(word):
    return sum(a > b for j, b in enumerate(word) for a in word[:j])


def insertion(word):
    """Return column heights and the word bumped from the top row."""
    rows = []
    bumped = []
    for value in word:
        for index, row in enumerate(rows):
            col = bisect_left(row, value)
            if col == len(row):
                row.append(value)
                break
            row[col], value = value, row[col]
            if index == 0:
                bumped.append(value)
        else:
            rows.append([value])
    heights = tuple(
        sum(len(row) > col for row in rows) for col in range(len(rows[0]))
    ) if rows else ()
    return heights, tuple(bumped)


def ending_lengths(word):
    """Quadratic longest-increasing-subsequence computation."""
    lengths = []
    for index, value in enumerate(word):
        lengths.append(1 + max(
            (lengths[j] for j in range(index) if word[j] < value), default=0
        ))
    return tuple(lengths)


def label_words(word):
    positions = ending_lengths(word)
    by_value = dict(zip(word, positions, strict=True))
    values = tuple(by_value[value] for value in sorted(word))
    return positions, values, by_value


def shorten(word):
    seen = set()
    remaining = []
    for label in word:
        if label in seen:
            remaining.append(label)
        seen.add(label)
    return tuple(remaining)


def decode(positions, values):
    piles = defaultdict(list)
    for value, label in enumerate(values, 1):
        piles[label].append(value)
    return tuple(piles[label].pop() for label in positions)


def baseline(heights):
    return sum(height * (height - 1) // 2 for height in heights)


def colored(colors, limit):
    counts = [1] + [0] * limit
    for _ in range(colors):
        for size in range(1, limit + 1):
            for degree in range(size, limit + 1):
                counts[degree] += counts[degree - size]
    return counts


def check_permutations(limit):
    total = valid = pairs = 0
    boundary = None
    for size in range(1, limit + 1):
        counts = Counter()
        shapes = set()
        for word in permutations(range(1, size + 1)):
            total += 1
            shape, bumped = insertion(word)
            bumped_shape, _ = insertion(bumped)
            assert bumped_shape == tuple(height - 1 for height in shape if height > 1)
            excess = inversions(word) - baseline(shape)
            bumped_excess = inversions(bumped) - baseline(bumped_shape)
            positions, values, labels = label_words(word)
            degree = inversions(positions) + inversions(values)
            inherited_positions = tuple(labels[value] for value in bumped)
            inherited_values = tuple(labels[value] for value in sorted(bumped))
            assert inherited_positions == shorten(positions)
            assert inherited_values == shorten(values)
            assert inversions(word) == baseline(Counter(positions).values()) + degree
            trimmed_degree = inversions(inherited_positions) + inversions(inherited_values)
            double_pairs = sum(
                inherited_positions[i] > inherited_positions[j] and bumped[i] < bumped[j]
                for j in range(len(bumped)) for i in range(j)
            )
            assert excess - bumped_excess == degree - trimmed_degree + 2 * double_pairs
            assert 0 <= bumped_excess <= excess
            if excess > 0:
                assert bumped_excess < excess
            shapes.add(shape)
            pile_sizes = tuple(sorted(Counter(positions).values(), reverse=True))
            if excess >= shape[-1]:
                if excess == shape[-1] and pile_sizes != shape and boundary is None:
                    boundary = word, shape, pile_sizes, excess
                continue
            valid += 1
            assert pile_sizes == shape
            assert degree == excess
            assert decode(positions, values) == word
            counts[shape, excess] += 1

        for shape in shapes:
            orders = factorial(len(shape)) // prod(
                factorial(c) for c in Counter(shape).values()
            )
            coefficients = colored(2 * (len(shape) - 1), shape[-1] - 1)
            for degree, coefficient in enumerate(coefficients):
                assert counts[shape, degree] == orders * coefficient
                pairs += 1
    print(f"Permutations through {limit}: {total}; admissible permutations: {valid}")
    print(f"Admissible (shape, excess) pairs: {pairs}")
    print(f"First pile-size mismatch at the strict boundary: {boundary}")


def small_inversion_words(multiplicities, limit):
    """Append each possible label with the exact charge from earlier labels."""
    counts = list(multiplicities)
    prefix = []
    words = [[] for _ in range(limit + 1)]

    def visit(degree):
        if len(prefix) == sum(multiplicities):
            words[degree].append(tuple(prefix))
            return
        above = 0
        for label in reversed(range(len(counts))):
            if counts[label] and degree + above <= limit:
                counts[label] -= 1
                prefix.append(label + 1)
                visit(degree + above)
                prefix.pop()
                counts[label] += 1
            above += multiplicities[label] - counts[label]

    visit(0)
    return words


def check_word_pairs():
    compositions = (
        (1,), (6,), (1, 4), (3, 5), (5, 3), (3, 3, 3),
        (4, 3, 5), (5, 7, 6), (7, 7, 7, 7), (6, 8, 7, 6, 10),
    )
    pair_total = 0
    for heights in compositions:
        limit = min(heights) - 1
        words = small_inversion_words(heights, limit)
        candidates = set()
        counts = [0] * (limit + 1)
        for left_degree, position_words in enumerate(words):
            for right_degree in range(limit - left_degree + 1):
                for positions in position_words:
                    assert inversions(positions) == left_degree
                    for values in words[right_degree]:
                        assert inversions(values) == right_degree
                        word = decode(positions, values)
                        assert word not in candidates
                        candidates.add(word)
                        shape, _ = insertion(word)
                        assert shape == tuple(sorted(heights, reverse=True))
                        degree = left_degree + right_degree
                        assert inversions(word) - baseline(shape) == degree
                        assert label_words(word)[:2] == (positions, values)
                        counts[degree] += 1
        assert counts == colored(2 * (len(heights) - 1), limit)
        pair_total += len(candidates)
        print(f"Ordered heights {heights}: {counts}")
    print(f"Total word pairs: {pair_total}")


if __name__ == "__main__":
    check_permutations(8)
    check_word_pairs()
