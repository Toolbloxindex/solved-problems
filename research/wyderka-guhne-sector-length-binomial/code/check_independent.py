"""Independent exact checks for the fixed-weight Pauli certificates."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import re


def johnson_row(r, m, s):
    # Multiply a distance matrix by the distance-one matrix. At distance a,
    # a^2 swaps decrease the distance and (r-a)(m-a) increase it.
    first = (r - s) * (m - s) - s
    previous, current = 0, 1
    for a in range(r + 1):
        yield current
        numerator = ((first - a * (r + m - 2 * a)) * current
                     - (r - a + 1) * (m - a + 1) * previous)
        following, remainder = divmod(numerator, (a + 1)**2)
        assert remainder == 0
        previous, current = current, following
    assert current == 0


def label_counts(t, ordinary):
    # Count by number of mismatches against reference letter 1.
    counts = [1]
    for alternatives in [-1] * t + [2] * ordinary:
        counts = ([1] + [counts[i] + alternatives * counts[i - 1]
                         for i in range(1, len(counts))]
                  + [alternatives * counts[-1]])
    return counts


def read_certificate_table():
    source = Path(__file__).resolve().parents[1] / 'data' / 'certificates.md'
    tables = ({}, {})
    for line in source.read_text().splitlines():
        match = re.fullmatch(r'\| (\d+) \| (\d+) \|\s*(-?\d*)\s*\|\s*(-?\d*)\s*\|', line)
        if match:
            a, d, *columns = match.groups()
            assert int(d) % 2 == 1
            for table, entry in zip(tables, columns, strict=True):
                if entry:
                    table[int(a), int(d)] = int(entry)
    assert [len(table) for table in tables] == [6, 12]
    return tables


def direct_row_action(n, k, t, s, edges):
    # Apply the matrix to a signed vector at the all-1 reference support.
    # Pair-site signs come from support occupancy. Label sums use the full
    # three-letter alphabet grouped only by matches against the anchor.
    reference = set(range(k))
    total = 0
    for support_tuple in combinations(range(n), k):
        support = set(support_tuple)
        if not all(i in support for i in range(t)):
            continue
        sign = 1
        for i in range(s):
            sign *= int(t + i in support) - int(k + i in support)
        if sign:
            a = len(support - reference)
            labels = label_counts(t, k - a - t)
            total += sign * 3**a * sum(edges.get((a, d), 0) * count
                                      for d, count in enumerate(labels))
    return total


def finite_certificates():
    targets = [(8, 4, 32, 8, Fraction(1575, 16)),
               (13, 6, 3265920, 13, Fraction(31834, 105))]
    for target, edges in zip(targets, read_certificate_table(), strict=True):
        n, k, scale, zero_count, smallest = target
        m = n - k
        bound = scale * comb(n, k)
        size = 3**k * comb(n, k)
        spectrum = []
        for t in range(k + 1):
            r = k - t
            for s in range(r + 1):
                action = 0
                for a, distance in enumerate(johnson_row(r, m, s)):
                    labels = label_counts(t, r - a)
                    action += distance * 3**a * sum(
                        edges.get((a, d), 0) * count for d, count in enumerate(labels))
                assert action == direct_row_action(n, k, t, s, edges)
                spectral_value = bound + action - scale * size * (t == s == 0)
                previous = comb(n - t, s - 1) if s else 0
                multiplicity = comb(n, t) * 2**t * (comb(n - t, s) - previous)
                spectrum.append((spectral_value, multiplicity))
        values = [value for value, _ in spectrum]
        assert min(values) == 0 and values.count(0) == zero_count
        assert Fraction(min(value for value in values if value), scale) == smallest
        assert sum(count for _, count in spectrum) == size
        assert sum(value * count for value, count in spectrum) == size * (bound - scale)
        print(f'{n=}, {k=}: {len(values)} direct row actions and recurrence eigenvalues; '
              f'{zero_count} zeros, minimum positive {smallest}; dimension and trace match')


def linear_family():
    samples = 0
    for k in range(3, 29):
        for m in (3*k - 5, 3*k - 4, 3*k - 3, 3*k - 2, 5*k):
            scale = 2**k * lcm(*(comb(m, a) for a in range(k + 1)))
            for t in range(k + 1):
                r = k - t
                for s in range(r + 1):
                    value = scale * (1 - 3**k * (t == s == 0))
                    for a, distance in enumerate(johnson_row(r, m, s)):
                        # Twice the odd-label sum from the counts at +1 and -1.
                        odd_twice = 3**(r - a) * (t == 0) - 2**t * (-1)**(r - a)
                        value += (scale // (2**k * comb(m, a))) * odd_twice * 3**a * distance
                    assert value >= 0
                    if s == 0:
                        assert value == 0
                    samples += 1
    print(f'{samples} exact indexed checks of the general family by distance recurrence')


def witness():
    # Direct graph-state amplitudes, multiplied by eight to be signed integers.
    edges = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
    signs = [(-1)**sum((word >> i & 1) * (word >> j & 1) for i, j in edges)
             for word in range(64)]
    counts = Counter()
    for flips in range(64):
        for phases in range(64):
            value = sum(signs[word] * signs[word ^ flips] * (-1)**((word & phases).bit_count())
                        for word in range(64))
            # The Pauli phase i^(number of Y factors) has modulus one.
            assert abs(value) in (0, 64)
            if value:
                counts[(flips | phases).bit_count()] += 1
    assert counts == {0: 1, 4: 45, 6: 18}
    assert counts[4] > comb(7, 4)
    assert counts[4] * comb(5, 2) + counts[6] == 468 > comb(11, 6)
    print('Direct graph-state amplitudes give A4=45 after one pad and A6=468 after five pads')


if __name__ == '__main__':
    finite_certificates()
    linear_family()
    witness()
