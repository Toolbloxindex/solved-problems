#!/usr/bin/env python3
"""Independent exact checks for the binary deletion-intersection witnesses."""

from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path


# Transcribed from Wang–Fang–Li–Fu, arXiv:2601.06503v2, §II.
TERMS = ((6, 6, 3), (4, 8, 3), (6, 9, 3), (4, 11, 3), (2, 13, 5), (1, 13, 6))
EXPECTED_HISTOGRAM = (
    (0, 0), (0, 0), (0, 6), (36, 14), (58, 97), (154, 113),
    (128, 155), (98, 86), (32, 36), (6, 5),
)


def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def published_terms(n, t):
    return [weight * sum(choose(n - a - t + r, i) for i in range(t - r + 1))
            for weight, a, r in TERMS]


def centers(n):
    alternating = ''.join(str(i % 2) for i in range(n))
    return alternating[:n - 4] + ('0110' if n % 2 else '1001'), '10011' + alternating[:n - 5]


def reads_by_length(center):
    """Build the exact subsequence languages by appending or omitting each bit."""
    reads = [{''}] + [set() for _ in center]
    for used, bit in enumerate(center, 1):
        for k in range(used, 0, -1):
            reads[k].update(prefix + bit for prefix in reads[k - 1])
    return reads


def minimum_endpoints(center):
    """Enumerate all five-coordinate selections of the supplied finite center."""
    endpoints = {}
    for positions in combinations(range(len(center)), 5):
        word = ''.join(center[i] for i in positions)
        last = 1 + positions[-1]
        endpoints[word] = min(endpoints.get(word, last), last)
    assert len(endpoints) == 32
    return endpoints


def pairs_with_equal_bits(word):
    return sum(word[i] == word[i + 1] for i in range(len(word) - 1))


def audit_boundary():
    left = minimum_endpoints('100110101010101')
    right = minimum_endpoints('01100101010101')
    assert max(left.values()) == 10
    assert max(right.values()) == 10
    histogram = Counter()
    for p, left_end in left.items():
        for q, right_end in right.items():
            cost = max(left_end + pairs_with_equal_bits(q), right_end + pairs_with_equal_bits(p)) - 5
            histogram[cost, int(p[-1] != q[-1])] += 1
    assert sum(histogram.values()) == 1024
    assert tuple(sum(histogram[s, h] for s in range(10)) for h in (0, 1)) == (512, 512)
    assert tuple(tuple(histogram[s, h] for h in (0, 1)) for s in range(10)) == EXPECTED_HISTOGRAM
    for s in range(-1, 13):
        # P_s is M(9+s,s), since the middle binomial dimension is zero.
        published = sum(published_terms(9 + s, s))
        accepted = sum(count for (cost, parity), count in histogram.items()
                       if cost <= s and parity == s % 2)
        assert accepted - published == {5: 2, 6: 3, 7: 2}.get(s, 0)
        if s >= 0:
            x, y = map(reads_by_length, centers(9 + s))
            assert len(x[9] & y[9]) == accepted
        print(f's={s:2d} H=({histogram[s, 0]:3d},{histogram[s, 1]:3d}) B={accepted:3d} P={published:3d}')


def intersection_profile(x, y):
    """Inclusion–exclusion on prefix languages, processing one read length at a time.

    If the final letters agree, words absent from both shorter-prefix
    intersections must use both final letters. Strip that letter and exclude
    prefixes that also admit it at an earlier occurrence on either side.
    """
    n = len(x)
    assert n == len(y)

    def preceding_prefix_lengths(word):
        last = {}
        preceding = []
        for i, bit in enumerate(word):
            preceding.append(last.get(bit))
            last[bit] = i
        return preceding

    earlier_x, earlier_y = map(preceding_prefix_lengths, (x, y))
    previous = [[1] * (n + 1) for _ in range(n + 1)]
    profile = [1]
    for _ in range(n):
        current = [[0] * (n + 1) for _ in range(n + 1)]
        for i, a in enumerate(x, 1):
            for j, b in enumerate(y, 1):
                value = current[i - 1][j] + current[i][j - 1] - current[i - 1][j - 1]
                if a == b:
                    p, q = earlier_x[i - 1], earlier_y[j - 1]
                    value += previous[i - 1][j - 1]
                    if p is not None:
                        value -= previous[p][j - 1]
                    if q is not None:
                        value -= previous[i - 1][q]
                    if p is not None and q is not None:
                        value += previous[p][q]
                current[i][j] = value
        previous = current
        profile.append(previous[n][n])
    return profile


def audit_profiles():
    fixture_path = Path(__file__).resolve().parents[1] / 'data' / 'witness-13-reads.txt'
    cases = 0
    for n in (*range(13, 36), 49, 50, 51, 60):
        x, y = centers(n)
        counts = intersection_profile(x, y)
        assert max(k for k, count in enumerate(counts) if count) == n - 3
        assert counts[n - 3] == 20 and counts[n - 4] == 20 * n - 166
        if n <= 18:
            reads_x, reads_y = map(reads_by_length, (x, y))
            assert counts == [len(a & b) for a, b in zip(reads_x, reads_y)]
            if n == 13:
                fixture = ''.join(word + '\n' for word in sorted(reads_x[8] & reads_y[8]))
                assert fixture_path.read_text() == fixture
            if n in (13, 14):
                terms = published_terms(n, n - 8)
                assert (counts[8], sum(terms)) == ({13: (155, 154), 14: (221, 219)}[n])
                print(f'cutoff n={n}: common={counts[8]} M terms={terms} sum={sum(terms)}')
        for k in range(9, n - 4):
            t = n - k
            excess = counts[k] - sum(published_terms(n, t))
            expected = 2 * choose(k - 9, t - 5) + 3 * choose(k - 9, t - 6) + 2 * choose(k - 9, t - 7)
            assert excess == expected, (n, t, excess, expected)
            assert (excess > 0) == (n >= 2 * t + 2), (n, t, excess)
            cases += 1
    print('all read lengths at n=13..18 cross-checked against explicit sets')
    print(f'{cases} formula comparisons and 27 LCS checks by inclusion–exclusion')


def audit_published_witnesses():
    # Wang–Fang–Li–Fu §III constructs a pair attaining M.
    for n in range(13, 19):
        middle = ('10' * n)[:n - 8]
        tail_x, tail_y = ('10', '01') if n % 2 else ('01', '10')
        counts = intersection_profile('101010' + middle + tail_x, '011001' + middle + tail_y)
        assert counts[n - 2] == 0
        for t in range(5, n - 7):
            assert counts[n - t] == sum(published_terms(n, t))
    print('Wang–Fang–Li–Fu §III witness equals M for n=13..18 at all conjectured radii')

    # Yiheng Fang §A.3 extends a different radius-four witness by alternating tails.
    for n in range(13, 41):
        x = ('0110011001010' + '10' * n)[:n]
        y = ('1010101010101' + '01' * n)[:n]
        counts = intersection_profile(x, y)
        assert counts[n - 2] == 0
        assert counts[n - 4] == 20 * n - 166
        assert counts[n - 5] - sum(published_terms(n, 5)) == -5
    print('Yiheng Fang §A.3 witness gives M(n,5) - 5 for n=13..40')


if __name__ == '__main__':
    audit_boundary()
    audit_profiles()
    audit_published_witnesses()
