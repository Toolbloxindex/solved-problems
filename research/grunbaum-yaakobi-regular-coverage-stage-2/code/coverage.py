"""Exact cover-time computations for finite, simple, covering edge families."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def masks(edges):
    return tuple(sum(1 << v for v in edge) for edge in edges)


def expectation(counts, denominator):
    return sum((Fraction(value * denominator, hit)
                for hit, value in counts.items() if value), Fraction(0))


def inclusion_exclusion(n, edges):
    """Return mean and signed histogram keyed by number of edges hitting a subset."""
    counts = Counter()
    incidence = [sum(1 << i for i, edge in enumerate(edges) if edge & (1 << v))
                 for v in range(n)]
    hits = [0] * (1 << n)
    for subset in range(1, 1 << n):
        low = subset & -subset
        hits[subset] = hits[subset ^ low] | incidence[low.bit_length() - 1]
        sign = 1 if subset.bit_count() % 2 else -1
        counts[hits[subset].bit_count()] += sign
    return expectation(counts, len(edges)), dict(sorted(counts.items()))


def markov(n, edges):
    """First-step recurrence on the set already covered, using exact rationals."""
    full = (1 << n) - 1
    values = [Fraction(0)] * (full + 1)
    for state in range(full - 1, -1, -1):
        successors = Counter(state | edge for edge in edges)
        loops = successors.pop(state, 0)
        values[state] = (len(edges) + sum(mult * values[s] for s, mult in successors.items())) / Fraction(len(edges) - loops)
    return values[0]


def recovery(n, edges):
    """Count covering subfamilies by cardinality, enumerating edge subsets."""
    full = (1 << n) - 1
    counts = [0] * (len(edges) + 1)
    for size in range(len(edges) + 1):
        for selected in combinations(edges, size):
            union = 0
            for edge in selected:
                union |= edge
            counts[size] += union == full
    return counts


def recovery_mean(counts):
    """Grunbaum–Yaakobi, Theorem 1."""
    m = len(counts) - 1
    return sum(Fraction(m, m - j) * (1 - Fraction(counts[j], comb(m, j)))
               for j in range(m))


def complete(n, size):
    return tuple(combinations(range(n), size))


def complete_mean(n, size):
    m = comb(n, size)
    return sum(Fraction((-1) ** (k - 1) * comb(n, k) * m, m - comb(n - k, size))
               for k in range(1, n + 1))


def connected(n, edges):
    reached = 1
    while True:
        expanded = reached
        for edge in edges:
            if reached & edge:
                expanded |= edge
        if reached == expanded:
            return reached == (1 << n) - 1
        reached = expanded


def degree_sequence(n, edges):
    return [sum(bool(edge & (1 << v)) for edge in edges) for v in range(n)]


def cycle(n, start=0):
    return tuple(tuple(sorted((start + i, start + ((i + 1) % n)))) for i in range(n))


def cluster_cycles(parts):
    edges = []
    start = 0
    for n in parts:
        edges.extend(cycle(n, start))
        start += n
    return tuple(sorted(edges))


def triangle_prism():
    base = cluster_cycles((3, 3))
    return base, tuple(sorted(base + tuple((i, i + 3) for i in range(3))))


def fano_lines():
    return tuple((a - 1, b - 1, c - 1)
                 for a, b, c in combinations(range(1, 8), 3) if a ^ b ^ c == 0)
