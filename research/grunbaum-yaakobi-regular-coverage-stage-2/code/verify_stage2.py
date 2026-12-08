"""Replay the finite part of the degree-two batch comparison with exact arithmetic."""

from fractions import Fraction
from math import comb

from coverage import cluster_cycles, complete, complete_mean, markov, masks, recovery


def multiply(left, right):
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return product


def extremal_parts(n):
    triangles, remainder = divmod(n, 3)
    if remainder:
        return (3,) * (triangles - 1) + (3 + remainder,)
    return (3,) * triangles


def cycle_independence(length):
    return [length * comb(length - k, k) // (length - k)
            for k in range(length // 2 + 1)]


def discovery_mean(parts):
    n = sum(parts)
    counts = [1]
    for length in parts:
        counts = multiply(counts, cycle_independence(length))
    return n * (sum(Fraction(1, k) for k in range(1, n + 1))
                - sum(Fraction(count, k * comb(n, k))
                      for k, count in enumerate(counts) if k))


def cycle_completion(length):
    """Probability polynomial in the absent-edge probability q."""
    previous, current = [2], [1, -1]
    for _ in range(2, length + 1):
        first = multiply(current, [1, -1])
        second = multiply(previous, [0, 1, -1])
        previous, current = current, [a + b for a, b in zip(first, second, strict=True)]
    return current


def poisson_mean(parts):
    completion = [1]
    for length in parts:
        completion = multiply(completion, cycle_completion(length))
    assert completion[0] == 1
    return -sum(parts) * sum(Fraction(term, k) for k, term in enumerate(completion) if k)


def complete_closed_mean(n):
    harmonic = sum(Fraction(1, k) for k in range(1, n + 1))
    alternating_beta = Fraction((-1) ** n, (2 * n - 1) * comb(2 * n - 2, n))
    return Fraction(n * (n - 1), 2 * n - 1) * (
        harmonic + Fraction(1, 2 * n - 1) - alternating_beta)


def partitions(n, minimum=3):
    if n == 0:
        yield ()
    for first in range(minimum, n + 1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def small_graph_controls():
    checked = 0
    for n in range(3, 12):
        full = masks(complete(n, 2))
        assert complete_closed_mean(n) == markov(n, full)
        witness = masks(cluster_cycles(extremal_parts(n)))
        best = recovery(n, witness)
        for parts in partitions(n):
            edges = masks(cluster_cycles(parts))
            counts = recovery(n, edges)
            assert all(a <= b for a, b in zip(best, counts, strict=True))
            assert (best == counts) == (parts == extremal_parts(n))
            assert discovery_mean(parts) == poisson_mean(parts) == markov(n, edges)
            checked += 1
    return checked


def main():
    print("order\tcomplete_minus_cycle_extremizer")
    for n in range(3, 256):
        parts = extremal_parts(n)
        cycle = discovery_mean(parts)
        full = complete_closed_mean(n)
        assert cycle == poisson_mean(parts)
        assert full == complete_mean(n, 2)
        gap = full - cycle
        assert (n == 3 and gap == 0) or (n > 3 and gap > 0)
        print(f"{n}\t{gap}")
    print(f"small_graph_controls\t{small_graph_controls()}")


if __name__ == "__main__":
    main()
