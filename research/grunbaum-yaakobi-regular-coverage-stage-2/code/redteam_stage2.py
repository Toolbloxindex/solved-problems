"""Independent exact checks for the pinned degree-two note."""

from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path


def add_component(histogram, size):
    """Convolve the signed counts of vertex subsets by incident-edge count."""
    counts = [0] * (size + 1)
    for mask in range(1 << size):
        rotated = ((mask << 1) | (mask >> (size - 1))) & ((1 << size) - 1)
        counts[(mask | rotated).bit_count()] += (-1) ** mask.bit_count()
    result = [0] * (len(histogram) + size)
    for i, left in enumerate(histogram):
        for j, right in enumerate(counts):
            result[i + j] += left * right
    return result


def complete_mean(n):
    """Track only the number of vertices still missing on a complete graph."""
    m = comb(n, 2)
    means = [Fraction(0)]
    for missing in range(1, n + 1):
        gain_one = missing * (n - missing)
        gain_two = comb(missing, 2)
        numerator = m + gain_one * means[missing - 1]
        if gain_two:
            numerator += gain_two * means[missing - 2]
        means.append(numerator / (gain_one + gain_two))
    return means[n]


def cycle_partitions(n, minimum=3):
    if n == 0:
        yield ()
    for first in range(minimum, n + 1):
        for rest in cycle_partitions(n - first, first):
            yield (first, *rest)


def extremizer(n):
    triangles, remainder = divmod(n, 3)
    if remainder:
        return (3,) * (triangles - 1) + (3 + remainder,)
    return (3,) * triangles


def completion_counts(parts):
    """Brute-force the numbers of covering subsets of each edge-set size."""
    edges = []
    offset = 0
    for size in parts:
        edges.extend(
            (1 << (offset + i)) | (1 << (offset + (i + 1) % size))
            for i in range(size)
        )
        offset += size
    counts = []
    for r in range(offset + 1):
        count = 0
        for subset in combinations(edges, r):
            covered = 0
            for edge in subset:
                covered |= edge
            count += covered == (1 << offset) - 1
        counts.append(count)
    return counts


def successful_sequences(counts, draws):
    onto = [1] + [0] * (len(counts) - 1)
    for _ in range(draws):
        onto = [0] + [r * (onto[r] + onto[r - 1]) for r in range(1, len(onto))]
    return sum(count * ways for count, ways in zip(counts, onto))


def main():
    table = Path(__file__).resolve().parents[1] / "data/stage2-batch-gaps.tsv"
    expected = {}
    for line in table.read_text().splitlines()[1:]:
        key, value = line.split("\t")
        if key.isdigit():
            expected[int(key)] = Fraction(value)
    assert set(expected) == set(range(3, 256))

    triangle_powers = [[1]]
    for n in range(3, 257):
        triangles, remainder = divmod(n, 3)
        if triangles == len(triangle_powers):
            triangle_powers.append(add_component(triangle_powers[-1], 3))
        if remainder:
            histogram = add_component(triangle_powers[triangles - 1], 3 + remainder)
        else:
            histogram = triangle_powers[triangles]
        cycle_mean = -sum(Fraction(n * count, hit)
                          for hit, count in enumerate(histogram) if hit and count)
        gap = complete_mean(n) - cycle_mean
        if n in expected:
            assert gap == expected[n], (n, gap)
        assert gap == 0 if n == 3 else gap > 0, (n, gap)
        if n == 256:
            print(f"Order 256 gap approximately {float(gap):.9f} (sign checked exactly)")
    print("All 253 archived gaps exactly reproduced")

    rivals = 0
    for n in range(3, 15):
        reference = completion_counts(extremizer(n))
        for parts in cycle_partitions(n):
            if parts == extremizer(n):
                continue
            rivals += 1
            counts = completion_counts(parts)
            assert all(a <= b for a, b in zip(reference, counts)), parts
            assert successful_sequences(counts, n - 4) >= successful_sequences(reference, n - 4), parts
            assert successful_sequences(counts, n - 3) > successful_sequences(reference, n - 3), parts
    print(f"{rivals} rival cycle partitions checked through order 14")


if __name__ == "__main__":
    main()
