"""Recount the mixed-incidence certificates by reverse topological enumeration."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path


THIRD = Fraction(1, 3)


def reduced(k, b=0, d=0):
    a, v, u, w = range(k + 1, k + 5)
    edges = [(i, i + 1) for i in range(k)]
    edges.extend([(0, v), (a, v), (u, k), (u, w)])
    below_u = [*range(w + 1, w + b + 1), u]
    above_v = [v, *range(w + b + 1, w + b + d + 1)]
    edges.extend(zip(below_u, below_u[1:]))
    edges.extend(zip(above_v, above_v[1:]))
    return k + 5 + b + d, edges


def successor_masks(n, edges):
    masks = [0] * n
    for lower, upper in edges:
        masks[lower] |= 1 << upper
    return masks


def maximal_vertices(remaining, successors):
    choices = remaining
    while choices:
        vertex_bit = choices & -choices
        vertex = vertex_bit.bit_length() - 1
        if not (successors[vertex] & remaining):
            yield vertex, remaining ^ vertex_bit
        choices ^= vertex_bit


def enumerate_counts(n, edges, pairs):
    successors = successor_masks(n, edges)
    positions = [0] * n
    counts = [0] * len(pairs)
    total = 0

    def visit(remaining, rank):
        nonlocal total
        if not remaining:
            total += 1
            for index, (first, second) in enumerate(pairs):
                counts[index] += positions[first] < positions[second]
            return
        for vertex, new_remaining in maximal_vertices(remaining, successors):
            positions[vertex] = rank
            visit(new_remaining, rank - 1)

    visit((1 << n) - 1, n)
    return total, counts


def count(n, edges, comparison=()):
    successors = successor_masks(n, list(edges) + list(comparison))

    @cache
    def visit(remaining):
        if not remaining:
            return 1
        return sum(visit(new_remaining)
                   for _, new_remaining in maximal_vertices(remaining, successors))

    return visit((1 << n) - 1)


def beta_binomial(n, alpha, b, j):
    return Fraction(comb(j + alpha - 1, alpha - 1) * comb(n - j + b - 1, b - 1),
                    comb(n + alpha + b - 1, alpha + b - 1))


def check_slots():
    maxima = tuple(max(beta_binomial(5, 2, b, j) for b in range(1, 12))
                   for j in range(1, 6))
    assert maxima == (Fraction(30, 91), Fraction(5, 21), Fraction(3, 14),
                      Fraction(5, 21), Fraction(2, 7))
    print("Order-five beta(2,b) maxima:", *maxima)
    for n in range(5, 29):
        for alpha in (1, 2):
            for b in range(1, 65):
                masses = [beta_binomial(n, alpha, b, j) for j in range(n + 1)]
                assert sum(masses) == 1 and max(masses[1:]) < THIRD
    print("Slot mass and normalization controls: n=5..28, b=1..64, alpha=1,2")


def check_residual():
    archive = Path(__file__).resolve().parents[1] / "data/stage6-audit.txt"
    rows = [tuple(map(int, line.split(","))) for line in archive.read_text().splitlines()
            if line.count(",") == 7 and line[0].isdigit()]
    expected_cases = {(k, b, d) for k in (3, 4, 5)
                      for b in range(k - 2) for d in range(k - 2)}
    assert len(rows) == len(expected_cases) and {row[:3] for row in rows} == expected_cases
    for k, b, d, order, archived_total, x, y, archived_pair in rows:
        n, edges = reduced(k, b, d)
        total, (pair_count,) = enumerate_counts(n, edges, [(x, y)])
        assert (n, total, pair_count) == (order, archived_total, archived_pair)
        assert total < 3 * pair_count < 2 * total
    print("Complete reverse enumeration: all 14 residual totals and witnesses agree.")
    cutoffs = (Fraction(26, 61), Fraction(58, 169), Fraction(339, 1003),
               Fraction(263, 783), Fraction(1583, 4727))
    for k, expected in enumerate(cutoffs, 1):
        n, edges = reduced(k, d=max(0, k - 2))
        total, (pair_count,) = enumerate_counts(n, edges, [(k + 1, 0)])
        assert Fraction(pair_count, total) == expected > THIRD
    print("Complete reverse enumeration: all five monotone cutoffs agree.")


def check_outer_boundaries():
    for length in (2, 3, 4):
        # 0=s, 1=t, 2=v, 3=u, 4=w. The replacement path ends in x<v.
        path = [0, *range(5, 4 + length), 2]
        x = path[-2]
        lower, upper, isolated, z = range(4 + length, 8 + length)
        n = z + 1
        edges = [(0, 1), (3, 1), (3, 4), *zip(path, path[1:]),
                 (lower, upper), (upper, z), (isolated, z), (z, 2)]
        total, counts = enumerate_counts(n, edges, [(x, z), (upper, x), (1, 2)])
        xz, upper_x, tv = (Fraction(value, total) for value in counts)
        assert 0 < tv < 1  # Both truncation regimes have positive probability.
        if length == 2:
            assert upper_x < 2 * THIRD
        else:
            assert xz < Fraction(4, length + 3) <= 2 * THIRD
        print(f"Four-point graft, outer length {length}: p(x,z)={xz}, p(upper,x)={upper_x}")

    for length in (2, 3):
        path = [0, *range(5, 4 + length), 2]
        a = 4 + length
        edges = [(0, 1), (3, 1), (3, 4), *zip(path, path[1:]), (a, 2)]
        total, (x_a,) = enumerate_counts(a + 1, edges, [(path[-2], a)])
        p_x_a = Fraction(x_a, total)
        assert p_x_a < Fraction(1, length)
        if length == 2:
            assert p_x_a > THIRD  # A empty: the equality condition fails on the other side.
        print(f"Singleton graft, outer length {length}: p(x,a)={p_x_a}")


def check_beyond_order_fourteen():
    n, edges = reduced(6)
    edges += [(11, 12), (12, 9), (13, 9), (8, 14), (14, 15), (8, 16)]
    n += 6
    successors = successor_masks(n, edges)
    reaches = successors[:]
    for middle in range(n):
        for lower in range(n):
            if reaches[lower] & (1 << middle):
                reaches[lower] |= reaches[middle]

    def relation(lower, upper):
        return bool(reaches[lower] & (1 << upper)) - bool(reaches[upper] & (1 << lower))

    fence = (7, 8, 0, 6, 9, 10)
    for i, j in combinations(range(len(fence)), 2):
        assert relation(fence[i], fence[j]) == ((-1) ** i if j == i + 1 else 0)
    for size in range(2, len(fence)):
        for block in combinations(fence, size):
            assert any(len({relation(outside, inside) for inside in block}) > 1
                       for outside in fence if outside not in block)
    total = count(n, edges)
    witness = count(n, edges, [(2, 8)])
    assert (total, witness) == (31538952, 15268752)
    assert total < 3 * witness < 2 * total
    print(f"Order-{n} control: prime six-fence and p(2,8)={witness}/{total}.")


if __name__ == "__main__":
    check_slots()
    check_residual()
    check_outer_boundaries()
    check_beyond_order_fourteen()
