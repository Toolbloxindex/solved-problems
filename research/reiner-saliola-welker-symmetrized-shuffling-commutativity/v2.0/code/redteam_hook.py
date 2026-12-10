"""Independent exact checks of RESULT.md, using permutation coefficients directly."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from json import loads
from math import comb, prod
from pathlib import Path


def set_partitions(n):
    if n == 0:
        yield ()
        return
    for blocks in set_partitions(n - 1):
        yield (*blocks, (n - 1,))
        for i, block in enumerate(blocks):
            yield (*blocks[:i], (*block, n - 1), *blocks[i + 1:])


def pair_matrices(n, edges):
    index = {edge: i for i, edge in enumerate(edges)}
    partitions = []
    for blocks in set_partitions(n):
        shape = tuple(sorted(map(len, blocks), reverse=True))
        if shape not in ((n,), (1,) * n):
            rises = [(i, j) for block in blocks for i, j in zip(block, block[1:])]
            partitions.append((shape, rises))
    matrices = {
        shape: tuple([[0] * len(edges) for _ in edges] for _ in range(2))
        for shape, _ in partitions
    }
    for w in permutations(range(n)):
        coefficients = Counter(
            shape for shape, rises in partitions if all(w[i] < w[j] for i, j in rises)
        )
        for column, (i, j) in enumerate(edges):
            first, second = w[i], w[j]
            target = index[tuple(sorted((first, second)))]
            sign = 1 if first < second else -1
            for shape, coefficient in coefficients.items():
                symmetric, alternating = matrices[shape]
                symmetric[target][column] += coefficient
                alternating[target][column] += sign * coefficient
    return matrices


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def apply(matrix, vector):
    return [dot(row, vector) for row in matrix]


def commute(left, right):
    left_columns, right_columns = tuple(zip(*left)), tuple(zip(*right))
    return all(
        dot(left_row, right_column) == dot(right_row, left_column)
        for left_row, right_row in zip(left, right)
        for left_column, right_column in zip(left_columns, right_columns)
    )


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(map(Fraction, row))
        for pivot, known in pivots.items():
            if row[pivot]:
                row = [a - row[pivot] * b for a, b in zip(row, known)]
        for pivot, entry in enumerate(row):
            if entry:
                pivots[pivot] = [value / entry for value in row]
                break
    return len(pivots)


def hook_eigenvalue(n, a):
    # Add cell (2,2), then the remaining first-row cells, starting from (2,1).
    contents = (0, *range(2, n - 2))
    return sum(
        prod(i + 5 + contents[i] - j for j, i in enumerate(chosen, start=1))
        for chosen in combinations(range(n - 3), n - a)
    )


def contrast(edges, plus, minus):
    return [int(edge in plus) - int(edge in minus) for edge in edges]


def check_degree(n, records):
    edges = list(combinations(range(n), 2))
    matrices = pair_matrices(n, edges)
    symmetric_incidence = [[int(v in edge) for edge in edges] for v in range(n)]
    alternating_incidence = [[int(v == i) - int(v == j) for i, j in edges] for v in range(n)]
    distance = [j - i for i, j in edges]
    h = contrast(edges, ((0, 3), (1, 2)), ((0, 2), (1, 3)))
    h_wedge = contrast(edges, ((0, 4), (1, 3)), ((0, 3), (1, 4)))
    row_sums = apply(symmetric_incidence, distance)
    potential = [Fraction(value, n - 2) - Fraction(sum(row_sums), 2 * (n - 1) * (n - 2))
                 for value in row_sums]
    w = [d - potential[i] - potential[j] for (i, j), d in zip(edges, distance)]
    g = [n - 2 * d for d in distance]
    assert any(w) and any(g)
    assert not any(apply(symmetric_incidence, w))
    assert not any(apply(alternating_incidence, g))
    assert dot(h, w) == 0
    if n >= 5:
        assert dot(h_wedge, g) == 0

    symmetric_checks = alternating_checks = eigenlines = 0
    for shape, (symmetric, alternating) in matrices.items():
        if shape[1] >= 2:
            record = records[n, shape]
            value = dot(h, apply(symmetric, distance))
            assert value > 0 and value * (n - 1) * (n - 2) == record['symmetric_scaled_witness']
            symmetric_checks += 1
            if n >= 5:
                value = dot(h_wedge, apply(alternating, g))
                if shape[0] >= 3:
                    assert value == record['alternating_scaled_witness'] < 0
                    alternating_checks += 1
                else:
                    assert value == 0
            continue
        a = shape[0]
        if a == 2:
            # Rank on ker(incidence) = rank of the stacked maps minus rank(incidence).
            assert rank(alternating_incidence + alternating) - (n - 1) == 1
            image = apply(alternating, g)
            assert image[0] and all(x * g[0] == image[0] * y for x, y in zip(image, g))
        else:
            eigenvalue = hook_eigenvalue(n, a)
            assert apply(symmetric, w) == [eigenvalue * x for x in w]
            shifted = [[value - eigenvalue * int(i == j) for j, value in enumerate(row)]
                       for i, row in enumerate(symmetric)]
            assert len(edges) - rank(symmetric_incidence + shifted) == 1
            eigenlines += 1

    checked_pairs = commuting_pairs = 0
    for a, b in combinations(matrices, 2):
        a_hook, b_hook = a[1] == 1, b[1] == 1
        if not (a_hook or b_hook):
            continue
        expected = (a_hook and b_hook) or a[0] == b[0] == 2
        actual = all(commute(left, right) for left, right in zip(matrices[a], matrices[b]))
        assert expected == actual, (a, b)
        checked_pairs += 1
        commuting_pairs += actual
    print(f'{n=}: {checked_pairs} hook pairs ({commuting_pairs} commuting on both modules), '
          f'{symmetric_checks} symmetric and {alternating_checks} signed witnesses, '
          f'{eigenlines} simple symmetric eigenlines and one alternating rank-one image')


def check_binary_shuffles():
    checks = 0
    for a in range(2, 9):
        for b in range(2, 9):
            size = a + b
            intervals = [(0, 0)]
            if b >= 3:
                intervals.append((0, 1))
            if a >= 3:
                intervals.append((1, 0))
            totals = dict.fromkeys(intervals, 0)
            for alist in combinations(range(size), a):
                blist = sorted(set(range(size)).difference(alist))
                for p, q in intervals:
                    totals[p, q] += 2 * (
                        (blist[q + 1] > alist[p]) + (blist[q] > alist[p + 1])
                        - (blist[q] > alist[p]) - (blist[q + 1] > alist[p + 1])
                    )
            observed = {pair: Fraction(value, comb(size, a)) for pair, value in totals.items()}
            cubic = size * (size - 1) * (size - 2)
            quartic = cubic * (size - 3)
            formulas = {
                (0, 0): Fraction(2 * a * b * (b - a), cubic),
                (0, 1): Fraction(2 * a * b * (b - 1) * (b - 2 * a), quartic),
                (1, 0): Fraction(2 * a * b * (a - 1) * (2 * b - a), quartic),
            }
            for pair in intervals:
                assert observed[pair] == formulas[pair], (a, b, pair)
                checks += 1
            pair_sum = ((a - b) * observed[0, 0] + (b - 2) * observed.get((0, 1), 0)
                        - (a - 2) * observed.get((1, 0), 0))
            assert pair_sum < 0 if size > 4 else pair_sum == 0
    print(f'{checks} exact binary-shuffle expectations and 49 pair-sum signs')


if __name__ == '__main__':
    path = Path(__file__).resolve().parents[1] / 'data' / 'hook-witnesses.json'
    records = {(item['n'], tuple(item['shape'])): item for item in loads(path.read_text())}
    for degree in range(4, 8):
        check_degree(degree, records)
    check_binary_shuffles()
