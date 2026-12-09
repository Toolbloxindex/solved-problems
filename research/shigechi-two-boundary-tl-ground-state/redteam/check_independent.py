"""Independent exact checks of the q=1 sums. No imports from the submitted replay."""

from fractions import Fraction
from itertools import permutations
from math import comb, prod


def diagram(word, n):
    active = list(range(n - 1, -1, -1))
    arcs = []
    while True:
        for i, (left, right) in enumerate(zip(active, active[1:])):
            if not (word >> left & 1) and word >> right & 1:
                arcs.append((1 << left) | (1 << right))
                del active[i:i + 2]
                break
        else:
            break
    minuses = [1 << i for i in active if not (word >> i & 1)]
    return arcs, minuses


def sum_functional(n, basis, boundary=1, arc_weight=1):
    """Solve T^transpose L = weights, with T mapping diagrams to spins."""
    values = [0] * (1 << n)
    for word in reversed(range(1 << n)):
        arcs, minuses = diagram(word, n)
        blocks = [(mask, -1) for mask in arcs]
        if basis == 'BI':
            if minuses:
                blocks.append((minuses.pop(), -1))
            blocks.extend((minuses[i] | minuses[i - 1], -1)
                          for i in range(len(minuses) - 1, 0, -2))
        if basis == 'BIII':
            inverse = boundary if boundary in (1, -1) else 1 / Fraction(boundary)
            blocks.extend((mask, -inverse) for mask in minuses)
        terms = {word: 1}
        for mask, sign in blocks:
            terms.update({spin ^ mask: sign * coeff for spin, coeff in terms.items()})
        del terms[word]
        assert all(spin > word for spin in terms)
        values[word] = arc_weight ** len(arcs) - sum(
            coeff * values[spin] for spin, coeff in terms.items())
    return values


def matching_sum(word, n, weight):
    """Scan right endpoints and count their available left endpoints."""
    by_edges = [1]
    earlier_minuses = 0
    for i in range(n - 1, -1, -1):
        if not (word >> i & 1):
            earlier_minuses += 1
            continue
        updated = by_edges + [0]
        for k, count in enumerate(by_edges):
            if k < earlier_minuses:
                updated[k + 1] += (earlier_minuses - k) * count
        by_edges = updated
    return sum(count * weight ** k for k, count in enumerate(by_edges))


def matrix_histograms(limit):
    rows = [[1], [1, 1]]
    for n in range(2, limit + 1):
        # Last row is zero, has a diagonal one, or pairs with an earlier row.
        row = rows[-1] + [0]
        for i, coeff in enumerate(rows[-1], start=1):
            row[i] += coeff
        for i, coeff in enumerate(rows[-2], start=1):
            row[i] += (n - 1) * coeff
        rows.append(row)
    return rows


def bisymmetric_orbits(n):
    reversal = tuple(reversed(range(2 * n)))
    representatives = set()
    for p in permutations(range(2 * n)):
        if all(p[p[i]] == i and p[reversal[i]] == reversal[p[i]] for i in range(2 * n)):
            quarter_turn = tuple(reversal[x] for x in p)
            assert quarter_turn != p
            representatives.add(min(p, quarter_turn))
    return len(representatives)


def spin_kernel(n, q):
    """Direct rank and nullvector of H for positive unequal wall weights."""
    size = 1 << n
    rows = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    for word, row in enumerate(rows):
        for i in range(n - 1):
            if (word >> i ^ word >> (i + 1)) & 1:
                row[word] += 1
                row[word ^ (3 << i)] -= 1
        for bit, wall_weight in ((1, 2), (1 << (n - 1), 3)):
            row[word] += wall_weight * (1 / q if word & bit else q)
            row[word ^ bit] -= wall_weight
    rank = 0
    # Keep column zero free, so its value is the all-minus normalization.
    for col in range(1, size):
        pivot = next(i for i in range(rank, size) if rows[i][col])
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        pivot_row = [entry / rows[rank][col] for entry in rows[rank]]
        for i, row in enumerate(rows):
            if i != rank and row[col]:
                rows[i] = [x - row[col] * y for x, y in zip(row, pivot_row)]
        rows[rank] = pivot_row
        rank += 1
    assert rank == size - 1 and not any(rows[-1])
    return [Fraction(1)] + [-row[0] for row in rows[:-1]]


def evaluate(row, value):
    return sum(coeff * value ** i for i, coeff in enumerate(row))


def main():
    limit = 11
    histograms = matrix_histograms(limit)
    # The number of signed involutions, with two colors for fixed points and pairs.
    colored = [1, 2]
    for n in range(2, limit + 2):
        colored.append(2 * colored[-1] + 2 * (n - 1) * colored[-2])
    assert [bisymmetric_orbits(n) for n in range(1, 5)] == [1, 3, 10, 38]
    for n in range(1, limit + 1):
        row = histograms[n]
        assert row == row[::-1] and row[0] == row[-1] == 1
        for i, coeff in enumerate(row):
            polynomial = sum(2 ** (i - k) * comb(i, k) * prod(range(n - i - k + 1, n - i + 1))
                             for k in range(i + 1))
            assert 2 ** i * coeff == comb(n, i) * polynomial
        actual = [sum(sum_functional(n, basis)) for basis in ('A', 'BI', 'BIII')]
        expected = [sum(row), colored[n + 1] // 2, evaluate(row, 2)]
        assert actual == expected, (n, actual, expected)
        if n <= 9:
            for weight in (-2, 0, 3):
                dual = sum_functional(n, 'A', arc_weight=weight)
                assert dual == [matching_sum(w, n, weight) for w in range(1 << n)]
        if n <= 6:
            for q in map(Fraction, ('1/2', '2', '3/2', '-1', '-2/3')):
                spin = [q ** word.bit_count() for word in range(1 << n)]
                for basis, value in (('A', q), ('BIII', q + 1 / q)):
                    dual = sum_functional(n, basis, boundary=q)
                    assert sum(x * y for x, y in zip(dual, spin)) == evaluate(row, value)
                if n <= 5 and q > 0:
                    assert spin_kernel(n, q) == spin
        print(f'N={n}: A={actual[0]}, BI(M=1)={actual[1]}, BIII={actual[2]}')
    print('Independent checks passed')


if __name__ == '__main__':
    main()
