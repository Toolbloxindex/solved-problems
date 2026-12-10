"""Independent exact check using group coefficients and Legendre monomials."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, isqrt


def partitions(points):
    """Enumerate each set partition by taking its blocks in least-point order."""
    if not points:
        yield ()
        return
    first, *rest = points
    for number in range(len(points)):
        for chosen in combinations(rest, number):
            block = (first, *chosen)
            for smaller in partitions(tuple(i for i in rest if i not in chosen)):
                yield (block, *smaller)


def group_actions(n):
    edges = list(combinations(range(n), 2))
    edge_index = {pair: j for j, pair in enumerate(edges)}
    partition_masks = defaultdict(list)
    for blocks in partitions(tuple(range(n))):
        shape = tuple(sorted(map(len, blocks), reverse=True))
        mask = sum(1 << edge_index[i, j] for b in blocks for i, j in combinations(b, 2))
        partition_masks[shape].append(mask)

    ordered = list(permutations(range(n), 2))
    order_id = {pair: j for j, pair in enumerate(ordered)}
    d = len(ordered)
    pairs = {shape: [[0] * d for _ in ordered] for shape in partition_masks
             if shape not in {(n,), (1,) * n}}
    spectral = defaultdict(list)
    for shape in pairs:
        matching = shape[0] == 2
        one_large = shape[0] in (3, 4) and shape[1] == 2 and shape.count(shape[0]) == 1
        if matching or one_large:
            spectral[shape] = []

    for p in permutations(range(n)):
        inversions = sum(1 << i for i, (a, b) in enumerate(edges) if p[a] > p[b])
        image = tuple(order_id[p[a], p[b]] for a, b in ordered)
        for shape, op in pairs.items():
            coefficient = sum((mask & inversions) == 0 for mask in partition_masks[shape])
            if not coefficient:
                continue
            for i, j in enumerate(image):
                op[j][i] += coefficient
            if shape in spectral:
                spectral[shape].append((p, coefficient, (-1) ** inversions.bit_count()))
    return pairs, spectral


def commutes(a, b):
    # Both matrices are symmetric. The product is symmetric exactly if they commute.
    for i, j in combinations(range(len(a)), 2):
        if sum(x * y for x, y in zip(a[i], b[j])) != sum(
            x * y for x, y in zip(a[j], b[i])
        ):
            return False
    return True


def sorted_image(p, points):
    image = tuple(p[i] for i in points)
    sign = (-1) ** sum(a > b for a, b in combinations(image, 2))
    return tuple(sorted(image)), sign


def scaled_exterior_projection(vector, basis, n):
    contraction = defaultdict(int)
    for indices, entry in zip(basis, vector):
        for j in range(len(indices)):
            contraction[indices[:j] + indices[j + 1:]] += (-1) ** j * entry
    return [
        n * entry - sum((-1) ** j * contraction[indices[:j] + indices[j + 1:]]
                        for j in range(len(indices)))
        for indices, entry in zip(basis, vector)
    ]


def projected_action(terms, n, degree, sector, *, signed=True, twist=False):
    basis = list(combinations(range(n), degree))
    index = {x: j for j, x in enumerate(basis)}
    columns = [[0] * len(basis) for _ in basis]
    for p, coefficient, permutation_sign in terms:
        if twist:
            coefficient *= permutation_sign
        for indices, column in zip(basis, columns):
            target, sign = sorted_image(p, indices)
            column[index[target]] += coefficient * (sign if signed else 1)

    reversal = tuple(reversed(range(n)))
    reflection = [index[sorted_image(reversal, indices)[0]] for indices in basis]
    reversal_sign = (-1) ** comb(degree, 2) if signed else 1
    if twist:
        reversal_sign *= (-1) ** comb(n, 2)
    projected = []
    for column in columns:
        odd_or_even = [x + sector * reversal_sign * column[j]
                       for x, j in zip(column, reflection)]
        if signed:
            projected.append(scaled_exterior_projection(odd_or_even, basis, n))
        else:
            assert degree == 2 and sector == -1
            vertex_sum = [0] * n
            for (i, j), entry in zip(basis, odd_or_even):
                vertex_sum[i] += entry
                vertex_sum[j] += entry
            projected.append([(n - 2) * e - vertex_sum[i] - vertex_sum[j]
                              for (i, j), e in zip(basis, odd_or_even)])
    assert projected == list(map(list, zip(*projected)))
    return projected


def squareclass_check(matrix, expected):
    trace = sum(row[i] for i, row in enumerate(matrix))
    trace2 = sum(x * x for row in matrix for x in row)
    square = [[sum(x * y for x, y in zip(row, col)) for col in matrix] for row in matrix]
    trace3 = sum(x * y for row, col in zip(matrix, square) for x, y in zip(row, col))
    assert trace ** 2 > trace2
    assert trace ** 3 - 3 * trace * trace2 + 2 * trace3 == 0
    ratio = Fraction(2 * trace2 - trace * trace, expected)
    for value in (ratio.numerator, ratio.denominator):
        assert value > 0 and isqrt(value) ** 2 == value, (ratio, expected)


def spectral_checks(n, spectra):
    matching_count = 0
    for shape, terms in sorted(spectra.items()):
        k, m = shape.count(2), shape.count(1)
        if shape[0] == 2:
            eigenvalue = Fraction(
                factorial(n) * factorial(n - 2),
                6 * 4 ** (k - 1) * factorial(k - 1) * factorial(m),
            )
            matrix = projected_action(terms, n, 2, -1)
            line = [n - 2 * (j - i) for i, j in combinations(range(n), 2)]
            norm = sum(x * x for x in line)
            assert all(
                norm * entry == 2 * n * eigenvalue * line[i] * line[j]
                for i, row in enumerate(matrix) for j, entry in enumerate(row)
            )
            assert not any(map(any, projected_action(terms, n, 2, 1)))
            matching_count += 1
            continue
        if shape[0] == 3:
            if k == 1:
                if n == 5:
                    squareclass_check(projected_action(terms, n, 2, -1), 340)
                elif n == 6:
                    squareclass_check(projected_action(terms, n, 2, -1), 218884)
                else:
                    squareclass_check(projected_action(terms, n, 3, -1), (3 * n - 11) ** 2 + 240)
            if m:
                expected = ((k + 2) * (n + 1) - 14) ** 2 + 48 * k * (k + 4)
                squareclass_check(projected_action(terms, n, 2 * k + 1, (-1) ** k), expected)
            else:
                expected = (12 * k * k + 18 * k - 3) ** 2 + 12 * k * (k + 2)
                squareclass_check(projected_action(terms, n, 2, (-1) ** k, twist=True), expected)
        else:
            a = 1323 * (n - 2) * (n - 4) * (n - 5) - 2 * k * (6*n**3 + 79*n*n - 349*n - 336)
            expected = a*a + 60*k*k*n*(n+2)*(n+3)*(27*n-112)*(n-4)*(n-5)
            squareclass_check(projected_action(terms, n, 2, 1), expected)
            expected = (15*(n-4) + 10*k*(n-3))**2 + 96*k*k*(n+3)*(n-2)
            squareclass_check(projected_action(terms, n, 2, -1, signed=False), expected)
        print(f'n={n} shape={shape}: exact spectral square classes and rank')
    print(f'n={n}: {matching_count} exact matching-shuffle eigenlines and eigenvalues')


def legendre_coefficients(degree):
    return [(-1) ** (degree - k) * comb(degree, k) * comb(degree + k, k)
            for k in range(degree + 1)]


def estimator_values(r, s, n):
    falling = [[factorial(k) // factorial(k-h) if h <= k else 0
                for h in range(n + 1)] for k in range(n + 1)]
    # Multiply all estimates for this polynomial by the same positive (n)_(r+s).
    factors = [(h, l, a * b * (falling[n][r+s] // falling[n][h+l]))
               for h, a in enumerate(legendre_coefficients(r))
               for l, b in enumerate(legendre_coefficients(s))]
    values = []
    for i in range(n + 1):
        for j in range(i, n + 1):
            values.append(sum(c * falling[i][h] * falling[j-h][l]
                              for h, l, c in factors if h <= i))
            values.append(sum(c * falling[i][l] * falling[j-l][h]
                              for h, l, c in factors if l <= i))
    return values


def overlap_checks():
    count = 0
    for p in range(2, 16):
        for s in range(1, p + 1):
            r = p - s % 2
            for n in (max(p, r+s), max(p, r+s)+3):
                left = estimator_values(p, 0, n)
                right = estimator_values(r, s, n)
                assert sum(a * b for a, b in zip(left, right)) > 0
                count += 1
        if p >= 3:
            for n in (p+1, p+4):
                left = estimator_values(p, 1, n)
                right = estimator_values(p-1, 2, n)
                assert sum(a * b for a, b in zip(left, right)) > 0
                count += 1
    print(f'{count} positive Legendre overlaps from direct exact evaluation')


def main():
    overlap_checks()
    for n in range(3, 9):
        operators, spectra = group_actions(n)
        counts = Counter()
        for a, b in combinations(operators, 2):
            expected = ((a[1] == b[1] == 1) or (a[0] <= 2 and b[0] <= 2))
            assert commutes(operators[a], operators[b]) == expected, (n, a, b)
            counts[expected] += 1
        print(f'n={n}: {counts[True]} commuting, {counts[False]} noncommuting')
        spectral_checks(n, spectra)


if __name__ == '__main__':
    main()
