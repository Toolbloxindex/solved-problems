"""Independent exact word-space checks of the scalar-shift degree bounds."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product


def nullity(dimension, degree, delete_count):
    """Kernel of all mixed deletion operators of the specified order."""
    columns = list(product(range(dimension), repeat=degree))
    rows = defaultdict(dict)
    for index, word in enumerate(columns):
        for deleted in combinations(range(degree), delete_count):
            labels = tuple(sorted(word[i] for i in deleted))
            remaining = tuple(letter for i, letter in enumerate(word) if i not in deleted)
            row = rows[labels, remaining]
            row[index] = row.get(index, 0) + 1

    pivots = {}
    for integers in rows.values():
        row = {index: Fraction(value) for index, value in integers.items()}
        while row:
            index = min(row)
            if index not in pivots:
                pivots[index] = row
                break
            prior = pivots[index]
            ratio = row[index] / prior[index]
            for column, value in prior.items():
                entry = row.get(column, 0) - ratio * value
                if entry:
                    row[column] = entry
                else:
                    row.pop(column, None)
    return len(columns) - len(pivots)


def multiply(left, right):
    return tuple(tuple(sum(a * b for a, b in zip(row, col)) for col in zip(*right))
                 for row in left)


def cycle_diagonal(target, coefficients):
    """Evaluate a homogeneous word polynomial in directed cycle matrices."""
    size = len(target)
    identity = tuple(tuple(int(i == j) for j in range(size)) for i in range(size))
    matrices = {
        letter: tuple(tuple(int(j == (i + 1) % size and target[i] == letter)
                            for j in range(size)) for i in range(size))
        for letter in set('xyz')
    }
    total = [[0] * size for _ in range(size)]
    for word, coefficient in coefficients.items():
        value = identity
        for letter in word:
            value = multiply(value, matrices[letter])
        for i, row in enumerate(value):
            for j, entry in enumerate(row):
                total[i][j] += coefficient * entry
    assert all(not entry for i, row in enumerate(total)
               for j, entry in enumerate(row) if i != j)
    return tuple(total[i][i] for i in range(size))


def main():
    # Free Lie dimensions in degrees 2-6 from Witt's formula for two and
    # three generators. The order-two kernel admits at most one V factor.
    lie_dimensions = {2: (1, 2, 3, 6, 9), 3: (3, 8, 18, 48, 116)}
    for d, (l2, l3, l4, l5, l6) in lie_dimensions.items():
        s2 = l2 * (l2 + 1) // 2
        s3 = l2 * (l2 + 1) * (l2 + 2) // 6
        # First entry counts terms with no V factor. The second permits one.
        expected = {
            3: (l3, l3 + d * l2),
            4: (l4 + s2, l4 + s2 + d * l3),
            5: (l5 + l2 * l3, l5 + l2 * l3 + d * (l4 + s2)),
        }
        if d == 2:
            h6 = l6 + l2 * l4 + l3 * (l3 + 1) // 2 + s3
            expected[6] = (h6, h6 + d * (l5 + l2 * l3))
        for degree, dimensions in expected.items():
            measured = (nullity(d, degree, 1), nullity(d, degree, 2))
            assert measured == dimensions, (d, degree, measured, dimensions)
            print(f"d={d} degree={degree} first/second deletion nullity={measured}")

    # A commutator has trace zero, so a trace-only separator would fail.
    assert cycle_diagonal('xy', {'xy': 1, 'yx': -1}) == (1, -1)
    # Periodic words and a repeated letter can both be detected.
    assert cycle_diagonal('xyxy', {'xyxy': 3, 'yxyx': -3, 'xxyy': 5}) == (3, -3, 3, -3)
    assert cycle_diagonal('xx', {'xx': -4, 'xy': 2}) == (-4, -4)
    assert cycle_diagonal('z', {'z': -7, 'x': 1}) == (-7,)
    print('Four exact cycle checks passed.')


if __name__ == '__main__':
    main()
