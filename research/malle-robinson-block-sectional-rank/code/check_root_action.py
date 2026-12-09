"""Check the cocharacter calculations for the E8 Levi and the G2 torus."""

from fractions import Fraction
from math import gcd


def rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    pivot = 0
    for col in range(len(rows[0])):
        candidate = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if candidate is None:
            continue
        rows[pivot], rows[candidate] = rows[candidate], rows[pivot]
        for i in range(pivot + 1, len(rows)):
            factor = rows[i][col] / rows[pivot][col]
            rows[i] = [x - factor * y for x, y in zip(rows[i], rows[pivot])]
        pivot += 1
    return pivot


def reflect(pairings, root, vector):
    evaluation = sum(x * y for x, y in zip(pairings[root], vector))
    return tuple(value - (evaluation if i == root else 0)
                 for i, value in enumerate(vector))


def main():
    edges = {(1, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)}
    e8 = [[2 if i == j else -int(tuple(sorted((i, j))) in edges)
           for j in range(1, 9)] for i in range(1, 9)]
    u = (2, 3, 4, 6, 5, 4, 3, 0)
    v = (0, 0, 0, 0, 0, 0, 0, 1)
    assert rank(e8[:6]) == 6
    assert all(sum(x * y for x, y in zip(row, basis)) == 0
               for row in e8[:6] for basis in (u, v))
    # Saturation: if a*u+b*v is integral, b is its last coordinate and
    # a is recovered by subtracting its first coordinate from its second.
    assert v[-1] == 1 and u[-1] == 0
    assert u[1] - u[0] == 1 and v[1] - v[0] == 0
    reflected_u = reflect(e8, 7, u)
    assert reflected_u == tuple(x + 3 * y for x, y in zip(u, v))
    assert reflect(e8, 7, reflected_u) == u
    assert reflect(e8, 7, v) == tuple(-x for x in v)
    assert gcd(3, 2) == 1
    print('E8: saturated E6 cocharacter kernel; s8 swaps u and u+3v, index 3')

    g2 = [[2, -1], [-3, 2]]
    for root, vector in enumerate(((0, 1), (1, 0))):
        image = reflect(g2, root, vector)
        assert reflect(g2, root, image) == vector
        determinant = vector[0] * image[1] - vector[1] * image[0]
        assert determinant % 2 == 1
        print(f'G2: s{root + 1} swaps {vector} and {image}, index {abs(determinant)}')


if __name__ == '__main__':
    main()
