"""Exact independent checks for the revised Markov proof (8 December 2026)."""

from itertools import combinations, product
from math import gcd

MARKOV = ((0, 2, -2), (-2, 0, 2), (2, -2, 0))
SWAP = (1, 0, 2)


def mutate(extended, k):
    """Fomin–Zelevinsky mutation, including arbitrary appended rows."""
    pivot = extended[k]
    return tuple(
        tuple(
            -entry if i == k or j == k else
            entry + (abs(row[k]) * pivot[j] + row[k] * abs(pivot[j])) // 2
            for j, entry in enumerate(row)
        )
        for i, row in enumerate(extended)
    )


def signed_swap(row):
    return tuple(-row[i] for i in SWAP)


def assert_symmetry():
    # The signed coordinate vectors generate each closed pivot halfspace.
    # Since both maps are linear on it, these tests check the branch identity.
    for sign, k, j, side in product((-1, 1), range(3), range(3), (-1, 1)):
        matrix = tuple(tuple(sign * entry for entry in row) for row in MARKOV)
        row = tuple(side * int(i == j) for i in range(3))
        moved = mutate(matrix + (row,), k)
        assert moved[:3] == tuple(tuple(-entry for entry in row) for row in matrix)
        assert mutate(moved, k) == matrix + (row,)
        reflected = mutate(matrix + (signed_swap(row),), SWAP[k])
        assert reflected[-1] == signed_swap(moved[-1])
        assert sum(moved[-1]) == sum(row)


def height(extended):
    return sum(abs(value) for value in map(sum, zip(*extended[3:])))


def coherent(extended):
    return all(min(column) >= 0 or max(column) <= 0
               for column in zip(*extended[3:]))


def transport(triangle, side):
    """Find a chamber word by descent of the norm of the sum of its rays."""
    extended = MARKOV + triangle
    target = {tuple(side * int(i == j) for j in range(3)) for i in range(3)}
    word = []
    while set(extended[3:]) != target:
        assert coherent(extended)
        descents = [(k, new) for k in range(3)
                    if height(new := mutate(extended, k)) < height(extended)]
        assert len(descents) == 1, (triangle, extended, word, descents)
        k, extended = descents[0]
        word.append(k)
    return word


def reflect_chart(point):
    a, b = point
    return (-1 - a, b - 1, a - b + 1)


def triangle_cones(points):
    canonical = tuple((1 - b, 1 + a, b - a - 1) for a, b in points)
    reflected = tuple(reflect_chart(point) for point in points)
    for shift in range(3):
        positive = tuple(row[shift:] + row[:shift] for row in canonical)
        negative = tuple(row[-shift:] + row[:-shift] for row in reflected)
        assert negative == tuple(map(signed_swap, positive))
        yield positive, negative


def determinant(left, right):
    return left[0] * right[1] - left[1] * right[0]


def check_boundaries():
    # The two choices of neighbour test both sides; a=-1 is allowed for
    # triangles, even though the base of a maximal Farey ray requires a>=0.
    count = 0
    longest = 0
    for a, b in product(range(8), range(1, 9)):
        if gcd(a, b) != 1:
            continue
        vertex = (a, b)
        neighbors = (
            next((c, d) for c, d in product(range(-1, 9), repeat=2)
                 if determinant(vertex, (c, d)) == orientation)
            for orientation in (-1, 1)
        )
        for c, d in neighbors:
            for m in (3, 10, 64):
                points = (vertex, (c + m * a, d + m * b),
                          (c + (m + 1) * a, d + (m + 1) * b))
                assert all(x >= -1 and y >= 1 for x, y in points)
                assert all(x * u >= 0 and y * v >= 0 and
                           abs(determinant((x, y), (u, v))) == 1
                           for (x, y), (u, v) in combinations(points, 2))
                for positive, negative in triangle_cones(points):
                    word = transport(positive, 1)
                    assert transport(negative, -1) == [SWAP[k] for k in word]
                    longest = max(longest, len(word))
                    for p, q, r in (positive, negative):
                        direction = tuple(z - y for y, z in zip(q, r))
                        assert sum(direction) == 0 and gcd(*direction) == 1
                        # One interior point of the proposed limit cone is
                        # approached by the same conic combination at each m.
                        approximant = tuple(m * x + y for x, y in zip(p, q))
                        limit = tuple(x + h for x, h in zip(p, direction))
                        error = tuple(x - m * y for x, y in zip(approximant, limit))
                        assert max(map(abs, error)) <= 20, (points, error)
                    count += 2
    return count, longest


def check_previous_separator():
    old = MARKOV + ((-2, -1, 2), (-2, 0, 1), (-3, 0, 2))
    broken = mutate(mutate(old, 2), 0)
    assert tuple(row[2] for row in broken[3:]) == (2, -1, 0)
    # The same parameters in the corrected first reflected chart.
    points = ((0, 1), (1, 1), (1, 2))
    corrected = MARKOV + tuple(map(reflect_chart, points))
    assert coherent(mutate(mutate(corrected, 2), 0))


if __name__ == "__main__":
    assert_symmetry()
    check_previous_separator()
    count, longest = check_boundaries()
    print("Both seeds, all pivot branches, and the previous separator checked.")
    print(f"{count} exact chamber transports, longest word {longest}.")
