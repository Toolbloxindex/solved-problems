#!/usr/bin/env python3
"""Independent exact spot checks of the Farey limits in MARKOV.md."""

from itertools import combinations, product
from math import gcd

B = ((0, 2, -2), (-2, 0, 2), (2, -2, 0))
DEPTH = 9


def sign(value):
    return (value > 0) - (value < 0)


def changed_entry(entry, incoming, outgoing):
    return entry + sign(outgoing) * max(incoming * outgoing, 0)


def step(point, k, phase):
    return tuple(-entry if j == k else changed_entry(entry, point[k], phase * B[k][j])
                 for j, entry in enumerate(point))


def reverse_sign_and_swap(point):
    x, y, z = point
    return (-y, -x, -z)


def images(point):
    a, b = point
    positive = (1 - b, 1 + a, b - a - 1)
    cyclic = tuple(positive[shift:] + positive[:shift] for shift in range(3))
    return cyclic + tuple(map(reverse_sign_and_swap, cyclic))


def printed_negative(point):
    a, b = point
    return (-1 - b, a - 1, b - a + 1)


def determinant(left, right):
    return left[0] * right[1] - left[1] * right[0]


def neighbors(a, b):
    if a == 0:
        yield (1, 0)
        return
    for orientation in (-1, 1):
        x = (-orientation * pow(b, -1, a)) % a if a > 1 else 0
        y = (orientation + b * x) // a
        if y < 0:
            x, y = x + a, y + b
        yield (x, y)


def triangle_and_limits(vertex, neighbor, m):
    a, b = vertex
    x, y = neighbor
    points = (vertex, (x + m * a, y + m * b), (x + (m + 1) * a, y + (m + 1) * b))
    assert all(p >= 0 and q > 0 and gcd(p, q) == 1 for p, q in points)
    assert all(abs(determinant(p, q)) == 1 for p, q in combinations(points, 2))
    first_side = determinant(vertex, points[1])
    assert first_side == determinant(vertex, points[2])

    for base, offset, vertices in zip(images((0, 0)), images(neighbor), zip(*map(images, points))):
        anchor, near, farther = vertices
        direction = tuple(v - u for u, v in zip(base, anchor))
        assert any(direction) and sum(direction) == 0 and abs(sum(anchor)) == 1
        assert tuple(v - m * d for v, d in zip(near, direction)) == offset
        assert tuple(v - u for u, v in zip(near, farther)) == direction
        yield vertices, (anchor, direction)


def forward_check(vertices):
    """Check every reduced word through DEPTH and look for a signed orthant."""
    orthant = {tuple(sign(sum(vertices[0])) * int(i == j) for j in range(3))
               for i in range(3)}
    stack = [(vertices, None, 1, 0)]
    checked = 0
    reaches_orthant = False
    while stack:
        current, previous, phase, depth = stack.pop()
        for coordinates in zip(*current):
            assert min(coordinates) >= 0 or max(coordinates) <= 0, current
        checked += 1
        reaches_orthant |= set(current) == orthant
        if depth < DEPTH:
            for k in range(3):
                if k != previous:
                    moved = tuple(step(point, k, phase) for point in current)
                    stack.append((moved, k, -phase, depth + 1))
    return checked, reaches_orthant


def check_printed_failure():
    """The printed phi_4 boundary sequence has a separator at every sample."""
    anchor = printed_negative((0, 1))
    assert anchor == (-2, -1, 2)
    for m in (1, 2, 3, 10, 31, 1000):
        odd_vertex = m if m % 2 else m + 1
        points = (anchor, printed_negative((1, odd_vertex)))
        for _ in range((odd_vertex + 1) // 2):
            points = tuple(step(step(point, 2, 1), 0, -1) for point in points)
        assert points == (anchor, (0, 0, -1))
    print("Printed phi_4 boundary failures reproduced at m = 1, 2, 3, 10, 31, 1000")


def main():
    check_printed_failure()
    for phase, k, i, j in product((-1, 1), range(3), range(3), range(3)):
        entry = phase * B[i][j]
        updated = -entry if k in (i, j) else changed_entry(entry, phase * B[i][k], phase * B[k][j])
        assert updated == -entry

    swap = (1, 0, 2)
    for phase, k, point in product((-1, 1), range(3), product(range(-3, 4), repeat=3)):
        moved = step(point, k, phase)
        assert sum(moved) == sum(point)
        assert step(moved, k, -phase) == point
        assert step(reverse_sign_and_swap(point), swap[k], phase) == reverse_sign_and_swap(moved)

    cases = {(0, 1), (1, 1), (1, 2), (2, 1), (3, 2), (2, 5), (5, 2)}
    primitive = [(a, b) for a, b in product(range(9), range(1, 9)) if gcd(a, b) == 1]
    primitive.extend(((54, 89), (89, 55)))
    sequences = 0
    words = 0
    orthants_found = 0
    triangles_checked = 0
    for a, b in primitive:
        for neighbor, m in product(neighbors(a, b), (1, 3, 31, 1000)):
            for vertices, limits in triangle_and_limits((a, b), neighbor, m):
                sequences += 1
                if (a, b) in cases and m <= 3:
                    checked, found = forward_check(vertices)
                    words += checked
                    orthants_found += found
                    triangles_checked += 1
                    checked, _ = forward_check(limits)
                    words += checked
    assert orthants_found == triangles_checked
    print(f"Farey limit samples: {sequences}")
    print(f"Triangles reaching a signed orthant: {orthants_found}/{triangles_checked}")
    print(f"Cone/word sign-coherence checks through depth {DEPTH}: {words}")


if __name__ == "__main__":
    main()
