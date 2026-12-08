"""Recompute the Lattès obstruction from the published mod-10 generators."""
from math import gcd

IDENTITY = (1, 0, 0, 1)


def mul(left, right, m):
    a, b, c, d = left
    e, f, g, h = right
    return ((a*e+b*g) % m, (a*f+b*h) % m, (c*e+d*g) % m, (c*f+d*h) % m)


def det(matrix):
    a, b, c, d = matrix
    return a*d-b*c


def closure(generators, m):
    elements = [IDENTITY]
    seen = {IDENTITY}
    for left in elements:
        for right in generators:
            entry = mul(left, right, m)
            if entry not in seen:
                seen.add(entry)
                elements.append(entry)
    return seen


def is_good(matrix, m):
    determinant = det(matrix)
    trace = matrix[0] + matrix[3]
    return gcd((1 + determinant - trace) * (1 + determinant + trace), m) == 1


def check_published_image():
    # Daniels–Morrow, arXiv:2008.09886v3, §8.1, p. 23, first Borel row.
    generators = [(9, 5, 1, 2), (4, 5, 1, 9), (8, 5, 1, 8)]
    group = closure(generators, 10)
    assert len(group) == 240
    assert not any(is_good(g, 10) for g in group)
    projected_sizes = []
    for prime in (2, 5):
        projected = {tuple(entry % prime for entry in g) for g in group}
        projected_sizes.append((len(projected), sum(is_good(g, prime) for g in projected)))
    assert projected_sizes == [(6, 2), (80, 20)]
    print("Published 1369e1: |G10|=240, |C10|=0, |C2|=2 of 6, |C5|=20 of 80")


if __name__ == "__main__":
    check_published_image()
