"""Exact controls for BMRV Theorem 9.1 and the simultaneous chamber limit."""

from fractions import Fraction
from itertools import product
from math import gcd


def positive_leading(a, b):
    triple = (-b, a, b - a)
    return triple * 2


def positive_arc_rows(a, b):
    """The first three rows of Theorem 9.1 before coordinate permutations."""
    return (
        (-((b - 1) // 2), a // 2 + 1, (b - a) // 2,
         -(b // 2), (a + 1) // 2, (b - a - 1) // 2),
        (-(b // 2) - 1, (a - 1) // 2, (b - a + 1) // 2,
         -((b + 1) // 2), a // 2, (b - a) // 2 + 1),
        (-(b // 2), (a + 1) // 2, (b - a + 1) // 2,
         -((b + 1) // 2), a // 2, (b - a) // 2),
    )


def offsets(a, b):
    leading = positive_leading(a, b)
    return tuple(
        tuple(2 * value - base for value, base in zip(row, leading, strict=True))
        for row in positive_arc_rows(a, b)
    )


def sector_triples(a, b):
    return ((-b, a, b - a), (-b, a + 2 * b, -a - b), (2 * a + b, -a, -a - b))


def rotate(triple, places):
    return triple[places:] + triple[:places]


def projective_leading(w):
    a, b = w
    if a < 0 or a == 0 and b < 0:
        a, b = -a, -b
    return sector_triples(a, b)[0 if b >= 0 else 1 if a + b >= 0 else 2]


def unit(vector):
    norm = sum(map(abs, vector))
    return tuple(Fraction(value, norm) for value in vector)


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def shear(w, x, j):
    return tuple(value + 2 * j * det(w, x) * base for value, base in zip(x, w, strict=True))


def main():
    for a, b in product(range(2), repeat=2):
        residue = offsets(a, b)
        assert all(abs(entry) <= 2 for row in residue for entry in row)
        assert offsets(a + 2, b) == offsets(a, b + 2) == residue
    print("Shear offsets: 12 parity rows; bounded by one before and after the sector permutations")

    for u, v in ((1, 0), (0, 1)):
        positive = sector_triples(u, v)[0]
        assert sector_triples(u + v, -u)[1] == rotate(positive, 1)
        assert sector_triples(v, -u - v)[2] == rotate(positive, 2)
    assert sector_triples(1, 0)[0] == sector_triples(1, 0)[1]
    assert sector_triples(1, -1)[1] == sector_triples(1, -1)[2]
    assert sector_triples(0, 1)[0] == sector_triples(0, -1)[2]
    print("Slope charts: both linear maps checked on a basis; three boundaries agree")

    count = 0
    for w in ((1, 0), (1, -1), (0, 1), (2, 3), (2, -1), (2, -5)):
        for z in ((1, 0), (0, 1), (2, -1), (3, 5)):
            if det(w, z) == 0:
                continue
            previous_error = None
            for j in (20, 200, 2000, 20000):
                image = shear(w, z, j)
                assert shear(w, w, j) == w
                assert shear(w, image, -j) == z
                assert det(w, image) == det(w, z)
                assert tuple(value % 2 for value in image) == tuple(value % 2 for value in z)
                assert gcd(*image) == 1
                error = sum(abs(a - b) for a, b in zip(
                    unit(projective_leading(image)), unit(projective_leading(w)), strict=True
                ))
                assert previous_error is None or error < previous_error
                previous_error = error
                count += 1
            assert previous_error < Fraction(1, 1000)
    print(f"Integer shears: {count} primitive-vector controls with both signs and boundary slopes")


if __name__ == "__main__":
    main()
