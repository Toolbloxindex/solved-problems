"""Finite checks for the split and nonsplit inversion/interchange extensions."""
from itertools import product


def check(modulus, inversion_lift_square):
    # Normal form: (x, y) r^i t^j. The two lifts commute, t^2 = 1,
    # and r^2 is either zero or the diagonal involution.
    def multiply(left, right):
        x, y, i, j = left
        u, v, k, l = right
        if j:
            u, v = v, u
        if i:
            u, v = -u, -v
        carry = inversion_lift_square if i and k else 0
        return (x + u + carry) % modulus, (y + v + carry) % modulus, i ^ k, j ^ l

    def quotient(g):
        x, y, i, j = g
        return y % 2, ((x-y)//2) % 2, i, j

    even = [(x, y) for x, y in product(range(modulus), repeat=2) if (x+y) % 2 == 0]
    subgroup = {a + exponents for a in even for exponents in product(range(2), repeat=2)}
    generators = [(1, 1, 0, 0), (2, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    assert len({quotient(g) for g in subgroup}) == 16
    assert {g for g in subgroup if quotient(g) == (0, 0, 0, 0)} == {
        (2*x % modulus, 2*y % modulus, 0, 0) for x, y in even
    }
    for g in subgroup:
        for h in generators:
            gh = multiply(g, h)
            assert gh in subgroup
            assert quotient(gh) == tuple(a ^ b for a, b in zip(quotient(g), quotient(h)))
    print(f"m={modulus}, r²=({inversion_lift_square},{inversion_lift_square}), "
          f"|H|={len(subgroup)}, elementary abelian quotient order=16")


if __name__ == "__main__":
    for modulus in [4, 8, 16, 32, 64]:
        for square in [0, modulus//2]:
            check(modulus, square)
