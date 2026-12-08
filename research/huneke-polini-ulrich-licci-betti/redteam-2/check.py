"""Independent monomial tangent and nonreduced collision spot checks."""

from itertools import combinations


def monomials(degree):
    return [
        (i, j, degree - i - j)
        for i in range(degree + 1)
        for j in range(degree - i + 1)
    ]


def divides(a, b):
    return all(x <= y for x, y in zip(a, b))


def tangent(standard):
    """Solve the monomial pairwise lcm relations by identifying coefficients."""
    generators = [
        m
        for degree in range(1, 5)
        for m in monomials(degree)
        if m not in standard
        and all(tuple(x - (i == j) for j, x in enumerate(m)) in standard
                for i in range(3) if m[i])
    ]
    dimensions = {}
    for shift in range(-4, 3):
        unknowns = [
            (i, m) for i, g in enumerate(generators) for m in sorted(standard)
            if sum(m) == sum(g) + shift
        ]
        parent = {u: u for u in unknowns}
        parent[None] = None  # The zero coefficient.

        def find(u):
            while u != parent[u]:
                u = parent[u]
            return u

        for (i, g), (j, h) in combinations(enumerate(generators), 2):
            lcm = tuple(map(max, g, h))
            for output in standard:
                if sum(output) != sum(lcm) + shift:
                    continue
                u, v = [
                    (idx, tuple(a + b - c for a, b, c in zip(output, gen, lcm)))
                    for idx, gen in ((i, g), (j, h))
                ]
                parent[find(u if u in parent else None)] = find(v if v in parent else None)
        dimensions[shift] = len({find(u) for u in parent}) - 1
    return len(generators), dimensions


def check_tangent_rows():
    rows = {
        (1, 1): (24, 11, 1), (1, 5): (28, 15, 5),
        (1, 6): (44, 11, 6), (1, 7): (66, 5, 7),
        (2, 0): (22, 8, 0), (2, 5): (32, 3, 10),
        (3, 1): (6, 9, 3), (3, 3): (12, 3, 9), (3, 4): (24, -3, 12),
    }
    quadrics = [(2, 0, 0), (1, 1, 0), (1, 0, 1)]
    for (q, b), expected in rows.items():
        slices = [
            [m for m in monomials(d) if not any(divides(g, m) for g in quadrics[:q])]
            for d in range(4)
        ]
        standard = set(slices[0] + slices[1] + slices[2] + slices[3][:b])
        assert len(standard) == 10 - q + b
        generators, t = tangent(standard)
        assert t.get(2, 0) == 0
        actual = tuple(t[d] - t[-3 - d] for d in (-1, 0, 1))
        assert actual == expected
        print(f"q={q} b={b} mu={generators}: direct tangent ranks {t}; differences {actual}")


def rank(rows, prime):
    echelon = {}
    for row in rows:
        row = [x % prime for x in row]
        for i, value in enumerate(row):
            if not value:
                continue
            if i not in echelon:
                echelon[i] = [x * pow(value, -1, prime) % prime for x in row]
                break
            row = [(x - value * y) % prime for x, y in zip(row, echelon[i])]
    return len(echelon)


def check_nonreduced_collision(prime):
    # I=(x^2,xy,y^3)+m^4. The chart z=1 of (I_3) is the
    # nonreduced D=k[x,y]/(x^2,xy,y^3). A'=S/((x^2,xy)+m^3).
    fixed = [
        m for d in range(3) for m in monomials(d)
        if not any(divides(g, m) for g in ((2, 0, 0), (1, 1, 0)))
    ]
    moving = [(0, 0), (1, 0), (0, 1), (0, 2)]

    def image(m):
        return [int(m == a) for a in fixed] + [int(m[:2] == b) for b in moving]

    # Give t and the moving variables degree 1. In degree d, strip
    # the common t powers in each coordinate of the map on S[t]_d.
    previous = []
    special = []
    for degree in range(6):
        current = [image(m) for m in monomials(degree)]
        next_rows = previous + current
        old_rank = rank(previous, prime)
        special.append(rank(next_rows, prime) - old_rank)
        for m, row in zip(monomials(degree), current):
            in_ideal = degree >= 4 or any(
                divides(g, m) for g in ((2, 0, 0), (1, 1, 0), (0, 3, 0))
            )
            assert (rank(previous + [row], prime) == old_rank) == in_ideal
        previous = next_rows
    assert tuple(special) == (1, 3, 4, 4, 0, 0)
    assert rank(previous, prime) == len(fixed) + len(moving) == 12
    standard = set(fixed)
    standard.update((i, j, 3 - i - j) for i, j in moving)
    mu, t = tangent(standard)
    assert mu == 7 and sum(t.values()) >= 30 + 3 * len(moving)
    print(f"F_{prime}: nonreduced collision special fiber {special}; generic rank 12; "
          f"mu={mu}, tangent dimension={sum(t.values())} (licci would require 36)")


if __name__ == "__main__":
    check_tangent_rows()
    for characteristic in (2, 3, 101):
        check_nonreduced_collision(characteristic)
