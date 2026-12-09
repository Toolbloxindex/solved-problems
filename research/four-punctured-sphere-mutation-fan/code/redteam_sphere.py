"""Independent finite checks of BMRV's sphere coordinates against row mutation."""

from itertools import product
from math import gcd


PUNCTURES = tuple(product(range(2), repeat=2))
ORIGIN, P01, P10, P11 = PUNCTURES
# Figure 7 of BMRV. Each lifted edge label is determined by its parity endpoints.
EDGES = tuple(map(frozenset, (
    (ORIGIN, P10), (ORIGIN, P01), (ORIGIN, P11),
    (P01, P11), (P10, P11), (P01, P10),
)))
J = ((0, 1, -1), (-1, 0, 1), (1, -1, 0))
B = tuple(row * 2 for row in J) * 2


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def rotate(p):
    return p[0] + p[1], -p[0]


def parity(p):
    return tuple(x % 2 for x in p)


def representative(p):
    return tuple(-x for x in p) if p < (0, 0) else p


def transform_vector(vector, map_point):
    result = [0] * 6
    for edge, value in zip(EDGES, vector, strict=True):
        image = frozenset(parity(map_point(point)) for point in edge)
        result[EDGES.index(image)] = value
    return tuple(result)


def rotate_n(point, steps):
    for _ in range(steps % 3):
        point = rotate(point)
    return point


def formula(slope, first, second):
    """Proposition 9.8 at the origin, with notched tags encoded by 1."""
    a, b = slope
    difference = b - a
    if first and second:
        if b:
            return (-((b - 1) // 2), 1 + a // 2, difference // 2,
                    -(b // 2), (a + 1) // 2, (difference - 1) // 2)
    elif first:
        return (-(b // 2), (a + 1) // 2, (difference + 1) // 2,
                -((b + 1) // 2), a // 2, difference // 2)
    elif second:
        return (-((b + 1) // 2), a // 2, difference // 2,
                -(b // 2), (a + 1) // 2, (difference + 1) // 2)
    elif a:
        return (-1 - b // 2, (a - 1) // 2, (difference + 1) // 2,
                -((b + 1) // 2), a // 2, 1 + difference // 2)
    return None


def shear_row(slope, endpoint=None, first=None, second=None):
    rows = set()
    for steps in range(3):
        a, b = base = representative(rotate_n(slope, steps))
        if b < 0:
            continue
        if endpoint is None:
            row = (-b, a, b - a) * 2
        else:
            row = formula(base, first, second)
            if row is None:
                continue
        row = transform_vector(row, lambda p: rotate_n(p, -steps))
        if endpoint is not None:
            x, y = endpoint
            row = transform_vector(row, lambda p: (p[0] + x, p[1] + y))
        rows.add(row)
    assert len(rows) == 1, (slope, endpoint, first, second, rows)
    return rows.pop()


def extended_mutation(matrix, k):
    pivot_row = matrix[k]
    result = []
    for i, row in enumerate(matrix):
        pivot = row[k]
        multiplier = max(pivot, 0)
        if i == k:
            result.append(tuple(-x for x in row))
            continue
        result.append(tuple(
            -x if j == k else x + multiplier * max(y, 0)
            - max(-pivot, 0) * max(-y, 0)
            for j, (x, y) in enumerate(zip(row, pivot_row, strict=True))
        ))
    return tuple(result)


def coherent_words(matrix, depth, previous=None):
    for column in zip(*matrix[6:], strict=True):
        assert min(column) >= 0 or max(column) <= 0, (matrix, column)
    if depth == 0:
        return 1
    return 1 + sum(
        coherent_words(extended_mutation(matrix, k), depth - 1, k)
        for k in range(6) if k != previous
    )


def is_acyclic(matrix):
    remaining = set(range(len(matrix)))
    while remaining:
        sources = {i for i in remaining if all(matrix[j][i] <= 0 for j in remaining)}
        if not sources:
            return False
        remaining.difference_update(sources)
    return True


def check_mutation_orbit():
    pending = [B]
    seen = {B}
    while pending:
        matrix = pending.pop()
        assert all(abs(entry) <= 2 for row in matrix for entry in row)
        assert not is_acyclic(matrix)
        for k in range(6):
            image = extended_mutation(matrix, k)
            if image not in seen:
                pending.append(image)
                seen.add(image)
    return len(seen)


def main():
    print(f"{check_mutation_orbit()} labelled exchange matrices in the closed orbit, every one cyclic")
    slopes = tuple(
        (a, b) for a in range(13) for b in range(-12, 13)
        if gcd(a, b) == 1 and (a > 0 or b > 0)
    )
    distinct_rays = set()
    for w in slopes:
        closed = shear_row(w)
        distinct_rays.add(closed)
        assert closed[:3] == closed[3:] and sum(closed[:3]) == 0
        assert gcd(*closed) == 1
        for p, flags in product(PUNCTURES, product(range(2), repeat=2)):
            row = shear_row(w, p, *flags)
            assert all(abs(2 * x - y) <= 2 for x, y in zip(row, closed, strict=True))
    assert len(distinct_rays) == len(slopes)
    print(f"{len(slopes)} primitive closed slopes and {16 * len(slopes)} tagged-arc rows pass the charts, seam and offset tests")

    cases = (((1, 0), (0, 1)), ((0, 1), (-1, 0)), ((1, -1), (0, 1)),
             ((3, 2), (1, 1)), ((3, -2), (-1, 1)), ((2, -3), (1, -1)))
    checks = 0
    assemblies = 0
    for w, z in cases:
        assert det(w, z) == 1
        closed = shear_row(w)
        for p, tags in product(PUNCTURES, product(range(2), repeat=2)):
            q = parity((p[0] + z[0], p[1] + z[1]))
            fixed = tuple(
                shear_row(w, endpoint, fixed_tag, variable_tag)
                for endpoint, fixed_tag in zip((p, q), tags, strict=True)
                for variable_tag in (0, 1)
            )
            checks += coherent_words(B + fixed + (closed,), 4)
            for turns in (-40, 0, 40):
                # det(z+2jw,z+2(j+1)w)=-2. They have the same endpoints,
                # and each meets just one endpoint of each fixed arc.
                transverse = tuple(
                    shear_row((z[0] + 2 * t * w[0], z[1] + 2 * t * w[1]), p, *tags)
                    for t in (turns, turns + 1)
                )
                checks += coherent_words(B + fixed + transverse, 4)
            assemblies += 1
    print(f"{assemblies} mixed cones and {3 * assemblies} tagged triangulations tested with {checks} exact cone/word checks through depth 4")


if __name__ == "__main__":
    main()
