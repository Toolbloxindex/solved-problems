"""Independent exact spot checks for the Stage 5 written proof."""

from fractions import Fraction
from itertools import combinations, permutations, product


def rotations(vector):
    return [vector[i:] + vector[:i] for i in range(len(vector))]


def inverse(matrix):
    size = len(matrix)
    rows = [
        [Fraction(x) for x in row] + [Fraction(j == i) for j in range(size)]
        for i, row in enumerate(matrix)
    ]
    for i in range(size):
        pivot = next(j for j in range(i, size) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [entry / rows[i][i] for entry in rows[i]]
        for j in range(size):
            if j != i:
                factor = rows[j][i]
                rows[j] = [a - factor * b for a, b in zip(rows[j], rows[i])]
    return [row[size:] for row in rows]


def verify_cyclic_simplex(vector):
    vertices = rotations(vector)
    to_barycentric = inverse(list(zip(*vertices)))
    size = len(vector)
    low, high = min(vector), max(vector)
    ranges = range(low, high + 1)
    integral_points = set()
    tested = 0
    for coords in product(ranges, repeat=size - 1):
        last = 1 - sum(coords)
        if last not in ranges:
            continue
        point = coords + (last,)
        tested += 1
        if all(sum(a * b for a, b in zip(row, point)) >= 0 for row in to_barycentric):
            integral_points.add(point)
    assert integral_points == set(vertices)
    return tested


def less_quadratic(a, b):
    """Compare a[0]+a[1]sqrt(5) and b[0]+b[1]sqrt(5)."""
    r, s = a[0] - b[0], a[1] - b[1]
    if s == 0:
        return r < 0
    if r * s >= 0:
        return s < 0
    if s > 0:
        return r * r > 5 * s * s
    return r * r < 5 * s * s


def cyclic_projection_records():
    size = 5
    minima = {}
    for first in product(range(-6, 7), repeat=size - 1):
        vector = first + (1 - sum(first),)
        norm = sum(x * x for x in vector)
        if norm > 35:
            continue
        adjacent_products = sum(vector[i] * vector[(i + 1) % size] for i in range(size))
        # Up to an additive constant and a positive factor, this is ||P_+ z||^2.
        score = 4 * adjacent_products + norm, norm
        if norm not in minima or less_quadratic(score, minima[norm][0]):
            minima[norm] = score, vector
    record = None
    count = 0
    for norm, (score, vector) in sorted(minima.items()):
        if record is None or less_quadratic(score, record):
            record = score
            count += 1
            tested = verify_cyclic_simplex(vector)
            print(f"C5: norm squared {norm}, score {score}, {tested} candidates, five vertices")
    assert count >= 3


def johnson_residues():
    edges = list(combinations(range(5), 2))
    pentagons = {
        frozenset(tuple(sorted((order[i], order[(i + 1) % 5]))) for i in range(5))
        for order in permutations(range(5))
    }
    assert len(pentagons) == 12
    columns = {tuple(edge in cycle for cycle in pentagons) for edge in edges}
    assert len(columns) == 10
    assert all(sum(v in e for e in c) == 2
               for c in pentagons for v in range(5))

    # Modulo 7 the orbit matrix of the W-ray has kernel ker D, where D
    # sends edge weights to the five vertex degrees. The six weights on the
    # first four vertices sum to zero. Edges to the fifth are then forced.
    first_edges = list(combinations(range(4), 2))
    count_w = 0
    for free in product(range(7), repeat=5):
        six = free + (-sum(free) % 7,)
        degrees = [sum(x for e, x in zip(first_edges, six) if v in e) for v in range(4)]
        residues = six + tuple(-d % 7 for d in degrees)
        assert sum(residues) != 7
        count_w += 1

    # Modulo 16 the U-ray kernel consists of a_i+a_j with sum a_i=0.
    # This map is injective even modulo 16, since five is odd.
    count_u = 0
    for free in product(range(16), repeat=4):
        values = free + (-sum(free) % 16,)
        residues = tuple((values[i] + values[j]) % 16 for i, j in edges)
        assert sum(residues) != 16
        count_u += 1

    # Verify both integer orbit matrices act as claimed on constants and
    # their selected subspaces, directly from the edge intersection sizes.
    for edge in edges:
        w = [3 if e == edge else -1 if set(e) & set(edge) else 1 for e in edges]
        u = [6 if e == edge else 1 if set(e) & set(edge) else -4 for e in edges]
        assert all(sum(x for e, x in zip(edges, w) if v in e) == 0 for v in range(5))
        assert all(sum(x for e, x in zip(edges, u) if e in c) == 0 for c in pentagons)

    assert (count_w, count_u) == (16807, 65536)
    print(f"S5 on edges: 12 pentagons, 10 distinct columns, {count_w} and {count_u} residues, no extra points")


if __name__ == "__main__":
    for m in (1, 2, 3):
        tested = verify_cyclic_simplex((1 + m, -m, m, -m))
        print(f"C4: m={m}, {tested} candidates, four vertices")
    cyclic_projection_records()
    johnson_residues()
