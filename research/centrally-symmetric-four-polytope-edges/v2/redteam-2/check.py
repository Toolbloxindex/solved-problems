"""Independent exact checks for the Stage 2 red-team review."""
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
AXES = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
REPS12 = tuple(tuple(17 * x for x in e) for e in AXES) + (
    (-6, 9, -12, 19), (-10, -19, 14, -8),
)
REPS14 = tuple(tuple(18 * x for x in e) for e in AXES) + (
    (-10, 20, -21, 16), (24, 11, 46, -36), (-43, 16, -59, 28),
)


def data(name):
    return json.loads((ROOT / "data" / name).read_text())


def det(rows):
    if not rows:
        return 1
    return sum(
        (-1)**i * value * det(tuple(row[:i] + row[i + 1:] for row in rows[1:]))
        for i, value in enumerate(rows[0])
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def zero_in_hull(points):
    # A minimal convex representation of zero in R^3 has at most four
    # positive coefficients and a one-dimensional linear dependence.
    for size in range(1, 5):
        for simplex in combinations(points, size):
            for axes in combinations(range(3), size - 1):
                matrix = tuple(tuple(p[a] for p in simplex) for a in axes)
                weights = tuple(
                    (-1)**i * det(tuple(row[:i] + row[i + 1:] for row in matrix))
                    for i in range(size)
                )
                if not any(weights):
                    continue
                if all(w * weights[0] > 0 for w in weights) and all(
                    sum(w * p[a] for w, p in zip(weights, simplex)) == 0
                    for a in range(3)
                ):
                    return True
                # A nonzero cofactor vector spans the solutions on these
                # coordinates, so another choice cannot help this subset.
                break
    return False


def independently_exposed(points, i, j):
    # Quotient by the endpoint difference. A strict exposing functional
    # exists iff zero is strictly separable from the projected differences.
    a, b = points[i], points[j]
    direction = tuple(x - y for x, y in zip(a, b))
    pivot = next(k for k, x in enumerate(direction) if x)
    quotient = [
        tuple(direction[pivot] * (a[k] - p[k]) - direction[k] * (a[pivot] - p[pivot])
              for k in range(4) if k != pivot)
        for t, p in enumerate(points) if t not in (i, j)
    ]
    return not zero_in_hull(quotient)


def check_witness(reps, point_file, supports, edge_count):
    points = reps + tuple(tuple(-x for x in p) for p in reps)
    assert tuple(map(tuple, data(point_file)["points"])) == points
    m = len(reps)
    assert len(set(points)) == 2 * m
    assert det(reps[:4])
    certified = set()
    for i, j, h, c in supports:
        assert 0 <= i < j < 2 * m and j != i + m and h > 0
        assert all(dot(p, c) == h if k in (i, j) else dot(p, c) < h
                   for k, p in enumerate(points))
        opposite = tuple(sorted(((i + m) % (2 * m), (j + m) % (2 * m))))
        assert (i, j) not in certified and opposite not in certified
        certified.update(((i, j), opposite))

    edges = {(i, j) for i, j in combinations(range(2 * m), 2)
             if independently_exposed(points, i, j)}
    assert edges == certified and len(edges) == edge_count
    assert {i for e in edges for i in e} == set(range(2 * m))
    missing = [(i, j) for i, j in combinations(range(2 * m), 2)
               if j != i + m and (i, j) not in edges]
    print(f"{2*m} vertices: {len(edges)} edges; all support orbits match; "
          f"missing cross edges {missing}")


def check_missing_graphs():
    pairs = tuple(combinations(range(7), 2))
    examined = 0
    survivors = []
    for missing_count in range(4):
        for missing in combinations(pairs, missing_count):
            examined += 1
            if all(sum(k not in pair for pair in missing) >= 2 for k in range(7)):
                assert missing_count == 3 and len(set(sum(missing, ()))) == 6
                survivors.append(missing)
    assert len(survivors) == 105 and ((0, 1), (2, 3), (4, 5)) in survivors
    print(f"Deletion condition: {examined} missing-pair sets, {len(survivors)} "
          "survivors (all three disjoint pairs)")


def check_planar_signs():
    pairs = ((0, 1), (2, 3), (4, 5))
    valid = 0
    examined = 0
    for order in permutations(range(6)):
        position = {label: rank for rank, label in enumerate(order)}
        # (1, rank) represents every order in a semicircle for signs.
        for eps in product((1, -1), repeat=6):
            examined += 1
            if not all(
                eps[a] * eps[b] * (position[k] - position[a]) * (position[k] - position[b]) > 0
                for a, b in pairs for k in range(6) if k not in (a, b)
            ):
                continue
            valid += 1
            alternate = [
                {tuple(sorted((order[j], order[(j + 1) % 6])))
                 for j in range(start, 6, 2)}
                for start in range(2)
            ]
            assert set(pairs) in alternate
            assert not (alternate[0] & alternate[1])
    assert valid == 768 and examined == 46080
    print(f"Singleton projection: {examined} labelled order/sign assignments, "
          f"{valid} satisfy transfer constraints, all place the pairs in one alternating matching")


def check_tied_circuit():
    rows = ((6, -1), (6, 1), (7, 5), (5, 7), (1, 6), (-1, 6))
    assert all(det((a, b)) > 0 for a, b in combinations(rows, 2))
    blocks = tuple(zip(rows[::2], rows[1::2], strict=True))
    sums = tuple(tuple(a + b for a, b in zip(*block, strict=True)) for block in blocks)
    assert {det(pair) for pair in combinations(sums, 2)} == {144}
    for selected, direction in enumerate(((-2, 1), (1, 1), (-1, 2))):
        evaluations = [tuple(dot(row, direction) for row in block) for block in blocks]
        assert all(a * b > 0 for a, b in evaluations)
        weights = [abs(a + b) for a, b in evaluations]
        assert 2 * weights[selected] == sum(weights)
    print("Planar circuit: all three tied minimum choices attain equality with strict block signs")


if __name__ == "__main__":
    supports12 = ((*s["endpoints"], 1, tuple(map(Fraction, s["c"])))
                  for s in data("witness12-supports.json"))
    supports14 = ((i, j, h, c) for i, j, h, *c in data("witness14-small-supports.json")["supports"])
    check_witness(REPS12, "witness12.json", supports12, 56)
    check_witness(REPS14, "witness14-small.json", supports14, 76)
    check_missing_graphs()
    check_planar_signs()
    check_tied_circuit()
