"""Exact rational catalecticant controls for point-evaluation intervals."""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, prod


def catalecticant(form, order):
    """Use sorted tuples of variable indices as monomials."""
    rows = defaultdict(dict)
    for term, coefficient in form.items():
        splits = set()
        for positions in combinations(range(len(term)), order):
            left_positions = set(positions)
            left = tuple(term[i] for i in positions)
            right = tuple(term[i] for i in range(len(term)) if i not in left_positions)
            splits.add((left, right))
        for left, right in splits:
            rows[left][right] = coefficient
    return rows


def insert(row, pivots):
    """Fraction-free elimination, with primitive integer rows."""
    while row:
        lead = min(row)
        if lead not in pivots:
            pivots[lead] = row
            return True
        pivot = pivots[lead]
        a, b = row[lead], pivot[lead]
        divisor = gcd(a, b)
        row = {
            key: value
            for key in row.keys() | pivot.keys()
            if (value := (b // divisor) * row.get(key, 0)
                - (a // divisor) * pivot.get(key, 0))
        }
        if row:
            content = gcd(*row.values())
            row = {key: value // content for key, value in row.items()}
    return False


def image_basis(form, order):
    pivots = {}
    for _, row in sorted(catalecticant(form, order).items()):
        insert(row, pivots)
    return pivots


def half_profile(form, degree):
    return tuple(len(image_basis(form, i)) for i in range(degree // 2 + 1))


def base_seed(degree, start):
    base = range(start, start + 3)
    return {
        term + (index,): 1
        for index, term in enumerate(
            combinations_with_replacement(base, degree - 1), start + 3
        )
    }


def evaluation(point, degree):
    return dict.fromkeys(combinations_with_replacement(point, degree), 1)


def add_evaluation(form, point, degree):
    for term, value in evaluation(point, degree).items():
        form[term] = form.get(term, 0) + value


def check_lift(degree, blocks):
    seed = base_seed(degree, 0)
    size = 3 + comb(degree + 1, 2)
    mid = degree // 2
    expected = (1,) + tuple(
        comb(i + 2, 2) + comb(degree - i + 2, 2) for i in range(1, mid + 1)
    )
    actual = half_profile(seed, degree)
    assert actual == expected
    print(f"degree {degree}, full Perazzo seed: {actual}", flush=True)

    lone = blocks * size
    r = lone + 1
    c = r - 1
    form = {(lone,) * degree: 1}
    for block in range(blocks):
        form.update(base_seed(degree, block * size))

    # Degree-two evaluations on the union of y=0 and the y-axis span
    # every permissible evaluation. Choose them modulo the initial image.
    pivots = image_basis(form, degree - 2)
    old = len(pivots)
    candidate_points = [(i,) for i in range(lone)]
    candidate_points.extend(combinations(range(lone), 2))
    for point in candidate_points:
        if insert(evaluation(point, 2), pivots):
            add_evaluation(form, point, degree)
    a = comb(r + 1, 2) - c
    assert len(pivots) == a
    gap = blocks * (degree - 2 * mid + 1)
    for step in range(3):
        actual = half_profile(form, degree)
        assert actual == (1, r, a, a - gap + step)
        print(f"degree {degree}, r={r}, c={c}, added {len(pivots) - old} lower evaluations, middle step {step}: {actual}", flush=True)
        if step < 2:
            point = (0, 1, size) if step == 0 else (0, 2, size)
            if blocks == 1:
                point = (0, 3, 4 + step)
            add_evaluation(form, point, degree)


def check_split_ideal():
    degree = 8
    # The ideal yz(y-z,w) cuts out the two lines and the displayed point.
    coordinates = {(i, 0, 1) for i in range(5)}
    coordinates.update((0, i, 1) for i in range(5))
    coordinates.add((1, 1, 0))

    def evaluate(point, order):
        return {
            term: value
            for term in combinations_with_replacement(range(3), order)
            if (value := prod(point[i] for i in term))
        }

    form = {(i,) * degree: 1 for i in range(3)}
    expected = [1, 3, 3, 3, 3]
    for order, target in ((2, 6), (3, 8), (4, 10)):
        pivots = image_basis(form, degree - order)
        for point in sorted(coordinates):
            if not insert(evaluate(point, order), pivots):
                continue
            for term, value in evaluate(point, degree).items():
                form[term] = form.get(term, 0) + value
            for i in range(order, 5):
                expected[i] += 1
            assert half_profile(form, degree) == tuple(expected)
        assert expected[order] == target
        print(f"degree 8, split ideal, after degree {order}: {tuple(expected)}")


def main():
    check_lift(6, blocks=2)
    check_lift(7, blocks=1)
    check_split_ideal()


if __name__ == "__main__":
    main()
