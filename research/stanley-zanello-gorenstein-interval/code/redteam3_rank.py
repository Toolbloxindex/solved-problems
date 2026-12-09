"""Independent exact Hankel-matrix checks for the Stage 3 written proof."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def monomial_splits(monomial):
    factors = []
    while monomial:
        factors.append(range((monomial & 15) + 1))
        monomial >>= 4
    for exponents in product(*factors):
        yield sum(exponents), sum(power << (4 * j) for j, power in enumerate(exponents))


def rows(form, degree):
    matrix = defaultdict(dict)
    for monomial, value in form.items():
        for order, left in monomial_splits(monomial):
            if order == degree:
                matrix[left][monomial - left] = value
    return matrix.values()


def insert(basis, vector):
    vector = dict(vector)
    while vector:
        leading = max(vector)
        coefficient = vector[leading]
        if leading not in basis:
            basis[leading] = {m: Fraction(x, coefficient) for m, x in vector.items()}
            return True
        for m, value in basis[leading].items():
            difference = vector.get(m, 0) - coefficient * value
            if difference:
                vector[m] = difference
            else:
                vector.pop(m, None)
    return False


def row_space(vectors):
    basis = {}
    for vector in vectors:
        insert(basis, vector)
    return basis


def evaluation(point, degree):
    answer = {}
    active = [j for j, x in enumerate(point) if x]
    for powers in combinations_with_replacement(active, degree):
        monomial = sum(1 << (4 * j) for j in powers)
        answer[monomial] = prod(point[j] for j in powers)
    return answer


def added(form, point, degree, weight):
    result = dict(form)
    for term, value in evaluation(point, degree).items():
        value = result.get(term, 0) + weight * value
        if value:
            result[term] = value
        else:
            result.pop(term, None)
    return result


def half_profile(form, degree):
    return tuple(len(row_space(rows(form, i))) for i in range(degree // 2 + 1))


def pure_sum(r, degree):
    return {degree << (4 * j): j + 1 for j in range(r)}


def split_points(r, degree, c):
    """Use a tensor grid on a union with coordinate factors in the relation."""
    v = degree // 2 - 1
    grid = (0, 1, -1, 2, -2, 3)
    for point in product(grid, repeat=r):
        if not any(point):
            continue
        product_vanishes = point[0] == 0
        if v >= 3:
            product_vanishes |= point[1] == 0
        if v >= 4:
            product_vanishes |= point[0] + point[1] == 0
        if v == 2:
            linear_ideal_vanishes = not any(point[1:c + 1])
        else:
            linear_ideal_vanishes = point[0] == point[1] and not any(point[2:c + 1])
        if not c or product_vanishes or linear_ideal_vanishes:
            yield point


def small_split(r, degree, c):
    d = degree // 2
    points = tuple(split_points(r, degree, c))
    targets = [comb(r + i - 1, i) for i in range(d + 1)]
    targets[d - 1] -= c
    targets[d] -= c * r - comb(c, 2)
    assert [len(row_space(evaluation(p, i) for p in points)) for i in range(d + 1)] == targets
    form = pure_sum(r, degree)
    actual = list(half_profile(form, degree))
    for j in range(1, d + 1):
        for point in points:
            if actual[j] == targets[j]:
                break
            if not insert(row_space(rows(form, degree - j)), evaluation(point, j)):
                continue
            old_lower = [row_space(rows(form, degree - i)) for i in range(j)]
            for i in range(j, d + 1):
                actual[i] += 1
            for weight in (-1, Fraction(3, 2)):
                candidate = added(form, point, degree, weight)
                assert half_profile(candidate, degree) == tuple(actual)
                for i, basis in enumerate(old_lower):
                    for row in rows(candidate, degree - i):
                        assert not insert(basis, row)
            form = candidate
        assert actual[j] == targets[j]
    print(f"split locus e={degree}, r={r}, c={c}: {tuple(actual)}", flush=True)


def perazzo_seed(degree):
    form = {}
    for j, bases in enumerate(combinations_with_replacement(range(3), degree - 1), 3):
        monomial = (1 << (4 * j)) + sum(1 << (4 * i) for i in bases)
        form[monomial] = -1 if j % 2 else 1
    return form


def ternary_quintic_seed():
    form = {}
    for j in range(5):
        for t in range(3 * j + 1, 3 * j + 4):
            for term, value in evaluation((1, t, t**5), 5).items():
                monomial = term + (1 << (4 * (j + 3)))
                form[monomial] = form.get(monomial, 0) + value
    return form


def positive_deficit(form, degree, size, r, c):
    """Check a nonunimodal lower endpoint inside the interval theorem's domain."""
    d = degree // 2
    y = r - 1
    form.update({degree << (4 * j): 1 for j in range(size, r)})
    seed = half_profile(form, degree)
    assert seed[1] == r and seed[2] - seed[3] == degree - 2 * d + 1
    basis = row_space(rows(form, degree - 2))
    for i in range(r):
        point = tuple(int(i == j) for j in range(r))
        if insert(basis, evaluation(point, 2)):
            form = added(form, point, degree, 1)
    for i, j in combinations(range(r), 2):
        if j == y and i < c:
            continue
        point = tuple(1 if k == i else -2 if k == j else 0 for k in range(r))
        if insert(basis, evaluation(point, 2)):
            form = added(form, point, degree, 1)
    a = comb(r + 1, 2) - c
    dimension_bound = comb(r - c + 2, 3)
    assert dimension_bound >= a and len(basis) == a
    b = a - (degree - 2 * d + 1)
    assert half_profile(form, degree) == (1, r, a, b)
    print(f"positive deficit e={degree}, r={r}, c={c}: start b={b}, a={a}, bound={dimension_bound}", flush=True)
    for support in combinations(range(r), 3):
        if y in support and support[0] < c:
            continue
        coordinates = dict(zip(support, (1, -1, 2), strict=True))
        point = tuple(coordinates.get(j, 0) for j in range(r))
        if not insert(row_space(rows(form, degree - d)), evaluation(point, d)):
            continue
        form = added(form, point, degree, -1)
        b += 1
        assert half_profile(form, degree) == (1, r, a, b)
        if b == a + 1:
            break
    assert b == a + 1
    print(f"consecutive upward steps reach b={b}", flush=True)


if __name__ == "__main__":
    for r, e, c in ((1, 6, 0), (3, 6, 0), (3, 6, 1), (3, 7, 2),
                    (3, 8, 2), (3, 9, 2), (3, 10, 2), (4, 7, 1)):
        small_split(r, e, c)
    for e in (6, 7):
        size = 3 + comb(e + 1, 2)
        positive_deficit(perazzo_seed(e), e, size, size + 1, 1)
    assert comb(21 - 11 + 2, 3) == comb(21 + 1, 2) - 11 == 220
    positive_deficit(ternary_quintic_seed(), 6, 8, 21, 11)
