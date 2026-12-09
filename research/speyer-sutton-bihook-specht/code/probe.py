"""Run and certify small reproductions and sparse cyclic-vector calculations."""

import argparse
import itertools
import json
from collections import Counter
from math import comb
from time import process_time

from klr import Bihook, add, expression, matching_paths, swap


EXAMPLES = (((3, 0, 3, 0), 20), ((2, 1, 2, 1), 80),
            ((1, 2, 1, 2), 20), ((6, 0, 3, 0), 84))
PRIMES = (3, 5, 7)


def require_equal(left, right):
    if left != right:
        raise AssertionError((left, right))


def apply_dot(module, i, vector):
    result = Counter()
    for tableau, coefficient in vector.items():
        add(result, module.dot(i, tableau), coefficient)
    return result


def verify_action(module):
    """Check every affine and cyclotomic defining relation on every basis vector."""
    checked = 0
    for tableau in module.tableaux():
        checked += 1
        v = {tableau: 1}
        weight = module.weight(tableau)

        def cross(i, vector):
            return module.apply_cross(i, vector)

        def dot(i, vector):
            return apply_dot(module, i, vector)

        cyclotomic = v
        for _ in range(module.charge.count(weight[0])):
            cyclotomic = dot(0, cyclotomic)
        require_equal(cyclotomic, {})
        for i in range(module.n):
            for other in dot(i, v):
                require_equal((module.weight(other), module.degree(other)),
                              (weight, module.degree(tableau) + 2))
            for j in range(i):
                require_equal(dot(j, dot(i, v)), dot(i, dot(j, v)))
        for i in range(module.n - 1):
            x, y = weight[i:i + 2]
            direction = module.arrow(x, y)
            for other in cross(i, v):
                require_equal((module.weight(other), module.degree(other)),
                              (swap(weight, i), module.degree(tableau) + (-2 if x == y else abs(direction))))
            correction = {tableau: 1} if x == y else {}
            for lhs, rhs in ((cross(i, dot(i + 1, v)), dot(i, cross(i, v))),
                             (dot(i + 1, cross(i, v)), cross(i, dot(i, v)))):
                add(rhs, correction)
                require_equal(lhs, rhs)
            for j in range(module.n):
                if j not in (i, i + 1):
                    require_equal(dot(j, cross(i, v)), cross(i, dot(j, v)))
            for j in range(i - 1):
                require_equal(cross(j, cross(i, v)), cross(i, cross(j, v)))
            square = Counter()
            if direction:
                add(square, dot(i + 1, v), direction)
                add(square, dot(i, v), -direction)
            elif x != y:
                square.update(v)
            require_equal(cross(i, cross(i, v)), square)
            if i + 2 < module.n:
                lhs = cross(i, cross(i + 1, cross(i, v)))
                rhs = cross(i + 1, cross(i, cross(i + 1, v)))
                if x == weight[i + 2]:
                    add(rhs, v, direction)
                require_equal(lhs, rhs)
    for i in range(module.n):
        require_equal(module.dot(i, module.seed), {})
    for i in module.internal:
        require_equal(module.cross(i, module.seed), {})
    for word in module.garnir:
        require_equal(module.apply_word(word, {module.seed: 1}), {})
    return checked


def dimension(shape):
    a, b, c, d = shape
    return comb(a + b + c + d, a + b) * comb(a + b - 1, b) * comb(c + d - 1, d)


def defects(module):
    count = [module.residues.count(i) for i in range(module.e)]
    defect = 2 * count[0] - sum((count[i] - count[i - 1]) ** 2 for i in range(module.e)) // 2
    return count, defect


def constraints(module, tableaux):
    rows = {}
    for j, t in enumerate(tableaux):
        vectors = [(("y", i), module.dot(i, t)) for i in range(module.n)]
        vectors.extend((("psi", i), module.cross(i, t)) for i in module.internal)
        vectors.extend((("garnir", *word), module.apply_word(word, {t: 1}))
                       for word in module.garnir)
        for relation, vector in vectors:
            for coordinate, coefficient in vector.items():
                rows.setdefault((relation, coordinate), [0] * len(tableaux))[j] = coefficient
    return rows


def kernel(rows, width, p):
    pivots = {}
    for row in rows:
        row = [x % p for x in row]
        for column, x in enumerate(row):
            if not x:
                continue
            if column not in pivots:
                inverse = pow(x, -1, p)
                pivots[column] = [r * inverse % p for r in row]
                break
            row = [(r - x * s) % p for r, s in zip(row, pivots[column])]
    basis = []
    for free in range(width):
        if free in pivots:
            continue
        v = [0] * width
        v[free] = 1
        for column in sorted(pivots, reverse=True):
            v[column] = -sum(x * y for x, y in zip(v, pivots[column])) % p
        basis.append(v)
    return basis


def unit_elimination(rows, width):
    """Record singleton unit rows yielding field-independent zero coefficients."""
    remaining = set(range(width))
    steps = []
    for_support = [(key, {i for i, x in enumerate(row) if x}) for key, row in rows.items()]
    while True:
        progress = False
        for key, support in for_support:
            live = support & remaining
            if len(live) == 1:
                column = live.pop()
                if abs(rows[key][column]) == 1:
                    remaining.remove(column)
                    steps.append([key, column])
                    progress = True
        if not progress:
            return steps


def square_coordinates(module, tableaux, vector, p, columns):
    image = {t: x for t, x in zip(tableaux, vector) if x}
    squared = Counter()
    for i, t in enumerate(tableaux):
        if vector[i]:
            if i not in columns:
                columns[i] = expression(t)
            add(squared, module.apply_word(columns[i], image), vector[i])
    return {t: x % p for t, x in squared.items() if x % p}


def ring_check(module, tableaux, basis, p, limit=5000):
    if len(basis) == 1:
        return {"verdict": "scalar", "nontrivial_idempotents": 0}
    if p ** len(basis) > limit:
        return {"verdict": "unsearched"}
    nontrivial = []
    columns = {}
    for coordinates in itertools.product(range(p), repeat=len(basis)):
        vector = [sum(x * y for x, y in zip(coordinates, col)) % p for col in zip(*basis)]
        image = {t: x for t, x in zip(tableaux, vector) if x}
        if not image or image == {module.seed: 1}:
            continue
        if square_coordinates(module, tableaux, vector, p, columns) == image:
            nontrivial.append(vector)
    return {"verdict": "decomposable" if nontrivial else "indecomposable",
            "nontrivial_idempotents": len(nontrivial), "witness": next(iter(nontrivial), None)}


def calculate(e, shape, certify=False):
    module = Bihook(e, shape)
    residue, defect = defects(module)
    count, paths = matching_paths(shape, module.residues, module.residues)
    tableaux = list(paths)
    require_equal(count, len(tableaux))
    degrees = [module.degree(t) for t in tableaux]
    rows = constraints(module, tableaux)
    unit_steps = unit_elimination(rows, len(tableaux))
    prime_results = []
    for p in PRIMES:
        homogeneous = {}
        for d in sorted(set(degrees)):
            indices = [i for i, degree in enumerate(degrees) if degree == d]
            subbasis = kernel(([row[i] for i in indices] for row in rows.values()), len(indices), p)
            if subbasis:
                homogeneous[str(d)] = len(subbasis)
        basis = kernel(rows.values(), len(tableaux), p)
        require_equal(sum(homogeneous.values()), len(basis))
        prime_results.append({"p": p, "endomorphism_degrees": homogeneous,
                              **ring_check(module, tableaux, basis, p)})
    result = {"e": e, "shape": shape, "dimension": dimension(shape), "residue": residue,
              "defect": defect, "candidate_degrees": dict(sorted(Counter(degrees).items())),
              "constraint_rows": len(rows), "unit_eliminated": len(unit_steps), "fields": prime_results}
    if certify:
        result["candidate_tableaux"] = tableaux
        result["constraints"] = [[rel, t, row] for (rel, t), row in sorted(rows.items())]
        result["unit_steps"] = unit_steps
    module.cross.cache_clear()
    module.dot.cache_clear()
    return result


def show(record):
    print(json.dumps(record, sort_keys=True), flush=True)


def reproduce():
    for shape, expected in EXAMPLES:
        module = Bihook(3, shape)
        tableaux = list(module.tableaux())
        require_equal((len(tableaux), dimension(shape)), (expected, expected))
        require_equal({tuple(t.count(i) for i in range(3))
                       for t in map(module.weight, tableaux)}, {(sum(shape) // 3,) * 3})
        require_equal(verify_action(module), expected)
        _, paths = matching_paths(shape, module.residues, module.residues)
        require_equal(list(paths), list(module.tableaux(module.residues)))
        record = calculate(3, shape, certify=True)
        for field in record["fields"]:
            require_equal(field["endomorphism_degrees"], {"0": 2})
            decomposable = not (shape == (6, 0, 3, 0) and field["p"] == 3)
            require_equal(field["verdict"], "decomposable" if decomposable else "indecomposable")
        show(record)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    sub.add_parser("reproduce")
    single = sub.add_parser("one")
    single.add_argument("e", type=int)
    single.add_argument("shape", type=int, nargs=4)
    single.add_argument("--certificate", action="store_true")
    args = parser.parse_args()
    if args.mode == "reproduce":
        reproduce()
    if args.mode == "one":
        start = process_time()
        record = calculate(args.e, tuple(args.shape), args.certificate)
        record["cpu_s"] = round(process_time() - start, 6)
        show(record)


if __name__ == "__main__":
    main()
