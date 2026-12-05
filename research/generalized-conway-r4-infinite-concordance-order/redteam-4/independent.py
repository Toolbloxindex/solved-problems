"""Calculate reduced mod-three dimensions and induced E and E^2 ranks from Figure 2."""

from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path
import sys

# Isolated mode omits the script directory from the module path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from closed_tangle import apply_surface, block, closure, diagram, mask


def add_scaled(destination, source, scalar):
    for key, coefficient in source.items():
        value = (destination.get(key, 0) + scalar * coefficient) % 3
        if value:
            destination[key] = value
        else:
            destination.pop(key, None)


def combine(first, second):
    output = []
    for column in first:
        image = {}
        for middle, coefficient in column.items():
            add_scaled(image, second[middle], coefficient)
        output.append(image)
    return output


def rank(columns):
    pivots = {}
    for original in columns:
        column = dict(original)
        while column:
            pivot = max(column)
            if pivot not in pivots:
                pivots[pivot] = column
                break
            scale = (-column[pivot] * pivots[pivot][pivot]) % 3
            add_scaled(column, pivots[pivot], scale)
    return len(pivots)


def by_source(entries):
    result = defaultdict(list)
    for (source, target), coefficients in entries.items():
        if coefficients:
            result[source].append((target, coefficients))
    return result


def family_complex(n):
    twists, zero, negative, walk, _ = diagram(n)
    assert n < 0 and negative == [False, True, True, False, False]
    local = [block(abs(amount), resolution) for amount, resolution in zip(twists, zero)]
    negative_count = sum(abs(k) for k, neg in zip(twists, negative) if neg)
    positive_count = sum(map(abs, twists)) - negative_count
    cells = {}
    graded = defaultdict(list)
    for choices in product(*(range(len(terms)) for terms, _, _, _ in local)):
        terms = [local[b][0][i] for b, i in enumerate(choices)]
        shapes = tuple(term[0][0] for term in terms)
        degrees = [term[1] for term in terms]
        height = sum(degrees) - negative_count
        components = closure(shapes)[0]
        marked = next(i for i, circle in enumerate(components) if 0 in circle)
        prefix = tuple((-1)**sum(degrees[:b]) for b in range(5))
        cells[choices] = (shapes, marked, prefix)
        quantum = sum(term[2] for term in terms) - positive_count + 2 * negative_count
        quantum += 1 - len(components)  # Normalize the quotient unknot to q=0.
        free = [i for i in range(len(components)) if i != marked]
        for dots in range(len(components)):
            graded[height, quantum + 2*dots].extend(
                (choices, mask(indices)) for indices in combinations(free, dots))
    indices = {degree: {basis: i for i, basis in enumerate(group)}
               for degree, group in graded.items()}

    # Collect signed products from the actual based traversal. The product
    # convention is composition with the rightmost saddle acting first.
    same_box = [dict() for _ in twists]
    mixed = {}
    for (left, (b, i, _)), (right, (c, j, _)) in combinations(enumerate(walk), 2):
        sign = (-1)**(left + right)
        if b == c:
            if i != j:
                for key, coeff in local[b][3][i, j].items():
                    add_scaled(same_box[b].setdefault(key, {}), coeff, sign)
        else:
            pair = (b, i, c, j) if b < c else (c, j, b, i)
            add_scaled(mixed, {pair: sign if b < c else -sign}, 1)
    within = [by_source(entries) for entries in same_box]
    between = [(b, c, weight, by_source(local[b][2][i]), by_source(local[c][2][j]))
               for (b, i, c, j), weight in mixed.items()
               if local[b][2][i] and local[c][2][j]]
    differentials = [by_source(terms[1]) for terms in local]

    def entries(choices, operator):
        _, _, prefix = cells[choices]
        if not operator:
            for b, differential in enumerate(differentials):
                for target, coefficients in differential[choices[b]]:
                    yield ((b, target, coefficients),), prefix[b]
            return
        for b, maps in enumerate(within):
            for target, coefficients in maps[choices[b]]:
                yield ((b, target, coefficients),), 1
        for b, c, weight, first, second in between:
            for i, left in first[choices[b]]:
                for j, right in second[choices[c]]:
                    yield ((b, i, left), (c, j, right)), weight * prefix[b] * prefix[c]

    def cobordisms(choices, operator):
        result = defaultdict(dict)
        for changes, weight in entries(choices, operator):
            destination = list(choices)
            for b, target, _ in changes:
                destination[b] = target
            for terms in product(*(coefficients.items() for _, _, coefficients in changes)):
                dots = [0]*5
                scalar = weight
                for (b, _, _), (dot, coefficient) in zip(changes, terms, strict=True):
                    dots[b] = dot
                    scalar *= coefficient
                add_scaled(result[tuple(destination)], {tuple(dots): scalar}, 1)
        return result

    def matrix(source, target, operator):
        source_index = indices.get(source, {})
        target_index = indices.get(target, {})
        columns = []
        previous = None
        for choices, labels in source_index:
            if choices != previous:
                morphisms = cobordisms(choices, operator)
                original_shape = cells[choices][0]
                previous = choices
            column = {}
            for destination, morphism in morphisms.items():
                shape, marked, _ = cells[destination]
                for dots, weight in morphism.items():
                    output = apply_surface(original_shape, shape, dots, labels)
                    for new_labels, coefficient in output.items():
                        if not new_labels & (1 << marked):
                            index = target_index[destination, new_labels]
                            add_scaled(column, {index: coefficient}, weight)
            columns.append(column)
        return columns

    differential = {}
    action = {}
    for h, q in indices:
        differential[h, q] = matrix((h, q), (h+1, q), False)
        action[h, q] = matrix((h, q), (h-2, q+4), True)
    return indices, differential, action


def invariants(n):
    groups, differential, action = family_complex(n)
    d_ranks = {degree: rank(columns) for degree, columns in differential.items()}
    paths = []
    for h, q in sorted(groups):
        degree = h, q
        d = differential[degree]
        e = action[degree]
        assert not any(combine(d, differential.get((h+1, q), [])))
        assert combine(d, action.get((h+1, q), [])) == combine(
            e, differential.get((h-2, q+4), []))
        square = combine(e, action.get((h-2, q+4), []))
        # The retract can have E^3 nonzero on chains. Check it on homology.
        cube = combine(square, action.get((h-4, q+8), []))
        outgoing_rank = d_ranks[degree]
        dimension = len(groups[degree]) - outgoing_rank - d_ranks.get((h-1, q), 0)
        assert dimension >= 0
        induced = []
        for power, operator in enumerate((e, square, cube), 1):
            target_h, target_q = h - 2*power, q + 4*power
            boundaries = differential.get((target_h-1, target_q), [])
            offset = len(groups.get((h+1, q), {}))
            augmented = [top | {i+offset: c for i, c in bottom.items()}
                         for top, bottom in zip(d, operator, strict=True)]
            augmented.extend({i+offset: c for i, c in column.items()} for column in boundaries)
            operator_rank = rank(augmented) - outgoing_rank - d_ranks.get((target_h-1, target_q), 0)
            assert 0 <= operator_rank <= dimension
            induced.append(operator_rank)
        assert induced[2] == 0
        if dimension:
            paths.append([h, q, dimension, *induced[:2]])
    return dict(n=n, paths=paths)


if __name__ == '__main__':
    for n_text in sys.argv[1:]:
        print(json.dumps(invariants(int(n_text)), separators=(',', ':')), flush=True)
