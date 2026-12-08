"""Exact rational degree slices of the Procesi collision complex in small cases."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, prod

from check import brute, row_sum


def set_partitions(size):
    if size == 0:
        yield ()
        return
    for partition in set_partitions(size - 1):
        yield partition + ((size - 1,),)
        for index, block in enumerate(partition):
            yield partition[:index] + (block + (size - 1,),) + partition[index + 1:]


def refines(fine, coarse):
    return len(fine) > len(coarse) and all(
        any(set(block) <= set(other) for other in coarse) for block in fine
    )


def chain_levels(partitions, order):
    top = max(partitions, key=lambda pi: len(pi[0]))
    proper = [partition for partition in partitions if partition != top]
    levels = [[()], [(pi,) for pi in proper]]
    for _ in range(order - 2):
        levels.append([chain + (pi,) for chain in levels[-1]
                       for pi in proper if refines(chain[-1], pi)])
    return top, levels


def add_to_basis(echelon, vector):
    """Insert a sparse vector into a rational echelon basis."""
    vector = vector.copy()
    while vector:
        first = min(vector)
        entry = vector[first]
        if first not in echelon:
            echelon[first] = {key: Fraction(value, entry) for key, value in vector.items()}
            return
        for key, value in echelon[first].items():
            updated = vector.get(key, 0) - entry * value
            if updated:
                vector[key] = updated
            else:
                vector.pop(key, None)


def raise_degree(basis, shifts):
    """Multiply by one generator, recorded as (z-variable or scalar, sign)."""
    for vector in basis.values():
        result = {}
        for (allocation, degrees), value in vector.items():
            shift = shifts[allocation]
            if shift is None:
                continue
            variable, sign = shift
            if variable is not None:
                degrees = degrees[:variable] + (degrees[variable] + 1,) + degrees[variable + 1:]
            result[allocation, degrees] = value * sign
        yield result


def algebra_slices(partition, allocations, order, vertical, max_q):
    """Generate A_pi inside the fully separated algebra by coordinate evaluation."""
    block_of = {color: index for index, block in enumerate(partition) for color in block}
    indicator = defaultdict(dict)
    zero = (0,) * (order - 1)
    for index, allocation in enumerate(allocations):
        coarse = tuple(block_of[color] for color in allocation)
        indicator[coarse][index, zero] = 1
    slices = defaultdict(dict)
    for vector in indicator.values():
        add_to_basis(slices[0, 0], vector)
    x_maps = [[(i, 1)] * len(allocations) for i in range(order - 1)]
    for label in range(len(allocations[0])):
        x_maps.append([(a[label] - 1, 1) if a[label] else None for a in allocations])
    # The two labels on a length-two vertical segment have v-coordinates w and -w,
    # in their label order, with w^2 = 0. All other v-coordinates are zero.
    y_maps = [[(None, 1 if a.index(0) == label else -1) if a[label] == 0 else None
               for a in allocations] for label in range(len(allocations[0]))] if vertical else []
    for q in range(max_q + 1):
        for t in range(int(vertical) + 1):
            if q:
                for shifts in x_maps:
                    for vector in raise_degree(slices[q - 1, t], shifts):
                        add_to_basis(slices[q, t], vector)
            if t:
                for shifts in y_maps:
                    for vector in raise_degree(slices[q, 0], shifts):
                        add_to_basis(slices[q, t], vector)
    return slices


def ranks_of_differentials(levels, bases, top):
    ranks = []
    for chains, targets in zip(levels, levels[1:]):
        faces = defaultdict(list)
        for index, chain in enumerate(targets):
            for i in range(len(chain)):
                faces[chain[:i] + chain[i + 1:]].append((index, (-1) ** i))
        echelon = {}
        for chain in chains:
            for vector in bases[chain[0] if chain else top].values():
                add_to_basis(echelon, {(index, key): sign * value
                                       for index, sign in faces[chain]
                                       for key, value in vector.items()})
        ranks.append(len(echelon))
    return ranks


def expected_algebra(shapes, partition, q, t):
    dimensions = Counter({(0, 0): 1})
    blocks = [row_sum(*(shapes[color] for color in block)) for block in partition]
    for shape in blocks:
        size = sum(shape)
        standard = brute(shape, size)[(1,) * size]
        expanded = Counter()
        for (q0, t0), coeff0 in dimensions.items():
            for (q1, t1), coeff1 in standard.items():
                expanded[q0 + q1, t0 + t1] += coeff0 * coeff1
        dimensions = expanded
    labels = factorial(sum(map(sum, shapes))) // prod(factorial(sum(b)) for b in blocks)
    order = len(shapes)
    return labels * sum(dimensions[j, t] * comb(q - j + order - 2, order - 2)
                        for j in range(q + 1))


def check(order, vertical, max_q):
    shapes = ((1, 1) if vertical else (1,),) + ((1,),) * (order - 1)
    colors = tuple(color for color, shape in enumerate(shapes) for _ in range(sum(shape)))
    allocations = sorted(set(permutations(colors)))
    partitions = tuple(set_partitions(order))
    top, levels = chain_levels(partitions, order)
    slices = {pi: algebra_slices(pi, allocations, order, vertical, max_q) for pi in partitions}
    for t in range(int(vertical) + 1):
        last = []
        for q in range(max_q + 1):
            bases = {pi: slices[pi][q, t] for pi in partitions}
            expected = {pi: expected_algebra(shapes, pi, q, t) for pi in partitions}
            assert all(len(bases[pi]) == expected[pi] for pi in partitions), (shapes, q, t)
            sizes = [sum(len(bases[chain[0] if chain else top]) for chain in chains)
                     for chains in levels]
            ranks = ranks_of_differentials(levels, bases, top)
            homology = [size - incoming - outgoing for size, incoming, outgoing
                        in zip(sizes, [0] + ranks, ranks + [0], strict=True)]
            assert all(value == 0 for value in homology[:-1]), (shapes, q, t, homology)
            mobius = sum((-1) ** (order - len(pi)) * factorial(len(pi) - 1) * expected[pi]
                         for pi in partitions)
            assert homology[-1] == mobius >= 0, (shapes, q, t, homology, mobius)
            last.append(homology[-1])
        print(f"{shapes}, t-degree {t}: dim H^{order - 2} at q-degrees 0..{max_q} = {last}")


if __name__ == "__main__":
    check(order=2, vertical=False, max_q=2)
    check(order=3, vertical=False, max_q=3)
    check(order=3, vertical=True, max_q=3)
    check(order=4, vertical=False, max_q=4)
