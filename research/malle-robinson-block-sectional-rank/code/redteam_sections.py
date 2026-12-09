"""Enumerate subgroups and their Frattini quotients using permutations."""

from collections import Counter
from itertools import product


def compose(left, right):
    return tuple(left[value] for value in right)


def close(generators, identity, multiply):
    found = {identity}
    pending = [identity]
    while pending:
        current = pending.pop()
        for generator in generators:
            element = multiply(current, generator)
            if element not in found:
                found.add(element)
                pending.append(element)
    return frozenset(found)


def permutation_group(modulus, carry):
    points = list(product(range(modulus), range(modulus), range(2), range(2)))
    indices = {point: index for index, point in enumerate(points)}

    def permutation(transform):
        return tuple(indices[transform(*point)] for point in points)

    horizontal = permutation(lambda x, y, i, j: ((x + 1) % modulus, y, i, j))
    vertical = permutation(lambda x, y, i, j: (x, (y + 1) % modulus, i, j))
    invert = permutation(lambda x, y, i, j: (
        (-x + i * carry) % modulus, (-y + i * carry) % modulus, 1 - i, j
    ))
    interchange = permutation(lambda x, y, i, j: (y, x, i, 1 - j))
    identity = tuple(range(len(points)))
    elements = [identity, *sorted(close(
        [horizontal, vertical, invert, interchange], identity, compose
    ) - {identity})]
    assert len(elements) == 4 * modulus**2
    indices = {element: index for index, element in enumerate(elements)}
    return [[indices[compose(left, right)] for right in elements] for left in elements]


def all_subgroups(table):
    """Adjoin each possible element to each subgroup in increasing closure."""
    trivial = frozenset({0})
    generators = {trivial: ()}
    pending = [trivial]
    while pending:
        subgroup = pending.pop()
        yield subgroup
        remaining = set(range(len(table))) - subgroup
        while remaining:
            element = min(remaining)
            enlarged_generators = (*generators[subgroup], element)
            enlarged = close(enlarged_generators, 0, lambda a, b: table[a][b])
            if enlarged not in generators:
                generators[enlarged] = enlarged_generators
                pending.append(enlarged)
            # Each element of this coset generates the same enlargement.
            remaining.difference_update(table[element][member] for member in subgroup)


def check(modulus, carry, expected_rank, expected_center_size):
    table = permutation_group(modulus, carry)
    center_size = sum(all(table[a][b] == table[b][a] for b in range(len(table)))
                      for a in range(len(table)))
    assert center_size == expected_center_size
    ranks = Counter()
    for subgroup in all_subgroups(table):
        squares = {table[a][a] for a in subgroup}
        frattini = close(squares, 0, lambda a, b: table[a][b])
        index, remainder = divmod(len(subgroup), len(frattini))
        assert not remainder and index & (index - 1) == 0
        ranks[index.bit_length() - 1] += 1
    assert max(ranks) == expected_rank
    print(f"m={modulus} carry={carry} order={len(table)} center={center_size} "
          f"sectional_rank={max(ranks)} subgroups={sum(ranks.values())} "
          f"frattini_ranks={dict(sorted(ranks.items()))}")


if __name__ == "__main__":
    check(2, 0, 3, 4)
    check(2, 1, 3, 4)
    check(4, 0, 4, 2)
    check(4, 2, 4, 2)
    check(8, 0, 4, 2)
    check(8, 4, 4, 2)
