"""Exact checks of the polarization identities and ambient singleton quotient."""

from collections import defaultdict
from itertools import combinations, permutations, product
from math import factorial
from platform import python_version


def sign(word):
    return (-1) ** sum(a > b for a, b in combinations(word, 2))


def subsets(n):
    return tuple(tuple(i for i in range(n) if (mask >> i) & 1) for mask in range(1 << n))


def check_permutation_polarization():
    checked = 0
    for m in range(1, 5):
        odd_sets = subsets(2 * m)
        choices = tuple(product(range(2), repeat=m))
        for permutation in permutations(range(m)):
            entries = defaultdict(int)
            for outputs, inputs in product(choices, repeat=2):
                matching = [None] * (2 * m)
                complement = set()
                for j, i in enumerate(permutation):
                    matching[2 * j + inputs[j]] = 2 * i + outputs[i]
                    matching[2 * j + 1 - inputs[j]] = 2 * i + 1 - outputs[i]
                    complement.add(2 * j + 1 - inputs[j])
                for source in odd_sets:
                    image = tuple(matching[j] for j in source)
                    parity = sum(j in complement for j in source)
                    entries[tuple(sorted(image)), source] += (-1) ** parity * sign(image)
            actual = {key: value for key, value in entries.items() if value}
            assert actual == {((), ()): 4 ** m}, (m, permutation, actual)
            checked += 1
    print(f'Permutation polarization: all {checked} permutations in arities 1 through 4.')


def add(target, source, scalar=1):
    for key, value in source.items():
        target[key] = target.get(key, 0) + scalar * value
        if not target[key]:
            del target[key]


def multiply(left, right):
    result = {}
    for (first_exponents, first_odd), a in left.items():
        for (second_exponents, second_odd), b in right.items():
            if set(first_odd).intersection(second_odd):
                continue
            exponents = tuple(i + j for i, j in zip(first_exponents, second_exponents))
            odd = first_odd + second_odd
            add(result, {(exponents, tuple(sorted(odd))): a * b * sign(odd)})
    return result


def pairing(m, i, j):
    exponents = tuple(int(k in (i, m + j)) for k in range(2 * m))
    return {(exponents, ()): 1, ((0,) * (2 * m), (i, m + j)): 1}


def permutation_polynomial(permutation):
    m = len(permutation)
    result = {((0,) * (2 * m), ()): 1}
    for j, i in enumerate(permutation):
        result = multiply(result, pairing(m, i, j))
    return result


def polarize(polynomial, clones, local_degree):
    """The squarefree part with local_degree slots used in each clone block."""
    result = {}
    for (exponents, odd), coefficient in polynomial.items():
        placements = []
        for block, exponent in enumerate(exponents):
            has_odd = block in odd
            assert exponent + has_odd == local_degree
            positions = range(block * clones, (block + 1) * clones)
            block_choices = []
            for support in combinations(positions, local_degree):
                if has_odd:
                    for odd_position in support:
                        block_choices.append((tuple(i for i in support if i != odd_position),
                                              (odd_position,)))
                else:
                    block_choices.append((support, ()))
            placements.append(block_choices)
            coefficient *= factorial(exponent)
        for blocks in product(*placements):
            even = {i for positions, _ in blocks for i in positions}
            odd_positions = tuple(i for _, positions in blocks for i in positions)
            even_exponents = tuple(int(i in even) for i in range(len(exponents) * clones))
            add(result, {(even_exponents, odd_positions): coefficient})
    return result


def check_augmentation_polarization():
    m = 2
    identity = permutation_polynomial((0, 1))
    transposition = permutation_polynomial((1, 0))
    even = {((1,) * (2 * m), ()): 1}
    for transposition_coefficient in (2, -1):
        f = {}
        add(f, identity, 2)
        add(f, transposition, transposition_coefficient)
        augmentation = 2 + transposition_coefficient
        # h = c M - f. Then (c M)^3 = f[(c M)^2 + (c M)h + h^2].
        scaled_even = {key: augmentation * value for key, value in even.items()}
        h = dict(scaled_even)
        add(h, f, -1)
        quotient = multiply(scaled_even, scaled_even)
        add(quotient, multiply(scaled_even, h))
        add(quotient, multiply(h, h))
        assert multiply(f, quotient) == {((3,) * (2 * m), ()): augmentation ** 3}

        placed = multiply(polarize(f, 3, 1), polarize(quotient, 3, 2))
        squarefree = {(evens, odds): value for (evens, odds), value in placed.items()
                      if all(evens[i] + (i in odds) == 1 for i in range(len(evens)))}
        coefficient = (factorial(3) ** (2 * m)) * (augmentation ** 3)
        assert squarefree == {((1,) * (6 * m), ()): coefficient}
    print('Augmentation polarization: two arity-2 integral combinations to arity 6.')


def check_singleton_quotient():
    dimensions = []
    for n in range(1, 7):
        odd_sets = subsets(n)
        vertices = {(outset, inset) for outset in odd_sets for inset in odd_sets
                    if len(outset) == len(inset)}
        edges = defaultdict(list)
        for outset, inset in vertices:
            for i, j in product(range(n), repeat=2):
                if i in outset or j in inset:
                    continue
                larger = (tuple(sorted((*outset, i))), tuple(sorted((*inset, j))))
                coefficient = -sign(outset + (i,)) * sign(inset + (j,))
                edges[outset, inset].append((larger, coefficient))
                edges[larger].append(((outset, inset), coefficient))
        dimension = 0
        while vertices:
            start = vertices.pop()
            signs = {start: 1}
            stack = [start]
            consistent = True
            while stack:
                current = stack.pop()
                for neighbor, coefficient in edges[current]:
                    expected = signs[current] * coefficient
                    if neighbor in signs:
                        consistent &= signs[neighbor] == expected
                    else:
                        vertices.remove(neighbor)
                        signs[neighbor] = expected
                        stack.append(neighbor)
            dimension += consistent
        dimensions.append(dimension)
    assert dimensions == [1, 0, 0, 0, 0, 0]
    print(f'Ambient singleton quotient dimensions in arities 1 through 6: {dimensions}.')


if __name__ == '__main__':
    print(f'Python {python_version()} (exact integer arithmetic).')
    check_permutation_polarization()
    check_augmentation_polarization()
    check_singleton_quotient()
