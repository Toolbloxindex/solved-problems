"""Pure Python permutation enumeration of selected controls and obstruction."""


def multiply(left, right):
    return tuple(right[i] for i in left)


def inverse(permutation):
    result = list(permutation)
    for i, image in enumerate(permutation):
        result[image] = i
    return tuple(result)


def cycles(degree, *orbits):
    result = list(range(degree))
    for orbit in orbits:
        for i, point in enumerate(orbit):
            result[point - 1] = orbit[(i + 1) % len(orbit)] - 1
    return tuple(result)


def closure(*generators):
    identity = tuple(range(len(generators[0])))
    elements = {identity}
    pending = [identity]
    while pending:
        g = pending.pop()
        for generator in generators:
            h = multiply(g, generator)
            if h not in elements:
                elements.add(h)
                pending.append(h)
    return elements


def count(group, n, twist):
    identity = tuple(range(len(twist)))
    twist_inverse = inverse(twist)
    numerator = 0
    for x in group:
        image = x
        norm = identity
        for _ in range(n):
            norm = multiply(norm, image)
            image = multiply(multiply(twist_inverse, image), twist)
            if image not in group:
                raise ValueError('twist does not preserve the group')
        if image != x:
            raise ValueError('twist order does not divide n')
        numerator += norm == identity
    return numerator


def examples():
    identity = tuple(range(4))
    rotation = cycles(4, (1, 2, 3, 4))
    reflection = cycles(4, (2, 4))
    dihedral = closure(rotation, reflection)
    cycle_3 = cycles(4, (1, 2, 3))
    alternating = closure(cycle_3, cycles(4, (2, 3, 4)))
    symmetric = closure(rotation, cycles(4, (1, 2)))
    yield 'c2-dihedral', dihedral, 2, identity, 6, 8
    yield 'c2-inner', dihedral, 2, reflection, 6, 8
    yield 'c3-A4', alternating, 3, identity, 9, 12
    yield 'c3-A4-inner', alternating, 3, cycle_3, 9, 12
    yield 'A4-external-6', alternating, 6, cycles(4, (1, 2)), 6, 12
    yield 'S4', symmetric, 6, identity, 18, 24
    for n, prime, numerator in [(5, 11, 45), (6, 7, 36)]:
        translation = tuple((x + 1) % prime for x in range(prime))
        multiplication = tuple(3 * x % prime for x in range(prime))
        yield (f'frobenius-{n}', closure(translation, multiplication), n,
               tuple(range(prime)), numerator, n * prime)


if __name__ == '__main__':
    for name, group, n, twist, numerator, order in examples():
        result = count(group, n, twist), len(group)
        if result != (numerator, order):
            raise ValueError(f'{name}: unexpected count {result}')
        print(name, n, result[0], result[1], sep=',')
