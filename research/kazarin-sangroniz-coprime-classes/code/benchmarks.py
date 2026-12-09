"""Reproduce the three controls by independent permutation orbit enumeration."""
from itertools import product
from math import gcd


def compose(f, g):
    return tuple(f[i] for i in g)


def cycle(degree, *points):
    result = list(range(degree))
    for i, j in zip(points, points[1:] + points[:1]):
        result[i - 1] = j - 1
    return tuple(result)


def generated(*generators):
    identity = tuple(range(len(generators[0])))
    group = {identity}
    pending = [identity]
    while pending:
        element = pending.pop()
        for generator in generators:
            successor = compose(element, generator)
            if successor not in group:
                group.add(successor)
                pending.append(successor)
    return group


def class_sizes(group):
    inverses = {g: tuple(g.index(i) for i in range(len(g))) for g in group}
    unseen = set(group)
    sizes = []
    while unseen:
        x = min(unseen)
        orbit = {compose(compose(g, x), inverses[g]) for g in group}
        assert orbit <= unseen
        unseen.difference_update(orbit)
        sizes.append(len(orbit))
    return sorted(sizes)


def check(name, group, left, right, orders, counts):
    assert (len(group), len(left), len(right)) == orders
    assert left <= group and right <= group
    assert gcd(len(left), len(right)) == 1
    products = {compose(a, b) for a, b in product(left, right)}
    assert products == group
    sizes = [class_sizes(x) for x in (group, left, right)]
    assert tuple(map(len, sizes)) == counts
    print(name, orders, counts, sizes)


def linear_action(columns):
    images = []
    for vector in range(1, 8):
        result = 0
        for bit, column in enumerate(columns):
            if vector & (1 << bit):
                result ^= column
        images.append(result - 1)
    return tuple(images)


s4 = generated(cycle(4, 1, 2, 3, 4), cycle(4, 1, 2))
check("S4", s4, generated(cycle(4, 1, 2, 3, 4), cycle(4, 1, 3)),
      generated(cycle(4, 1, 2, 3)), (24, 8, 3), (5, 5, 3))

a4 = generated(cycle(5, 1, 2, 3), cycle(5, 1, 2, 4))
c5 = generated(cycle(5, 1, 2, 3, 4, 5))
a5 = generated(cycle(5, 1, 2, 3), cycle(5, 1, 2, 4), cycle(5, 1, 2, 3, 4, 5))
check("A5", a5, a4, c5, (60, 12, 5), (5, 4, 5))

gl3 = {perm for cols in product(range(1, 8), repeat=3)
       if len(set(perm := linear_action(cols))) == 7}
stabilizer = {g for g in gl3 if g[0] == 0}
# Multiplication by x in F_2[x]/(x^3+x+1).
singer = generated(linear_action((2, 4, 3)))
check("GL3(2)", gl3, stabilizer, singer, (168, 24, 7), (6, 5, 7))
