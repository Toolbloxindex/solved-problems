"""Independent finite test for the norm gap, using only multiplication tables."""

from collections import Counter
from fractions import Fraction
from itertools import product
import sys


def dicyclic(m, twist):
    # Normal forms a^i b^j, with b a b^-1 = a^-1 and b^2 = a^twist.
    return [[2 * ((i + (-1)**j * k + twist*j*ell) % m) + (j ^ ell)
             for k, ell in product(range(m), range(2))]
            for i, j in product(range(m), range(2))]


def heisenberg(p):
    # Upper unitriangular matrices with entries a, b and c at 12, 23 and 13.
    return [[((a+d) % p*p + (b+e) % p)*p + (c+f+a*e) % p
             for d, e, f in product(range(p), repeat=3)]
            for a, b, c in product(range(p), repeat=3)]


def automorphisms(table, generators):
    size = len(table)
    # Choose one fixed positive generator word for each entry.
    words = [None] * size
    words[0] = ()
    frontier = [0]
    for x in frontier:
        for i, gen in enumerate(generators):
            y = table[x][gen]
            if words[y] is None:
                words[y] = (*words[x], i)
                frontier.append(y)
    assert len(frontier) == size
    # Every automorphism occurs among the candidate generator images.
    for images in product(range(size), repeat=len(generators)):
        perm = []
        for word in words:
            value = 0
            for i in word:
                value = table[value][images[i]]
            perm.append(value)
        if len(set(perm)) == size and all(
            perm[table[x][y]] == table[perm[x]][perm[y]]
            for x, y in product(range(size), repeat=2)
        ):
            yield tuple(perm)


def composition_powers(perm):
    identity = tuple(range(len(perm)))
    powers = [identity]
    current = perm
    while current != identity:
        powers.append(current)
        current = tuple(perm[x] for x in current)
    return powers


def coset_power(table, powers, x, n):
    # Binary powering in the semidirect product with the actual cyclic action.
    a, i = 0, 0
    b, j = x, 1 % len(powers)
    while n:
        if n & 1:
            a = table[a][powers[i][b]]
            i = (i+j) % len(powers)
        b = table[b][powers[j][b]]
        j = (j+j) % len(powers)
        n //= 2
    assert i == 0
    return a


def audit(name, table, generators, expected_automorphisms):
    elements = range(len(table))
    identity = 0
    inverse = [row.index(identity) for row in table]
    assert all(table[x][identity] == table[identity][x] == x for x in elements)
    assert all(table[table[x][y]][z] == table[x][table[y][z]]
               for x, y, z in product(elements, repeat=3))
    assert all(table[inverse[x]][x] == identity for x in elements)

    actions = [[table[table[x][v]][inverse[x]] for v in elements]
               for x in elements]
    derived = {table[actions[x][y]][inverse[y]]
               for x, y in product(elements, repeat=2)}
    derived.add(identity)
    while True:
        enlarged = {table[x][y] for x, y in product(derived, repeat=2)}
        if enlarged == derived:
            break
        derived = enlarged
    assert all(table[x][y] == table[y][x] for x, y in product(derived, repeat=2))
    inner = {tuple(action) for action in actions}

    outcomes = Counter()
    closest = None
    n56 = {}
    perms = list(automorphisms(table, generators))
    assert len(perms) == expected_automorphisms
    for perm in perms:
        powers = composition_powers(perm)
        for n in range(2, 13):
            if n % len(powers):
                continue
            values = [coset_power(table, powers, x, n) for x in elements]
            misses = sum(v != identity for v in values)
            if not misses:
                outcomes['full'] += 1
                continue
            assert misses * 2**n >= len(elements), (name, perm, n, misses)
            ratio = Fraction(len(elements)-misses, len(elements))
            if closest is None or ratio > closest[0]:
                closest = ratio, n
            if n in (5, 6):
                n56[n] = max(n56.get(n, 0), ratio)
            if any(v not in derived for v in values):
                assert 2*misses >= len(elements)
                outcomes['proper_quotient'] += 1
                continue
            outcomes['proper_derived'] += 1
            if perm not in inner:
                outcomes['outer_proper_derived'] += 1
            # Check every left-difference support via equality of the group
            # values, independently of the commutator expansion and signs.
            for y in elements:
                support = sum(values[table[y][x]] != values[x] for x in elements)
                assert support <= 2*misses
                assert not support or support * 2**(n-1) >= len(elements)
                outcomes['nonzero_left_difference'] += bool(support)

    print(name, f'order={len(elements)}', f'derived={len(derived)}',
          f'derived_central={all(actions[x][a] == a for x in elements for a in derived)}',
          f'automorphisms={len(perms)}', f'max_proper={closest}',
          f'max_n5={n56.get(5)}', f'max_n6={n56.get(6)}', dict(sorted(outcomes.items())))
    return outcomes


def audit_affine_field():
    # F_32 = F_2[u]/(u^5+u^2+1). These powers certify a cyclic unit group.
    field_units = [1]
    for _ in range(31):
        x = field_units[-1] << 1
        field_units.append(x ^ 0b100101 if x & 32 else x)
    assert set(field_units[:-1]) == set(range(1, 32)) and field_units[-1] == 1
    logarithm = {x: j for j, x in enumerate(field_units[:-1])}
    squares = [0] + [field_units[2*logarithm[x] % 31] for x in range(1, 32)]
    # Index the affine transformation x -> u^i x+b by (i,b).
    entries = list(product(range(31), range(32)))
    table = []
    for i, b in entries:
        scaled = [0] + [field_units[(i+logarithm[c]) % 31] for c in range(1, 32)]
        table.append([32*((i+j) % 31) + (b ^ scaled[c]) for j, c in entries])
    frobenius = tuple(32*(2*i % 31) + squares[b] for i, b in entries)
    powers = composition_powers(frobenius)
    assert len(powers) == 5
    assert all(frobenius[table[x][y]] == table[frobenius[x]][frobenius[y]]
               for x, y in product(range(len(entries)), repeat=2))
    for k in range(1, 5):
        values = [coset_power(table, composition_powers(powers[k]), x, 5)
                  for x in range(len(entries))]
        assert all(v < 32 for v in values)  # Derived group is the translation group.
        assert all(values[32*i:32*(i+1)].count(0) == 16 for i in range(31))
    print('AGL1(F32) order=992: four outer order-five twists, each 496/992 roots')


def main():
    print(sys.version.split()[0])
    totals = Counter()
    for example in (
        ('trivial', [[0]], (), 1),
        ('C5', [[(i+j) % 5 for j in range(5)] for i in range(5)], (1,), 4),
        ('D8', dicyclic(4, 0), (2, 1), 8),
        ('Q8', dicyclic(4, 2), (2, 1), 24),
        ('Dic3', dicyclic(6, 3), (2, 1), 12),
        ('Dic4', dicyclic(8, 4), (2, 1), 32),
        ('Dic5', dicyclic(10, 5), (2, 1), 40),
        ('UT3(F3)', heisenberg(3), (9, 3), 432),
        ('UT3(F5)', heisenberg(5), (25, 5), 12000),
    ):
        totals.update(audit(*example))
    print('total', dict(sorted(totals.items())))
    audit_affine_field()


if __name__ == '__main__':
    main()
