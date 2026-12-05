"""Independent checks of the equality obstruction using exact modular arithmetic."""

from itertools import product
import sys


def check_characters(prime, long_coordinate):
    """Use cyclic-factor duals to check the restriction argument on an abelian tail."""
    moduli = [prime] * (4 if long_coordinate is None else 3)
    if long_coordinate is not None:
        moduli[long_coordinate] = prime**2
    generators = [tuple(int(i == j) for j in range(len(moduli)))
                  for i in range(len(moduli))]
    y, x, z = generators[:3]
    m = generators[3] if long_coordinate is None else tuple(
        prime * coordinate for coordinate in generators[long_coordinate]
    )
    phase_modulus = max(moduli)

    def linear_combination(coefficients, vectors):
        return tuple(sum(coefficient * vector[i]
                         for coefficient, vector in zip(coefficients, vectors)) % modulus
                     for i, modulus in enumerate(moduli))

    def phase(character, vector):
        return sum(a * b * (phase_modulus // modulus)
                   for a, b, modulus in zip(character, vector, moduli)) % phase_modulus

    characters = [character for character in product(*(range(n) for n in moduli))
                  if phase(character, m) == phase_modulus // prime]
    assert len(characters) == prime**3
    assert len({(phase(character, x), phase(character, z))
                for character in characters}) == prime**2

    valid = witnesses = 0
    for a, b, c, d, e, f in product(range(prime), repeat=6):
        y_delta = linear_combination((a, b, c), (x, z, m))
        x_delta = linear_combination((d, e), (z, m))
        z_delta = linear_combination((f,), (m,))
        deltas = [y_delta, x_delta, z_delta]
        if long_coordinate is None:
            deltas.append((0, 0, 0, 0))
        if any(any((order * value) % modulus for value, modulus in zip(delta, moduli))
               for order, delta in zip(moduli, deltas)):
            continue
        if long_coordinate is not None:
            assert all((prime * value) % modulus == 0
                       for value, modulus in zip(deltas[long_coordinate], moduli))
        # The map is identity on each successive factor, so it is bijective.
        valid += 1
        if f or not d:
            continue
        fixed_on_e3 = [character for character in characters
                       if phase(character, x_delta) == phase(character, z_delta) == 0]
        assert len(fixed_on_e3) == prime**2
        if a:
            assert sum(phase(character, y_delta) != 0 for character in fixed_on_e3) == (
                prime * (prime - 1)
            )
            witnesses += 1
    constrained = {1: 1, 2: 2}.get(long_coordinate, 0)
    assert valid == prime**(6 - constrained)
    assert witnesses == (prime**3 * (prime - 1)**2 if long_coordinate in (None, 0) else 0)
    label = ('elementary' if long_coordinate is None else
             f'order-{prime**2} lift at {("E2", "E3", "E4")[long_coordinate]}')
    print(f'p={prime}, {label}: {valid} flag automorphisms, {witnesses} orbit obstructions')


def check_group_commutators(prime):
    """Check signs with genuine unitriangular group commutators."""
    rank = 6
    identity = tuple(tuple(int(i == j) for j in range(rank)) for i in range(rank))

    def multiply(left, right):
        return tuple(tuple(sum(left[i][k] * right[k][j] for k in range(i, j + 1)) % prime
                           if i <= j else 0 for j in range(rank)) for i in range(rank))

    def inverse(matrix):
        rows = [list(row) for row in identity]
        for i in reversed(range(rank)):
            for j in range(i + 1, rank):
                rows[i][j] = -sum(matrix[i][k] * rows[k][j] for k in range(i + 1, j + 1)) % prime
        return rows

    def commutator(left, right):
        return multiply(multiply(inverse(left), inverse(right)), multiply(left, right))

    def lift(coefficients, higher):
        return tuple(tuple(identity[i][j] + (coefficients[i] if j == i + 1 else
                                             higher(i, j) % prime if j > i + 1 else 0)
                           for j in range(rank)) for i in range(rank))

    for seed in range(prime):
        x = lift((0, 0, 0, 1, 0), lambda i, j: seed * (i + j + 1))
        y = lift((1, 1, 0, 0, 0), lambda i, j: seed * (i * j + 1))
        z = lift((0, 0, 1, 0, 1), lambda i, j: seed * (i + 2 * j + 1))
        u, v = commutator(y, z), commutator(x, z)
        assert (u[1][3], u[3][5], v[1][3], v[3][5]) == (1, 0, 0, 1)
        r, s = commutator(u, y), commutator(u, x)
        assert (r[0][3], r[1][4], s[0][3], s[1][4]) == (prime - 1, 0, 0, 1)
        assert commutator(r, x)[0][4] == prime - 1
    print(f'p={prime}: group commutator coefficient -1 for {prime} lifts')


if __name__ == '__main__':
    print(f'Python {sys.version.split()[0]}')
    for p in (2, 3, 5):
        for position in (None, 0, 1, 2):
            check_characters(p, position)
        check_group_commutators(p)
    print('REDTEAM4_CHECK_OK')
