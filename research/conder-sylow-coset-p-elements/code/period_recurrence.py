"""Exact characteristic sieve for the seven-frequency trace product.

Uses integer multiplication in the subring of the cyclotomic integers fixed
by the order-six subgroup. A nonconstant candidate in characteristic ell
forces ell to divide the printed residual for some initial string.
"""

import argparse
from collections import Counter
from itertools import product
from math import gcd


def determinant(matrix):
    """Fraction-free elimination, with row swaps when a pivot is zero."""
    matrix = [list(row) for row in matrix]
    sign = previous = 1
    for k in range(len(matrix) - 1):
        pivot_row = next((i for i in range(k, len(matrix)) if matrix[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            matrix[k], matrix[pivot_row] = matrix[pivot_row], matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k + 1, len(matrix)):
            for j in range(k + 1, len(matrix)):
                numerator = pivot * matrix[i][j] - matrix[i][k] * matrix[k][j]
                matrix[i][j], remainder = divmod(numerator, previous)
                assert remainder == 0
            matrix[i][k] = 0
        previous = pivot
    return sign * matrix[-1][-1]


def remove_prime(value, prime):
    while value and value % prime == 0:
        value //= prime
    return value


class PeriodRing:
    def __init__(self, order, prime):
        self.order = order
        self.prime = prime
        r = next(a for a in range(2, order) if (a * a + a + 1) % order == 0)
        self.weights = (1, r, r * r % order)
        signs = {s * a % order for s in (1, -1) for a in self.weights}
        unseen = set(range(1, order))
        self.orbits = []
        while unseen:
            j = min(unseen)
            orbit = sorted({j * a % order for a in signs})
            assert len(orbit) == 6
            self.orbits.append(orbit)
            unseen.difference_update(orbit)
        units = [orbit for orbit in self.orbits if orbit[0] % prime]
        if order == prime:
            # 1 is minus the sum of all nonidentity periods.
            self.basis = units
        else:
            assert (order, prime) == (49, 7)
            # The order-7 period is -1. The seven primitive periods sum to 0.
            self.basis = [[0], *units[:-1]]
        self.table = tuple(
            tuple(self.project(Counter((a + b) % order for a in x for b in y))
                  for y in self.basis)
            for x in self.basis
        )
        self.zero = tuple(0 for _ in self.basis)
        self.one = self.project({0: 1})

    def project(self, coefficients):
        value = lambda i: coefficients.get(i, 0)
        assert all(len({value(a) for a in orbit}) == 1 for orbit in self.orbits)
        if self.order == self.prime:
            return tuple(value(orbit[0]) - value(0) for orbit in self.basis)
        # Orbits are sorted by least member. The unique nonunit orbit may
        # precede or follow the omitted primitive orbit.
        omitted = [orbit for orbit in self.orbits if orbit[0] % self.prime][-1]
        return (value(0) - value(self.prime),
                *(value(orbit[0]) - value(omitted[0]) for orbit in self.basis[1:]))

    def multiplication_matrix(self, x):
        return tuple(tuple(sum(xi * row[j][k] for xi, row in zip(x, self.table))
                           for k in range(len(x))) for j in range(len(x)))

    def norm(self, x):
        return abs(determinant(self.multiplication_matrix(x)))

    def recurrence(self):
        differences = {(a - b) % self.order for a in self.weights for b in self.weights}
        assert len(differences) == 7
        # Ascending coefficients of product (X - zeta^d), prior to projecting.
        coefficients = [Counter({0: 1})]
        for d in sorted(differences):
            updated = [Counter() for _ in range(len(coefficients) + 1)]
            for i, current in enumerate(coefficients):
                updated[i + 1].update(current)
                updated[i].subtract({(k + d) % self.order: v for k, v in current.items()})
            coefficients = updated
        assert self.project(coefficients[-1]) == self.one
        transitions = [self.multiplication_matrix(self.project(c)) for c in coefficients[:-1]]
        allowed = [self.project(Counter([0, 0, 0, *((d * orbit[0]) % self.order
                                                       for d in differences if d)]))
                   for orbit in self.orbits]
        return transitions, allowed


def sieve(order):
    prime = order
    ring = PeriodRing(order, prime)
    transitions, allowed = ring.recurrence()
    count = len(allowed)
    assert count <= (order - 1) // 6
    n = len(ring.basis)
    start = [i for i in range(count) if ring.orbits[i][0] in (1, prime)]
    zero_norms = [ring.norm(value) for value in allowed]
    print(f'order={order} weights={ring.weights} period-value norms={zero_norms}', flush=True)
    ignored = (prime,)
    print(f'primes removed from residuals={ignored}', flush=True)
    initial_count = 0
    passes = Counter()
    survivors = Counter()
    for first in start:
        for tail in product(range(count), repeat=6):
            if tail == (first,) * 6:
                continue
            initial_count += 1
            sequence = [allowed[i] for i in (first, *tail)]
            residual = 0
            for i in range(7, order):
                window = sequence[-7:]
                value = tuple(-sum(row[k] * x for matrix, v in zip(transitions, window)
                                   for row, x in zip(matrix, v)) for k in range(n))
                sequence.append(value)
                if value in allowed:
                    continue
                constraint = 1
                for target in allowed:
                    if residual:
                        # Multiplication matrices can be reduced modulo any
                        # current residual, since their determinants are norms.
                        delta = tuple((a - b) % residual for a, b in zip(value, target))
                    else:
                        delta = tuple(a - b for a, b in zip(value, target))
                    constraint *= ring.norm(delta)
                    if residual:
                        constraint %= residual
                residual = gcd(residual, constraint)
                for excluded in ignored:
                    residual = remove_prime(residual, excluded)
                if residual == 1:
                    passes[i] += 1
                    break
            else:
                survivors[residual] += 1
    assert sum(passes.values()) + sum(survivors.values()) == initial_count
    print(f'nonconstant initial strings={initial_count} eliminated by position={sorted(passes.items())}',
          flush=True)
    print(f'residuals and frequencies={sorted(survivors.items())}', flush=True)


def affine_square_sieve():
    """Use a single block of order-seven samples and its affine symmetries."""
    ring = PeriodRing(49, 7)
    weights = {(a - b) % 49 for a in ring.weights for b in ring.weights}
    assert {d % 7 for d in weights} == set(range(7))
    differences = weights - {0}

    def value(j, constant):
        return ring.project(Counter([0] * constant + [(j*d) % 49 for d in differences]))

    values = [value(pow(8, i, 49), 3) for i in range(7)] + [value(7, 3)]
    assert len(set(values)) == 8
    seven_values = [tuple(7 * c for c in row) for row in values]
    ignored = (2, 7, 79)
    print(f'order=49 weights={ring.weights} period-value norms={[ring.norm(v) for v in values]}',
          flush=True)
    print(f'primes removed from residuals={ignored}', flush=True)

    # Orthogonal inversion on the subgroup of order seven, scaled by seven.
    positions = [i for i in range(49) if i % 7]
    transitions = []
    for i in positions:
        matrices = [ring.multiplication_matrix(value(i - 7*a, 1)) for a in range(7)]
        transitions.append([
            [tuple(sum(x * row[k] for row, x in zip(matrix, v)) for k in range(7))
             for v in values]
            for matrix in matrices
        ])

    def normalize(string):
        first = next(v for v in string if v != 7)
        return tuple(v if v == 7 else (v - first) % 7 for v in string)

    permutations = [tuple((a*i+b) % 7 for i in range(7))
                    for a in range(1, 7) for b in range(7)]
    visited = set()
    tested = 0
    passes = Counter()
    survivors = Counter()
    for string in product(range(8), repeat=7):
        if len(set(string)) == 1 or next(v for v in string if v != 7) != 0:
            continue
        if string in visited:
            continue
        visited.update(normalize(tuple(string[i] for i in permutation))
                       for permutation in permutations)
        tested += 1
        residual = 0
        for i, matrices in zip(positions, transitions):
            value_i = tuple(map(sum, zip(*(matrix[v] for matrix, v in zip(matrices, string)))))
            if value_i in seven_values:
                continue
            constraint = 1
            for target in seven_values:
                delta = tuple(a - b for a, b in zip(value_i, target))
                constraint *= ring.norm(delta)
                if residual:
                    constraint %= residual
            residual = gcd(residual, constraint)
            for prime in ignored:
                residual = remove_prime(residual, prime)
            if residual == 1:
                passes[i] += 1
                break
        else:
            survivors[residual] += 1
    assert len(visited) == (8**7 - 8) // 7
    assert sum(passes.values()) + sum(survivors.values()) == tested
    print(f'normalized nonconstant strings={len(visited)} affine representatives={tested}', flush=True)
    print(f'eliminated by position={sorted(passes.items())}', flush=True)
    print(f'residuals and frequencies={sorted(survivors.items())}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('orders', choices=[19, 31, 37], type=int, nargs='*')
    parser.add_argument('--affine49', action='store_true')
    arguments = parser.parse_args()
    if not arguments.orders and not arguments.affine49:
        parser.error('specify an order or --affine49')
    if arguments.affine49:
        affine_square_sieve()
    for order in arguments.orders:
        sieve(order)
