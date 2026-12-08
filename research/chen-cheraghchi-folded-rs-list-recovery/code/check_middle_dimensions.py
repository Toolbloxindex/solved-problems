"""Replay the dimension-four and -five certificates over small prime fields."""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from math import comb
from random import Random
from time import process_time


def vector_code(vector, prime):
    code = 0
    for coordinate in vector:
        code = prime * code + coordinate
    return code


def encode_space(basis, prime, dimension):
    vectors = [(0,) * dimension]
    for vector in basis:
        vectors = [tuple((a + scalar * b) % prime for a, b in zip(point, vector))
                   for point in vectors for scalar in range(prime)]
    return sum(1 << vector_code(point, prime) for point in vectors)


def canonical_bases(prime, dimension, rank):
    for pivots in combinations(range(dimension), rank):
        entries = [(row, column) for row, pivot in enumerate(pivots)
                   for column in range(pivot + 1, dimension) if column not in pivots]
        for coefficients in product(range(prime), repeat=len(entries)):
            basis = [[int(column == pivot) for column in range(dimension)] for pivot in pivots]
            for (row, column), value in zip(entries, coefficients):
                basis[row][column] = value
            yield basis, pivots


def rank(vectors, prime, dimension):
    pivot_vectors = {}
    for vector in vectors:
        current = list(vector)
        for pivot in range(dimension):
            value = current[pivot]
            if value == 0:
                continue
            if pivot not in pivot_vectors:
                inverse = pow(value, -1, prime)
                pivot_vectors[pivot] = [(inverse * x) % prime for x in current]
                break
            row = pivot_vectors[pivot]
            current = [(a - value * b) % prime for a, b in zip(current, row)]
    return list(pivot_vectors.values())


def capture(labels, points):
    return sum(sorted(Counter(labels[point] for point in points).values(), reverse=True)[:3])


class FieldCheck:
    def __init__(self, prime, dimension):
        self.prime = prime
        self.dimension = dimension
        self.vectors = list(product(range(prime), repeat=dimension))
        self.full = (1 << len(self.vectors)) - 1
        self.affine_basis = [0] + [prime ** i for i in range(dimension)]
        self.space_dimensions = {prime ** d: d for d in range(dimension + 1)}
        self.kernels = []
        self.lines = []
        for d in range(dimension + 1):
            for basis, pivots in canonical_bases(prime, dimension, d):
                space = encode_space(basis, prime, dimension)
                labels = []
                for vector in self.vectors:
                    residual = list(vector)
                    for row, pivot in zip(basis, pivots):
                        value = residual[pivot]
                        residual = [(a - value * b) % prime for a, b in zip(residual, row)]
                    labels.append(vector_code(residual, prime))
                self.kernels.append((space, labels, d))
                if d == 1:
                    self.lines.append((space, labels, basis[0]))
        assert len({space for space, _, _ in self.kernels}) == len(self.kernels)

    def space(self, vectors):
        return encode_space(rank(vectors, self.prime, self.dimension), self.prime, self.dimension)

    def directions(self, points):
        vectors = (tuple((a - b) % self.prime for a, b in zip(self.vectors[point], self.vectors[points[0]]))
                   for point in points[1:])
        return self.space(vectors)

    def intersection_dimension(self, left, right):
        return self.space_dimensions[(left & right).bit_count()]

    def rank_four_weights(self, points):
        certificate = [(4, self.full)]
        for line, labels, vector in self.lines:
            occupancies = Counter(labels[point] for point in points)
            if sum(sorted(occupancies.values(), reverse=True)[:3]) >= 7:
                break
        else:
            return 'uniform', [(6, self.full)]
        if len(occupancies) == 4:
            pair = [label for label, occupancy in occupancies.items() if occupancy >= 3]
            if len(pair) < 2:
                return 'four_no_pair', certificate + [(6, line)]
            direction = self.directions(pair)
            lift = self.space([vector] + [self.vectors[(direction & ~1).bit_length() - 1]])
            return 'four_large_pair', certificate + [(2, lift), (4, line)]
        assert len(occupancies) == 5
        repeated = [label for label, occupancy in occupancies.items() if occupancy >= 2]
        direction = self.directions(repeated)
        if direction == 1:
            return 'five_one_repeated', certificate + [(4, line)]
        lifted = self.space([vector] + [self.vectors[x] for x in range(1, len(self.vectors)) if direction & (1 << x)])
        if direction.bit_count() == self.prime:
            return 'five_collinear_repeated', certificate + [(4, lifted)]
        return 'five_noncollinear_repeated', certificate + [(2, lifted), (2, line)]

    def rank_five_weights(self, points):
        # Removing a point lowers the affine rank exactly when no dependency uses it.
        core = [point for point in points if self.directions([x for x in points if x != point]) == self.full]
        core_space = self.directions(core)
        if len(core) <= 6:
            return f'core_{len(core)}', [(2, self.full), (6, core_space)]
        if len(core) == 7:
            certificate = [(2, self.full), (4, core_space)]
            exceptional = [line for line, labels, _ in self.lines if capture(labels, core) == 7]
            assert len(exceptional) <= 1
            certificate.extend((2, line) for line in exceptional)
            return 'core_7', certificate
        span = self.space([vector for _, labels, vector in self.lines if capture(labels, core) >= 6])
        assert span.bit_count() <= self.prime ** 2
        if len(core) == 8:
            return 'core_8', [(2, self.full), (3, core_space), (1, span)]
        return 'core_9', [(4, self.full), (2, span)]

    def check(self, points):
        if self.dimension == 4:
            label, weights = self.rank_four_weights(points)
        else:
            label, weights = self.rank_five_weights(points)
        cost = sum(w * self.space_dimensions[space.bit_count()] for w, space in weights)
        assert cost <= 24, (points, label, cost)
        for kernel, labels, _ in self.kernels:
            captured = capture(labels, points)
            bound = 6 + sum(w * self.intersection_dimension(space, kernel) for w, space in weights)
            assert 2 * captured <= bound, (points, label, kernel, captured, bound)
        return label


def targeted_configurations(prime, dimension):
    e0, e1, e2, e3 = (prime ** (dimension - 1 - i) for i in range(4))
    if dimension == 4:
        cases = [(2 * e0, e0 + e1, e0 + e2, e0 + e3)]
        if prime >= 5:
            cases.append((2 * e0, 3 * e0, 4 * e0, 2 * e1))
        return cases
    return [(2 * e0, e0 + e1, 2 * e0 + e1)]


def run(prime, dimension, trials, targeted):
    start = process_time()
    field = FieldCheck(prime, dimension)
    free = sorted(set(range(prime ** dimension)) - set(field.affine_basis))
    choose = 8 - dimension
    universe = comb(len(free), choose)
    rng = Random(20261208)
    if targeted:
        configurations = targeted_configurations(prime, dimension)
    elif trials is None:
        configurations = combinations(free, choose)
    else:
        configurations = list(dict.fromkeys(tuple(sorted(rng.sample(free, choose))) for _ in range(trials)))
    counts = Counter(field.check(field.affine_basis + list(extra)) for extra in configurations)
    checked = sum(counts.values())
    print(json.dumps(dict(prime=prime, dimension=dimension, normalized_sets=universe,
                          exhaustive=trials is None and not targeted, targeted=targeted,
                          trials=trials, checked=checked,
                          subspaces=len(field.kernels), inequalities=checked * len(field.kernels),
                          cases=counts, cpu_seconds=round(process_time() - start, 6)), sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prime', type=int, choices=[2, 3, 5])
    parser.add_argument('dimension', type=int, choices=[4, 5])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--trials', type=int)
    mode.add_argument('--targeted', action='store_true')
    args = parser.parse_args()
    if (args.targeted and args.prime == 2) or (args.prime == 5 and (args.dimension != 4 or not args.targeted)):
        parser.error('targeted checks support F3 in dimensions four and five and F5 in dimension four')
    run(args.prime, args.dimension, args.trials, args.targeted)
