"""Exact ordinary cup-pairing check on the normalized bar complex over F_2."""

import json
from functools import cache
from itertools import product


def bits(vector):
    while vector:
        bit = vector & -vector
        yield bit.bit_length() - 1
        vector ^= bit


class Basis:
    def __init__(self):
        self.pivots = {}

    def reduce(self, value, coordinates=0):
        pending = value
        while pending:
            index = pending.bit_length() - 1
            pivot = self.pivots.get(index)
            if pivot is None:
                pending ^= 1 << index
                continue
            vector, label = pivot
            pending ^= vector
            value ^= vector
            coordinates ^= label
        return value, coordinates

    def add(self, value, coordinates=0):
        value, coordinates = self.reduce(value, coordinates)
        if value:
            self.pivots[value.bit_length() - 1] = (value, coordinates)
        return value, coordinates


def kernel(columns):
    images = Basis()
    for i, column in enumerate(columns):
        value, coordinates = images.add(column, 1 << i)
        if not value:
            yield coordinates


def klein_four_modules():
    # Omega^2(k) is the kernel of (g_1 - 1, g_2 - 1) on two regular copies.
    vectors = list(kernel([(1 << g) ^ (1 << (g ^ a))
                           for a in (1, 2) for g in range(4)]))
    coordinates = Basis()
    for i, vector in enumerate(vectors):
        assert coordinates.add(vector, 1 << i)[0]
    actions = []
    for g in range(4):
        columns = []
        for vector in vectors:
            translated = sum(1 << (i ^ g) for i in bits(vector))
            rem, column = coordinates.reduce(translated)
            assert rem == 0
            columns.append(column)
        actions.append(tuple(columns))
    # All group elements equal their inverses, so the contragredient is transpose.
    dual = [tuple(sum(((column >> i) & 1) << j for j, column in enumerate(action))
                  for i in range(len(vectors))) for action in actions]
    return tuple(dual), tuple(actions)


@cache
def bar_tuples(degree):
    return tuple(product(range(1, 4), repeat=degree))


@cache
def differential(actions, degree):
    dimension = len(actions[0])
    columns = [0] * (len(bar_tuples(degree)) * dimension)
    indices = {t: i * dimension for i, t in enumerate(bar_tuples(degree))}
    for row, t in enumerate(bar_tuples(degree + 1)):
        target = row * dimension
        first = indices[t[1:]]
        for i, value in enumerate(actions[t[0]]):
            columns[first + i] ^= value << target
        faces = [t[:-1]]
        for i in range(degree):
            combined = t[i] ^ t[i + 1]
            if combined:
                faces.append(t[:i] + (combined,) + t[i + 2:])
        for face in faces:
            start = indices[face]
            for i in range(dimension):
                columns[start + i] ^= 1 << (target + i)
    return columns


def evaluate_linear(columns, vector):
    result = 0
    for index in bits(vector):
        result ^= columns[index]
    return result


@cache
def cohomology(actions, degree):
    current = differential(actions, degree)
    boundaries = Basis()
    for column in differential(actions, degree - 1):
        assert evaluate_linear(current, column) == 0
        boundaries.add(column)
    cohomology_basis = Basis()
    representatives = []
    for v in kernel(current):
        representative = boundaries.reduce(v)[0]
        if cohomology_basis.add(representative, 1 << len(representatives))[0]:
            representatives.append(representative)
    return representatives, boundaries, cohomology_basis


def cup(left, right, d, n, right_actions):
    dimension = len(right_actions[0])
    mask = (1 << dimension) - 1
    result = 0
    tail_count = len(bar_tuples(n))
    for i, prefix in enumerate(bar_tuples(d)):
        g = 0
        for element in prefix:
            g ^= element
        left_value = (left >> (i * dimension)) & mask
        for j in range(tail_count):
            right_value = (right >> (j * dimension)) & mask
            translated = evaluate_linear(right_actions[g], right_value)
            result |= ((left_value & translated).bit_count() % 2) << (i * tail_count + j)
    return result


def run():
    module, dual = klein_four_modules()
    assert len(module[0]) == 5
    trivial = ((1,),) * 4
    rows = []
    for d in (1, 2):
        left = cohomology(module, d)[0]
        assert len(left) == d + 3
        for n in (1, 2, 3):
            right = cohomology(dual, n)[0]
            target, boundaries, target_basis = cohomology(trivial, d + n)
            assert len(target) == d + n + 1
            joint_images = Basis()
            for r in right:
                joint = 0
                for i, l in enumerate(left):
                    pairing = cup(l, r, d, n, dual)
                    assert evaluate_linear(differential(trivial, d + n), pairing) == 0
                    rem, coordinates = target_basis.reduce(boundaries.reduce(pairing)[0])
                    assert rem == 0
                    joint |= coordinates << (len(target) * i)
                joint_images.add(joint)
            rank = len(joint_images.pivots)
            assert len(right) == max(1, n - 1)
            assert rank == (0 if n == 1 else len(right))
            rows.append({"left_degree": d, "right_degree": n,
                         "right_dimension": len(right), "joint_rank": rank})
    print(json.dumps({"coefficient_dimension": 5, "pairings": rows}, indent=2))


if __name__ == "__main__":
    run()
