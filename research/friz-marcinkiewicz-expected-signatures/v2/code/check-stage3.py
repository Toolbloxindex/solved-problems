"""Exact finite controls for the group scales and the second-moment trace identity."""

from itertools import permutations


def partitions(total, least=1):
    if total == 0:
        yield ()
    for first in range(least, total + 1):
        for tail in partitions(total - first, first):
            yield (first, *tail)


def valuation_controls():
    checked = 0
    for degree in range(1, 13):
        constant = degree**2 + 1
        signatures = []
        for total in range(1, degree + 1):
            for weights in partitions(total):
                exponents = []
                for weight in weights:
                    choices = [constant - site**2 + 2 * site * weight
                               for site in range(1, degree + 1)]
                    assert choices.index(max(choices)) == weight - 1
                    assert choices.count(max(choices)) == 1
                    exponents.append(max(choices))
                signatures.append((len(weights), sum(weight**2 for weight in weights),
                                   sum(exponents)))
                checked += 1
        ordered = sorted(signatures)
        assert [item[2] for item in ordered] == sorted(item[2] for item in ordered)
        for earlier, later in zip(ordered, ordered[1:]):
            assert (earlier[:2] == later[:2]) == (earlier[2] == later[2])
    print(f"unique maximizing groups and PBW order: {checked} finite partition checks")


def matrix_controls(prime):
    root = next(value for value in range(prime) if value**2 % prime == prime - 1)
    identity = ((1, 0), (0, 1))

    def add(left, right):
        return tuple(tuple((a + b) % prime for a, b in zip(row, other))
                     for row, other in zip(left, right))

    def scale(matrix, scalar):
        return tuple(tuple(scalar * entry % prime for entry in row) for row in matrix)

    def multiply(left, right):
        return tuple(tuple(sum(a * b for a, b in zip(row, col)) % prime
                           for col in zip(*right)) for row in left)

    def bracket(left, right):
        return add(multiply(left, right), scale(multiply(right, left), -1))

    def kronecker(*matrices):
        result = ((1,),)
        for matrix in matrices:
            result = tuple(tuple(a * b % prime for a in row for b in small_row)
                           for row in result for small_row in matrix)
        return result

    def trace(matrix):
        return sum(row[index] for index, row in enumerate(matrix)) % prime

    def product_of(matrices):
        result = kronecker(identity, identity, identity)
        for matrix in matrices:
            result = multiply(result, matrix)
        return result

    def insert(matrix, group):
        return kronecker(*(matrix if index == group else identity for index in range(3)))

    def evaluate(sign, grouped):
        imaginary = root * sign
        unit = (3 + 4 * imaginary) * pow(5, -1, prime) % prime
        common = pow(unit, 6, prime)
        local_x = ((0, 1), (-1, 0))
        local_y = ((imaginary, 0), (0, -imaginary))
        if grouped:
            phases = [pow(unit, 6 // degree, prime) for degree in (1, 2, 3)]
            xs = [scale(insert(local_x, group), phases[group]) for group in range(3)]
            ys = [scale(insert(local_y, group), phases[group]) for group in range(3)]
            x = add(add(xs[0], xs[1]), xs[2])
            y = add(add(ys[0], ys[1]), ys[2])
            return x, bracket(x, y), bracket(x, bracket(x, y))
        lie_values = (local_x, bracket(local_x, local_y),
                      bracket(local_x, bracket(local_x, local_y)))
        leading = tuple(scale(insert(value, group), common)
                        for group, value in enumerate(lie_values))
        hermitian = tuple(scale(insert(value, group), pow(imaginary, -1, prime))
                          for group, value in enumerate(lie_values))
        return leading, hermitian, imaginary * common % prime

    actual = evaluate(1, True)
    leading, hermitian, coefficient = evaluate(1, False)
    conjugate, _, conjugate_coefficient = evaluate(-1, False)
    for index in range(3):
        copied = tuple(tuple(0 for _ in range(8)) for _ in range(8))
        for delta in range(3):
            if delta == index:
                copied = add(copied, leading[index])
                continue
            # Compare the other two site contributions by extracting their local entries.
            entries = tuple(tuple(actual[index][row << (2 - delta)][col << (2 - delta)]
                                  for col in range(2)) for row in range(2))
            # The diagonal receives constants from the other sites. Subtract their traces.
            average = trace(entries) * pow(2, -1, prime) % prime
            copied = add(copied, insert(add(entries, scale(identity, -average)), delta))
        assert copied == actual[index]

    adjoints = tuple(tuple(zip(*matrix)) for matrix in conjugate)
    assert tuple(add(left, right) for left, right in zip(leading, adjoints)) == tuple(
        scale(matrix, coefficient + conjugate_coefficient) for matrix in hermitian)
    probe = tuple(tuple((row + 1) * (col + 1) for col in range(8)) for row in range(8))
    for word in permutations((0, 1, 2)):
        applied = probe
        for index in reversed(word):
            applied = add(multiply(leading[index], applied), multiply(applied, adjoints[index]))
        expected = trace(multiply(probe, product_of(hermitian[index] for index in word)))
        assert trace(applied) == expected * pow(coefficient + conjugate_coefficient, 3, prime) % prime
    print(f"Lie-site decomposition, adjoints and exact left/right traces modulo {prime}: passed")


if __name__ == "__main__":
    valuation_controls()
    for modulus in (101, 109):
        matrix_controls(modulus)
