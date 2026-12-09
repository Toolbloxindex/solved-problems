"""Independent exact entrywise check of the free-fermion transfer reduction."""

from itertools import combinations, product
from math import comb

PRIME = 1009


def matrix_product(left, right):
    return [[sum(x * y for x, y in zip(row, column, strict=True))
             for column in zip(*right, strict=True)] for row in left]


def vertex_matrix(site, weights):
    a, b, c, d = weights
    matrix = [[0] * 8 for _ in range(8)]
    for state in range(8):
        opposite = bool(state & 1) != bool(state & (1 << site))
        matrix[state][state] = b if opposite else a
        matrix[state ^ (1 | (1 << site))][state] = c if opposite else d
    return matrix


def check_local_identity():
    # Each entry of the identity has degree at most four in each variable.
    # A Cartesian grid of five distinct integer values per variable determines it.
    for a, b, c, d in product(range(-2, 3), repeat=4):
        jx = 2 * (a * b + c * d)
        jy = 2 * (a * b - c * d)
        jz = a * a + b * b - c * c - d * d
        local = [[0] * 8 for _ in range(8)]
        for state in range(8):
            zz = (-1) ** ((state >> 1).bit_count())
            local[state][state] = zz * jz
            local[state ^ 6][state] = jx - zz * jy

        diff = b * b - a * a
        anisotropy = c * c - d * d
        derivative = (2 * a * (diff - anisotropy), 2 * b * (diff + anisotropy), 4 * c * diff, 0)
        first = vertex_matrix(1, (a, b, c, d))
        second = vertex_matrix(2, (a, b, c, d))
        vertices = matrix_product(first, second)
        left = matrix_product(local, vertices)
        right = matrix_product(vertices, local)
        term1 = matrix_product(first, vertex_matrix(2, derivative))
        term2 = matrix_product(vertex_matrix(1, derivative), second)
        for i, j in product(range(8), repeat=2):
            assert left[i][j] - right[i][j] == term1[i][j] - term2[i][j], (a, b, c, d, i, j)
    print("Local identity: all 64 entries agree at all 625 integer interpolation points")


def transfer_entry(output, source, weights):
    """Fix both physical bit strings, then contract only the auxiliary strand."""
    t, c = weights
    blocks = {
        (0, 0): (1, 0, 0, t),
        (1, 1): (t, 0, 0, 1),
        (1, 0): (0, c, 0, 0),
        (0, 1): (0, 0, c, 0),
    }
    a, b, d, e = 1, 0, 0, 1
    for physical_out, physical_in in zip(output, source, strict=True):
        u, v, w, x = blocks[physical_out, physical_in]
        a, b, d, e = u * a + v * d, u * b + v * e, w * a + x * d, w * b + x * e
    return (a + e) % PRIME


def determinant(matrix):
    value = 1
    for column in range(len(matrix)):
        pivot = next((i for i in range(column, len(matrix)) if matrix[i][column]), None)
        if pivot is None:
            return 0
        if pivot != column:
            matrix[pivot], matrix[column] = matrix[column], matrix[pivot]
            value = -value
        leading = matrix[column][column]
        value = value * leading % PRIME
        inverse = pow(leading, -1, PRIME)
        for i in range(column + 1, len(matrix)):
            multiple = matrix[i][column] * inverse % PRIME
            for j in range(column + 1, len(matrix)):
                matrix[i][j] = (matrix[i][j] - multiple * matrix[column][j]) % PRIME
    return value % PRIME


def effective_matrix(length, particles, weights):
    """Evaluate tI+c²(L-tI)^(-1) by the finite geometric series for L."""
    t, c = weights
    theta = 1 if particles % 2 else -1
    closure = (theta - pow(t, length, PRIME)) % PRIME
    scale = c * c * pow(closure, -1, PRIME) % PRIME
    kernel = [[0] * length for _ in range(length)]
    for i in range(length):
        kernel[i][i] = t
        for power in range(length):
            target = i + power
            wrap = theta if target >= length else 1
            j = target % length
            kernel[i][j] += scale * wrap * pow(t, length - 1 - power, PRIME)
    return theta * closure % PRIME, [[entry % PRIME for entry in row] for row in kernel]


def check(length, weights):
    checked = 0
    wrapped = 0
    for particles in range(length + 1):
        prefactor, kernel = effective_matrix(length, particles, weights)
        locations = list(combinations(range(length), particles))
        words = [tuple(int(i in loc) for i in range(length)) for loc in locations]
        for rows, output in zip(locations, words, strict=True):
            for columns, source in zip(locations, words, strict=True):
                observed = transfer_entry(output, source, weights)
                matrix = [[kernel[row][column] for column in columns] for row in rows]
                predicted = prefactor * determinant(matrix) % PRIME
                assert predicted == observed, (length, weights, rows, columns, predicted, observed)
                if weights[0] == 0:
                    assert observed == int(output == source[-1:] + source[:-1])
                    if observed and source[-1] and particles % 2 == 0:
                        wrapped += 1
                checked += 1
    assert checked == comb(2 * length, length)
    return checked, wrapped


def main():
    check_local_identity()
    inverse_five = pow(5, -1, PRIME)
    for length in (1, 2, 3, 5, 7, 9):
        t, c = 12 * inverse_five % PRIME, 13 * inverse_five % PRIME
        assert (c * c - t * t) % PRIME == 1
        generic, _ = check(length, (t, c))
        shift, wrapped = check(length, (0, 1))
        print(f"N={length} nonzero-t entries={generic} t=0 entries={shift} even-m occupied wraps={wrapped}")


if __name__ == "__main__":
    main()
