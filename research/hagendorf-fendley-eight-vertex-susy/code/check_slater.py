"""Cross-check the free-fermion eigenvalues on exact finite-field Slater vectors."""

from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import runpy

transfer = runpy.run_path(str(Path(__file__).with_name("check_finite.py")))["transfer"]


def field(n):
    for p in range(2 * n * 100 + 1, 2 * n * 200 + 1, 2 * n):
        if any(p % u == 0 for u in range(2, isqrt(p) + 1)):
            continue
        t = 4 * pow(3, -1, p) % p
        if pow(t, 2 * n, p) == 1:
            continue
        for g in range(2, p):
            root = pow(g, (p - 1) // (2 * n), p)
            if all(pow(root, j, p) != 1 for j in range(1, 2 * n)):
                return p, root, t
    raise AssertionError(n)


def determinant(matrix, p):
    value = 1
    for j in range(len(matrix)):
        pivot = next((i for i in range(j, len(matrix)) if matrix[i][j] % p), None)
        if pivot is None:
            return 0
        if pivot != j:
            matrix[pivot], matrix[j] = matrix[j], matrix[pivot]
            value = -value
        diagonal = matrix[j][j] % p
        value = value * diagonal % p
        inverse = pow(diagonal, -1, p)
        for i in range(j + 1, len(matrix)):
            factor = matrix[i][j] * inverse % p
            for k in range(j + 1, len(matrix)):
                matrix[i][k] = (matrix[i][k] - factor * matrix[j][k]) % p
    return value % p


def check(n):
    p, root, t = field(n)
    tested = fixed = 0
    for m in range(n + 1):
        epsilon = (-1)**m
        roots = [pow(root, 2 * j + (m % 2 == 0), p) for j in range(n)]
        configs = {
            sum(1 << j for j in occupied): occupied
            for occupied in combinations(range(n), m)
        }
        columns = {word: list(transfer(word, n, (3, 4, 5, 0))) for word in configs}
        for subset in combinations(roots, m):
            if prod(subset) % p != 1:
                continue
            vector = {
                word: determinant([[pow(z, j, p) for z in subset] for j in occupied], p)
                for word, occupied in configs.items()
            }
            assert any(vector.values())
            image = dict.fromkeys(configs, 0)
            for word, amplitude in vector.items():
                for target, entry in columns[word]:
                    image[target] += amplitude * entry
            predicted = (pow(3, n, p) * (1 + epsilon * pow(t, n, p))
                         * prod((1 + t * z) * pow((z - t) % p, -1, p) % p for z in subset)) % p
            assert all((image[word] - predicted * value) % p == 0
                       for word, value in vector.items()), (n, m, subset)
            if set(subset) == {pow(z, -1, p) for z in subset}:
                assert all(vector[int(f"{word:0{n}b}"[::-1], 2)] == value
                           for word, value in vector.items()), (n, m, subset)
                fixed += 1
            tested += 1
    print(f"N={n} prime={p} eigenvectors={tested} reflection_fixed={fixed}")


if __name__ == "__main__":
    for length in (3, 5, 7, 9):
        check(length)
