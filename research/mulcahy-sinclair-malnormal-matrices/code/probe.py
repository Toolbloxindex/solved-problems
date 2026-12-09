#!/usr/bin/env python3
"""Seeded finite-n checks for the commutator Laplacian, using NumPy only."""

import argparse
import csv
import functools
import os
import tempfile
import time
from pathlib import Path

import numpy as np


def haar(rng, n, complex_entries):
    g = rng.standard_normal((n, n))
    if complex_entries:
        g = g + 1j * rng.standard_normal((n, n))
    q, r = np.linalg.qr(g)
    diagonal = np.diag(r)
    return q * (diagonal / np.abs(diagonal))


def commutator(a, b):
    return a @ b - b @ a


@functools.lru_cache(maxsize=None)
def basis(n, full):
    vectors = []
    for k in range(1, n):
        item = np.zeros((n, n))
        index = np.arange(k)
        item[index, index] = 1
        item[k, k] = -k
        vectors.append(item / np.sqrt(k * (k + 1)))
    for i in range(n):
        for j in range(i):
            item = np.zeros((n, n))
            item[i, j] = item[j, i] = 1 / np.sqrt(2)
            vectors.append(item)
            if full:
                item = np.zeros((n, n), dtype=complex)
                item[i, j], item[j, i] = 1j / np.sqrt(2), -1j / np.sqrt(2)
                vectors.append(item)
    return np.array(vectors)


def dense(a, c, full):
    n = len(a)
    vectors = basis(n, full)
    left = commutator(a, vectors).reshape(len(vectors), n * n)
    right = commutator(c, vectors).reshape(len(vectors), n * n)
    gram = (left.conj() @ left.T + right.conj() @ right.T).real / 4
    return np.sqrt(max(0, np.linalg.eigvalsh(gram)[0]))


def direct_svd(j, full):
    columns = commutator(j, basis(len(j), full)).reshape(len(basis(len(j), full)), -1).T
    # The input coefficients in a Hermitian basis are real.
    return np.linalg.svd(np.vstack((columns.real, columns.imag)), compute_uv=False)[-1]


def traceless(b):
    b = b.copy()
    b.flat[:: len(b) + 1] -= np.trace(b) / len(b)
    return b


def lanczos(a, c, start, full, tol=1e-10):
    """Use explicit trace-zero coordinates and report a direct Ritz residual."""
    n = len(a)
    diagonal_indices = np.arange(n) * (n + 1)
    rows, cols = np.triu_indices(n, 1)
    reflector = np.full(n, 1 / np.sqrt(n))
    reflector[-1] -= 1
    reflector /= np.linalg.norm(reflector)

    def reflect(diagonal):
        return diagonal - 2 * reflector * np.dot(reflector, diagonal)

    def encode(matrix):
        diagonal = reflect(matrix.diagonal())[:-1]
        if full:
            entries = matrix.ravel().copy()
            entries[diagonal_indices[:-1]] = diagonal
            return entries[:-1]
        symmetric = (matrix[rows, cols] + matrix[cols, rows]) / np.sqrt(2)
        return np.concatenate((diagonal, symmetric)).real

    def decode(vector):
        if full:
            matrix = np.append(vector, 0).reshape(n, n)
            matrix.flat[:: n + 1] = reflect(matrix.diagonal())
            return matrix
        matrix = np.diag(reflect(np.append(vector[: n - 1], 0)))
        matrix[rows, cols] = matrix[cols, rows] = vector[n - 1 :] / np.sqrt(2)
        return matrix

    def apply(vector):
        b = decode(vector)
        return encode((commutator(a, commutator(a, b)) + commutator(c, commutator(c, b))) / 4)

    return lanczos_operator(apply, encode(start), tol)


def lanczos_operator(apply, q, tol=1e-10):
    q = q / np.linalg.norm(q)
    limit = min(640, len(q))
    frame = np.empty((len(q), limit), dtype=q.dtype, order="F")
    conjugate = np.empty_like(frame) if np.iscomplexobj(q) else frame
    diagonal = np.empty(limit)
    off_diagonal = np.empty(limit)

    for k in range(limit):
        frame[:, k] = q
        conjugate[:, k] = q.conj()
        block = frame[:, : k + 1]
        adjoint = conjugate[:, : k + 1].T
        w = apply(q)
        diagonal[k] = np.vdot(q, w).real
        for _ in range(2):
            w -= block @ (adjoint @ w)
        beta = np.linalg.norm(w)
        off_diagonal[k] = beta
        if (k + 1) % 16 == 0 or k + 1 == limit or beta < 1e-13:
            tridiagonal = np.diag(diagonal[: k + 1])
            tridiagonal += np.diag(off_diagonal[:k], 1) + np.diag(off_diagonal[:k], -1)
            eigenvalues, eigenvectors = np.linalg.eigh(tridiagonal)
            ritz = block @ eigenvectors[:, 0]
            residual = np.linalg.norm(apply(ritz) - eigenvalues[0] * ritz)
            if residual <= tol or k + 1 == limit or beta < 1e-13:
                return np.sqrt(max(0, eigenvalues[0])), residual, k + 1
        q = w / beta
    raise AssertionError("Lanczos reached no stopping criterion")


def memory_admission():
    # The scheduler was active for this run. Recheck on each sample.
    while True:
        with open('/proc/meminfo') as stream:
            available_kib = next(int(line.split()[1]) for line in stream if line.startswith('MemAvailable:'))
        if available_kib >= 6 * 1024**2:
            return
        time.sleep(2)


def sample(n, ensemble, index):
    is_unitary = ensemble == 'U'
    rng = np.random.default_rng(np.random.SeedSequence([41215821, n, int(is_unitary), index]))
    u = haar(rng, n, is_unitary)
    v = haar(rng, n, is_unitary)
    a = (u + u.conj().T) / 2
    c = (v - v.conj().T) / (2j)
    j = (a + 1j * c) / 2
    b = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
    b = traceless((b + b.conj().T) / 2)
    b /= np.linalg.norm(b)
    eq_error = abs(4 * np.linalg.norm(commutator(j, b))**2
                   - np.linalg.norm(commutator(a, b))**2 - np.linalg.norm(commutator(c, b))**2)
    if is_unitary:
        start = b
    else:
        start = b.real.astype(complex)
    now = time.perf_counter()
    if n <= 6:
        value = dense(a, c, is_unitary)
        elapsed = time.perf_counter() - now
        full_orthogonal = dense(a, c, True) if not is_unitary else ''
        svd_error = abs(value - direct_svd(j, is_unitary)) if index < 64 else ''
        if index < 64:
            estimate, residual, iterations = lanczos(a, c, start, is_unitary)
            lanczos_error = abs(value - estimate)
        else:
            residual, iterations, lanczos_error = '', '', ''
    else:
        value, residual, iterations = lanczos(a, c, start, is_unitary)
        elapsed = time.perf_counter() - now
        full_orthogonal, svd_error, lanczos_error = '', '', ''
        if n == 12 and index < 8:
            lanczos_error = abs(value - dense(a, c, is_unitary))
    return [ensemble, n, index, value, eq_error, elapsed, residual, iterations,
            full_orthogonal, svd_error, lanczos_error]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--small', type=int, default=10000, help='samples per small size and ensemble')
    parser.add_argument('--large', type=int, default=20, help='samples per large size and ensemble')
    parser.add_argument('--output', type=Path, default=Path('data/samples.csv'))
    args = parser.parse_args()
    with tempfile.NamedTemporaryFile(mode='w', newline='', dir=args.output.parent,
                                     prefix=f'.{args.output.name}.', delete=False) as stream:
        working_path = Path(stream.name)
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['ensemble', 'n', 'index', 'mal', 'eq30_error', 'solver_s', 'residual',
                         'iterations', 'full_orthogonal_mal', 'svd_error', 'lanczos_error'])
        for n in (4, 6, 12, 24, 40, 60):
            for ensemble in ('O', 'U'):
                for index in range(args.small if n <= 6 else args.large):
                    memory_admission()
                    writer.writerow(sample(n, ensemble, index))
                stream.flush()
                os.fsync(stream.fileno())
                print(f'completed {ensemble}({n})', flush=True)
    working_path.replace(args.output)


if __name__ == '__main__':
    main()
