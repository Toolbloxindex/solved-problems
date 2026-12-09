"""Check the exact integral tensor matrices of CFV, equations (30)–(43)."""
import argparse
from itertools import product

from blocks import interval, shifted_omega, spec_data


class Matrix:
    def __init__(self, rows):
        self.rows = rows
        self.size = len(rows)

    def __eq__(self, other):
        return self.rows == other.rows

    def __add__(self, other):
        rows = []
        for left, right in zip(self.rows, other.rows):
            row = left.copy()
            for j, value in right.items():
                row[j] = row.get(j, 0) + value
            rows.append({j: value for j, value in row.items() if value})
        return Matrix(rows)

    def scale(self, factor, divisor=1):
        rows = []
        for row in self.rows:
            result = {}
            for j, value in row.items():
                quotient, remainder = divmod(factor * value, divisor)
                assert remainder == 0
                if quotient:
                    result[j] = quotient
            rows.append(result)
        return Matrix(rows)

    def __sub__(self, other):
        return self + other.scale(-1)

    def __matmul__(self, other):
        rows = []
        for left in self.rows:
            row = {}
            for k, a in left.items():
                for j, b in other.rows[k].items():
                    row[j] = row.get(j, 0) + a * b
            rows.append({j: value for j, value in row.items() if value})
        return Matrix(rows)

    def is_zero(self):
        return not any(self.rows)


def diag(values):
    return Matrix([{i: value} if value else {} for i, value in enumerate(values)])


def pair(a, b):
    return a @ b + b @ a


def comm(a, b):
    return a @ b - b @ a


def evaluate_roots(matrix, roots, identity):
    value = identity
    for root in sorted(roots):
        value = value @ (matrix - identity.scale(root))
    return value


def check_spectrum(matrix, roots, identity):
    assert evaluate_roots(matrix, roots, identity).is_zero()
    for root in roots:
        assert not evaluate_roots(matrix, roots - {root}, identity).is_zero()


def tensor_generators(n):
    vectors = list(product(range(2 * n + 1), repeat=3))
    index = {v: i for i, v in enumerate(vectors)}
    identity = diag([1] * len(vectors))

    def odd_operator(raising, positions, right_signs):
        rows = [{} for _ in vectors]
        step = -1 if raising else 1
        for col, vector in enumerate(vectors):
            for pos, sign_positions in zip(positions, right_signs):
                power = vector[pos]
                if not 0 <= power + step <= 2 * n:
                    continue
                sign = (-1) ** sum(vector[k] for k in sign_positions)
                coeff = 1
                if raising:
                    coeff = n - (power - 1) // 2 if power % 2 else -(power // 2)
                image = list(vector)
                image[pos] += step
                rows[index[tuple(image)]][col] = coeff * sign
        return Matrix(rows)

    def operators(positions, signs):
        p = odd_operator(True, positions, signs)
        q = odd_operator(False, positions, signs)
        r = diag([(-1) ** sum(v[i] for i in positions) for v in vectors])
        h2 = diag([len(positions) * n - sum(v[i] for i in positions) for v in vectors])
        assert pair(p, q) == h2
        assert comm(h2, p) == p
        assert comm(h2, q) == q.scale(-1)
        assert pair(p, r).is_zero() and pair(q, r).is_zero()
        assert r @ r == identity
        casimir8 = (comm(p, q).scale(2) + identity) @ r
        return p, q, r, h2, casimir8

    total = operators((0, 1, 2), ((1, 2), (2,), ()))
    casimirs8 = (
        operators((0, 1), ((1,), ()))[-1],
        operators((1, 2), ((2,), ()))[-1],
        operators((0, 2), ((1, 2), ()))[-1],
    )
    for site in range(3):
        assert operators((site,), ((),))[-1] == identity.scale(2 * n + 1)
    xyz = [(identity - c).scale(1, 2) for c in casimirs8]
    omega = (identity.scale(2 * n + 1) + total[-1]).scale(2 * n + 1, 2) - identity
    return vectors, identity, total, xyz, omega


def word_rank(generators, identity, target, prime=65537):
    """Lower bound over Q from an exact rank over the prime field."""
    echelon = {}
    queue = [identity]
    while queue:
        matrix = queue.pop()
        row = {i * matrix.size + j: value % prime
               for i, vals in enumerate(matrix.rows) for j, value in vals.items()
               if value % prime}
        while row:
            pivot = min(row)
            value = row[pivot]
            if pivot not in echelon:
                inverse = pow(value, -1, prime)
                echelon[pivot] = {j: v * inverse % prime for j, v in row.items()}
                if len(echelon) == target:
                    return target
                queue.extend(generator @ matrix for generator in generators)
                break
            for j, v in echelon[pivot].items():
                reduced = (row.get(j, 0) - value * v) % prime
                if reduced:
                    row[j] = reduced
                else:
                    row.pop(j, None)
    return len(echelon)


def check_casimir(n, xyz, omega, identity):
    # Check the missing Casimir identity after clearing denominators.
    shift = [a.scale(2) - identity for a in xyz]
    k4 = shift[0] @ shift[0] + shift[1] @ shift[1] + shift[2] @ shift[2]
    q = 2 * n + 1
    t = omega + identity
    formal_target = t - identity.scale(q * q)
    assert (k4 - t.scale(4) + identity).scale(q * q) == (
        formal_target @ formal_target
    ).scale(4)


def run(n, casimir_only=False):
    vectors, identity, total, xyz, omega = tensor_generators(n)
    x, y, z = xyz
    for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
        assert pair(a, b) == a + b + c + omega
        assert comm(a, omega).is_zero()
        for generator in total[:4]:
            assert comm(a, generator).is_zero()
    for generator in total[:4]:
        assert comm(omega, generator).is_zero()

    check_casimir(n, xyz, omega, identity)
    if casimir_only:
        print(f"2j={n} tensor={len(vectors)}x{len(vectors)} BI_residual=0 casimir_residual=0")
        return

    x_roots, w_roots, differences = spec_data(n)
    # Checking each root for X-omega by the leave-one-out products is
    # inexpensive only for the small tensor replay cases.
    check_spectrum(omega, w_roots, identity)
    for a in xyz:
        check_spectrum(a, x_roots, identity)
        check_spectrum(a - omega, differences, identity)

    # Traces of unnormalized central spectral projectors give the
    # dimensions of the actual isotypic subspaces.
    dimension = 0
    for s in range(3 * n + 1):
        root = shifted_omega(n, s) - 1
        projector = evaluate_roots(omega, w_roots - {root}, identity)
        trace = sum(row.get(i, 0) for i, row in enumerate(projector.rows))
        normalization = 1
        for other in w_roots - {root}:
            normalization *= root - other
        multiplicity, remainder = divmod(trace, normalization * (2 * s + 1))
        lo, hi = interval(n, s)
        assert remainder == 0 and multiplicity == hi - lo + 1
        dimension += multiplicity**2
    assert dimension == (n + 1) ** 4 - n**4

    rank = word_rank([x, y, omega], identity, dimension)
    assert rank == dimension
    print(f"2j={n} tensor={len(vectors)}x{len(vectors)} BI_residual=0 "
          f"spectra_sizes={(len(x_roots), len(w_roots), len(differences))} "
          f"centralizer={dimension} rank_mod_65537={rank} casimir_residual=0")
    print(f"M={sorted(differences)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=int)
    parser.add_argument("--casimir-only", action="store_true")
    args = parser.parse_args()
    for n in args.n:
        run(n, args.casimir_only)


if __name__ == "__main__":
    main()
