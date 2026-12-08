"""Exact replay of arXiv:2611.26570v1, with no external dependencies."""

import argparse
import csv
import json
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod
from pathlib import Path
from time import perf_counter


@cache
def fact(n):
    return factorial(n)


@cache
def catalan(n):
    return comb(2 * n, n) // (n + 1)


def sign(n):
    return 1 - 2 * (n % 2)


def x0(a, j):
    return (3 * a**3 * (3*j - 1) + 3 * a**2 * (3*j*j - 8*j + 3)
            + a * (-17*j*j + 19*j - 6) - 2*j * (2*j - 1) * (j - 1))


def x1(a, j):
    return (-12*a**3 - 6*a*a * (4*j - 3) - 2*a * (12*j*j - 10*j - 1)
            - 2 * (3*j + 2) * (2*j - 1) * (j - 1))


@cache
def product_ratio(n, m):
    if n is None:
        return Fraction(1, 4**m)
    return prod((Fraction(n*n - i*i, 4*n*n - i*i) for i in range(1, m + 1)),
                start=Fraction(1))


def terms(a, b, n=None, *, literal=False):
    """Use (5.21)–(5.24), with an option for the printed (5.28) limit."""
    lower = a - 2*b + 2
    yield Fraction(sign(a - 1) * (3*a - 1) * (3*b - 1) * (a - b) * (a + 1)
                   * prod(range(lower, 2*a - b - 1)), 2 * fact(a + b)) * product_ratio(n, a - 1)
    for j in range(1, b):
        coefficient = (Fraction(x1(a, j), 4) if n is None else
                       Fraction(j*x0(a, j) + n*n*x1(a, j), 4*n*n - j*j))
        if not literal:
            coefficient *= Fraction((3*a - 1) * (3*b - 1) * (a - b), 2 * fact(a + b))
            coefficient *= sign(a - 1) * product_ratio(n, a - 1)
        yield Fraction(sign(j + 1) * catalan(a - 1) * j * fact(2*a - b - 2)
                       * fact(a + j - 2) * fact(2*j) * prod(range(lower, a - 2*j)),
                       4 * fact(j + 1) * fact(2*a - j - 2) * fact(j) * (2*j - 1)
                       ) * coefficient * product_ratio(n, j - 1)


@cache
def kernel(a, b, n=None):
    if a < b:
        return -kernel(b, a, n)
    if a == b:
        return Fraction(0)
    return sum(terms(a, b, n), start=Fraction(0))


def p(n, w, c):
    """p(N-1,N-c,N-w) from the factorial ratio preceding eq. (5.5)."""
    if w < c:
        return Fraction(0)
    return Fraction(sign(n - c) * (3*c - 1) * catalan(c - 1)
                    * fact(2*w - c) * fact(w + c - 1),
                    fact(w - c) * fact(2*w + c - 1))


def kernel_original(a, b, n):
    """Uncollapsed equation (5.4) on its finite-sum domain."""
    return sum((p(n, w, a) * p(n, w - 1, b) - p(n, w - 1, a) * p(n, w, b)
                for w in range(max(a, b), n + 1)), start=Fraction(0))


@cache
def weights(r, epsilon):
    if epsilon == 1:
        return [(c, comb(c - 1, 2*r - c + 2)) for c in range(r + 2, 2*r + 3)]
    return [(c, sum(comb(c, i) for i in range(min(c, 2*r - c + 2) + 1)))
            for c in range(1, 2*r + 3)]


@cache
def edge_weight(r, epsilon, n):
    return sum((weight * (Fraction(sign(c) * (3*c - 1) * catalan(c - 1), 2**(2*c - 1))
                          if n is None else sign(n) * p(n, n, c))
                for c, weight in weights(r, epsilon)), start=Fraction(0))


@cache
def entry(r, s, ei, ej, n=None):
    """Lemma 4.3 with (5.27) at infinity or (4.12) at finite N."""
    if (ei, ej) == (0, 1):
        return -entry(s, r, 1, 0, n)
    value = sum((x * y * kernel(a, b, n) for a, x in weights(r, ei)
                 for b, y in weights(s, ej)), start=Fraction(0))
    if (ei, ej) == (0, 0):
        return value + edge_weight(r, 0, n) - edge_weight(s, 0, n) - ((s > r) - (s < r))
    if (ei, ej) == (1, 0):
        return value + edge_weight(r, 1, n) + (r == s)
    return value


def pfaffian(matrix):
    """Exact elimination by two-index Schur complements."""
    work = [row.copy() for row in matrix]
    result = Fraction(1)
    for i in range(0, len(work), 2):
        j = next((j for j in range(i + 1, len(work)) if work[i][j]), None)
        if j is None:
            return Fraction(0)
        if j != i + 1:
            work[i + 1], work[j] = work[j], work[i + 1]
            for row in work:
                row[i + 1], row[j] = row[j], row[i + 1]
            result = -result
        pivot = work[i][i + 1]
        result *= pivot
        for a in range(i + 2, len(work)):
            for b in range(a + 1, len(work)):
                work[a][b] -= (work[i][a]*work[i+1][b] - work[i][b]*work[i+1][a]) / pivot
                work[b][a] = -work[a][b]
    return result


def pfaffian_matchings(matrix):
    """Independent Laplace expansion over pairings, used for small controls."""
    @cache
    def expand(indices):
        if not indices:
            return Fraction(1)
        return sum((sign(j - 1) * matrix[indices[0]][indices[j]]
                    * expand(indices[1:j] + indices[j + 1:]) for j in range(1, len(indices))),
                   start=Fraction(0))
    return expand(tuple(range(len(matrix))))


def matrix(k, n=None):
    indices = [(r, epsilon) for r in range(k) for epsilon in (1, 0)]
    return [[entry(r, s, ei, ej, n) for s, ej in indices] for r, ei in indices]


def valuation(n):
    if n == 0:
        raise ValueError('zero has infinite valuation')
    return (n & -n).bit_length() - 1


def write_csv(path, header, rows):
    with path.open('w', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(header)
        writer.writerows(rows)


def scan(limit, path):
    rows = []
    checkpoints = {}
    start = perf_counter()
    for a in range(2, limit + 1):
        for b in range(1, a):
            h = kernel(a, b)
            scaled = h * 2**(2*a + 2*b - 2)
            odd_den = h.denominator >> valuation(h.denominator)
            slack = valuation(scaled.numerator) - valuation(scaled.denominator) if scaled else 'inf'
            rows.append((a, b, h.numerator, h.denominator, odd_den, slack, str(scaled)))
        if a in {20, 40, 60, limit}:
            finite_slacks = [row[5] for row in rows if row[5] != 'inf']
            checkpoints[a] = {'seconds': perf_counter() - start, 'pairs': len(rows),
                              'failures': sum(row[4] != 1 or (row[5] != 'inf' and row[5] < 0)
                                              for row in rows),
                              'max_odd_den': max(row[4] for row in rows),
                              'min_2adic_slack': min(finite_slacks),
                              'sharp_pairs': sum(slack == 0 for slack in finite_slacks)}
    write_csv(path, ('c1', 'c2', 'numerator', 'denominator', 'odd_denominator', '2adic_slack',
                     'scaled'), rows)
    return checkpoints


def controls(appendix_path):
    examples = {(2, 1): Fraction(-5, 8), (3, 2): Fraction(-1, 4), (4, 2): Fraction(253, 1024)}
    for (a, b), expected in examples.items():
        assert kernel(a, b) == expected, (a, b, kernel(a, b), expected)
    assert sum(terms(3, 2, literal=True)) == Fraction(-383, 12)
    assert sum(terms(4, 2, literal=True)) == Fraction(-125623, 384)
    for n in range(2, 13):
        for a in range(2, n + 1):
            for b in range(1, a):
                assert kernel(a, b, n) == kernel_original(a, b, n), (a, b, n)
    assert tuple(entry(r, s, 1, 1) for r, s in [(0, 1), (0, 2), (1, 2)]) == (
        Fraction(259, 2**10), Fraction(-589, 2**14), Fraction(8035, 2**17))
    seen = set()
    with appendix_path.open(newline='') as stream:
        for row in csv.DictReader(stream):
            args = tuple(int(row[x]) for x in ('r', 's', 'ei', 'ej'))
            expected = Fraction(int(row['numerator']), 2**int(row['denominator_exponent']))
            assert args not in seen and entry(*args) == expected, (args, expected)
            seen.add(args)
    assert len(seen) == 192


def probabilities(path, limit):
    table = [3, 59, 7737, 6803145, 40210542795, 1599678636998003, 428672479245743736177,
             774167330660186496842976913]
    rows = []
    start = perf_counter()
    for k in range(1, limit + 1):
        entries = matrix(k)
        assert all(entries[i][j] == -entries[j][i] for i in range(2*k) for j in range(2*k))
        probability = pfaffian(entries)
        if k <= len(table):
            assert probability == Fraction(table[k - 1], 2**(2*k*k + k)), (k, probability)
        if k <= 5:
            assert probability == pfaffian_matchings(entries), k
        scaled = probability * 2**(2*k*k + k)
        rows.append((k, probability.numerator, probability.denominator,
                     scaled.denominator == 1 and scaled.numerator % 2 == 1))
    write_csv(path, ('k', 'numerator', 'denominator', 'conjecture_1_4'), rows)
    return perf_counter() - start


def boundaries(path):
    rows = []
    start = perf_counter()
    for k in range(2, 9):
        lhs = pfaffian(matrix(k, k))
        rhs = pfaffian(matrix(k - 1, k))
        asm = prod((Fraction(fact(3*j + 1), fact(k + j)) for j in range(k)), start=Fraction(1))
        assert lhs == rhs == 1 / asm, (k, lhs, rhs, asm)
        rows.append((k, str(lhs), str(rhs), int(asm)))
    write_csv(path, ('k', 'R_k(k)', 'R_{k-1}(k)', 'A_k'), rows)
    return perf_counter() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-c1', type=int, default=60)
    parser.add_argument('--max-k', type=int, default=17)
    parser.add_argument('--out', type=Path, default=Path('data'))
    parser.add_argument('--appendix', type=Path, default=Path('data/appendix-a.csv'))
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    checkpoints = scan(args.max_c1, args.out / 'kernel.csv')
    controls(args.appendix)
    prob_seconds = probabilities(args.out / 'probabilities.csv', args.max_k)
    boundary_seconds = boundaries(args.out / 'boundaries.csv')
    print(json.dumps({'kernel': checkpoints, 'finite_kernel_controls': 286,
                      'appendix_a_controls': 192, 'probability_seconds': prob_seconds,
                      'boundary_seconds': boundary_seconds}, indent=2))


if __name__ == '__main__':
    main()
