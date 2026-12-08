"""Exact Stage 1 computation for Mozgovoy arXiv:2612.06115v1."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import comb, factorial, prod
from pathlib import Path
import json
import time


@cache
def partitions(n, cap=None):
    if n == 0:
        return ((),)
    upper = n if cap is None else min(n, cap)
    return tuple((i,) + tail for i in range(1, upper + 1)
                 for tail in partitions(n - i, i))


@cache
def z(part):
    return prod(i**m * factorial(m) for i, m in Counter(part).items())


@cache
def union(a, b):
    return tuple(sorted(a + b, reverse=True))


@cache
def distinct_slots(part):
    """Expand the monomial summed over injective assignments of labelled slots."""
    if not part:
        return {(): 1}
    first, *rest = part
    terms = defaultdict(int)
    for power, coeff in distinct_slots(tuple(rest)).items():
        terms[union((first,), power)] += coeff
    for j in range(len(rest)):
        merged = rest[:j] + [first + rest[j]] + rest[j + 1:]
        for power, coeff in distinct_slots(tuple(sorted(merged, reverse=True))).items():
            terms[power] -= coeff
    return {power: coeff for power, coeff in terms.items() if coeff}


def laplace_columns(part):
    """Return the diagonal slope and the ordered join/split coefficients."""
    diagonal = sum(comb(i, 2) for i in part)
    join = Counter()
    split = Counter()
    for r, i in enumerate(part):
        rest = part[:r] + part[r + 1:]
        for s in range(r + 1, len(part)):
            j = part[s]
            join[union((i + j,), part[:r] + part[r + 1:s] + part[s + 1:])] += i * j
        for j in range(1, i // 2 + 1):
            split[union((j, i - j), rest)] += i if 2 * j != i else i // 2
    return diagonal, join, split


@cache
def laplace_monomials(n):
    """Convert both the alpha slope and constant of D to the monomial basis."""
    basis = partitions(n)
    # m_lambda = p_lambda divided by the multiset factorial, plus larger terms.
    monomials = {}
    for part in basis:
        divisor = prod(factorial(m) for m in Counter(part).values())
        monomials[part] = {p: Q(c, divisor) for p, c in distinct_slots(part).items()}

    def to_monomial(vector):
        vector = dict(vector)
        result = {}
        for part in basis:
            if not (coeff := vector.pop(part, 0)):
                continue
            result[part] = coeff / monomials[part][part]
            for p, c in monomials[part].items():
                if p != part:
                    vector[p] = vector.get(p, 0) - result[part] * c
        assert not vector
        return result

    columns = {}
    power_columns = {p: laplace_columns(p) for p in basis}
    for part, powers in monomials.items():
        slope, constant = defaultdict(Q), defaultdict(Q)
        for power, coeff in powers.items():
            diag, join, split = power_columns[power]
            slope[power] += diag * coeff
            constant[power] -= diag * coeff
            for key, value in join.items():
                slope[key] += value * coeff
            for key, value in split.items():
                constant[key] += value * coeff
        columns[part] = to_monomial(slope), to_monomial(constant)
    return monomials, columns


def content_sum(shape, alpha):
    return alpha * sum(comb(row, 2) for row in shape) - sum(
        i * row for i, row in enumerate(shape))


def hook_norm(shape, alpha):
    norm = Q(1)
    for i, row in enumerate(shape):
        for j in range(row):
            arm = row - j - 1
            leg = sum(other > j for other in shape[i + 1:])
            norm *= (alpha * arm + leg + 1) * (alpha * (arm + 1) + leg)
    return norm


def jack_table(n, alpha):
    basis = partitions(n)
    monomials, pencil = laplace_monomials(n)
    diagonal = {part: content_sum(part, alpha) for part in basis}
    columns = {}
    for j, part in enumerate(basis):
        slope, constant = pencil[part]
        column = {key: alpha * slope.get(key, 0) + constant.get(key, 0)
                  for key in slope.keys() | constant.keys()}
        assert column.pop(part, 0) == diagonal[part]
        assert all(not column.get(key, 0) for key in basis[j + 1:])
        columns[part] = {key: c for key, c in column.items() if c}
    table = []
    for j, shape in enumerate(basis):
        residual = defaultdict(Q)
        coordinates = {shape: Q(1)}
        for part in reversed(basis[:j + 1]):
            if part != shape:
                if not residual[part]:
                    continue
                coordinates[part] = residual[part] / (diagonal[shape] - diagonal[part])
            for key, c in columns[part].items():
                residual[key] += c * coordinates[part]
        powers = defaultdict(Q)
        for part, coeff in coordinates.items():
            for power, c in monomials[part].items():
                powers[power] += coeff * c
        normalization = powers[(1,) * n]
        row = tuple(powers[p] / normalization for p in basis)
        norm = hook_norm(shape, alpha)
        assert sum(v*v * z(p) * alpha**len(p) for p, v in zip(basis, row)) == norm
        table.append((row, 1 / norm))
    return table


def raw_layer(n, t1, t2):
    alpha = -Q(t1, t2)
    basis = partitions(n)
    table = jack_table(n, alpha)
    coeffs = {}
    for indices in combinations_with_replacement(range(len(basis)), 3):
        triple = tuple(basis[i] for i in indices)
        i, j, k = indices
        value = sum(weight * row[i] * row[j] * row[k] for row, weight in table)
        if value:
            value *= Q(-t2) ** (n - sum(map(len, triple)))
            for key in set(permutations(triple)):
                coeffs[key] = value
    return coeffs


def evaluate(max_n, t1, t2):
    """Take a formal Euler logarithmic derivative, degree by degree."""
    e = -t1 * t2
    raw, euler_log, result, timing = {}, {}, {}, {}
    for n in range(1, max_n + 1):
        start = time.process_time()
        raw[n] = raw_layer(n, t1, t2)
        log = {key: n * val for key, val in raw[n].items()}
        for i in range(1, n):
            for (p, q, r), c in euler_log[i].items():
                for (u, v, w), d in raw[n - i].items():
                    key = (union(p, u), union(q, v), union(r, w))
                    log[key] = log.get(key, 0) - c*d
        euler_log[n] = {key: value for key, value in log.items() if value}
        result[n] = (raw[n], {key: e * value for key, value in euler_log[n].items()})
        timing[n] = time.process_time() - start
    return result, timing


def polynomial_value(terms, b, e):
    return sum(c * b**i * e**j for i, j, c in terms)


@cache
def lagrange_basis(nodes):
    basis = []
    for x in nodes:
        coeffs = [Q(1)]
        for y in nodes:
            if x == y:
                continue
            next_coeffs = [Q(0)] * (len(coeffs) + 1)
            for i, value in enumerate(coeffs):
                next_coeffs[i] -= value*y / (x-y)
                next_coeffs[i + 1] += value / (x-y)
            coeffs = next_coeffs
        basis.append(coeffs)
    return tuple(zip(*basis))


def reconstruct(weight, values, controls):
    if weight < 0:
        assert not any(values) and not any(value for _, _, value in controls)
        return ()
    count = weight // 2 + 1
    nodes = tuple(Q(b+1, b*b) for b in range(1, count+1))
    normalized = [value / Q(b)**weight for b, value in enumerate(values[:count], 1)]
    terms = []
    for j, row in enumerate(lagrange_basis(nodes)):
        coeff = sum(c * v for c, v in zip(row, normalized))
        assert coeff.denominator == 1, (weight, values, coeff)
        if coeff:
            terms.append((weight - 2*j, j, int(coeff)))
    assert all(polynomial_value(terms, b, b+1) == value
               for b, value in enumerate(values, 1))
    assert all(polynomial_value(terms, b, e) == value for b, e, value in controls)
    return tuple(terms)


def divisor_column(part):
    """D after the t1=-alpha*t2 rescaling, in the d basis (cup by d_(2,1...))."""
    diag, join, split = laplace_columns(part)
    column = {}
    if diag:
        column[part] = ((1, 0, diag),)
    for target, scale in join.items():
        ratio = Q(scale * z(target), z(part))
        assert ratio.denominator == 1
        column[target] = ((0, 0, int(ratio)),)
    for target, scale in split.items():
        ratio = Q(scale * z(target), z(part))
        assert ratio.denominator == 1
        column[target] = ((0, 1, int(ratio)),)
    return column


def reconstructed_layer(n, samples, controls):
    basis = partitions(n)
    cups = {}
    connected = {}
    for i, lam in enumerate(basis):
        for mu in basis[i:]:
            for nu in basis:
                key = lam, mu, nu
                factors = z(nu)
                length = len(nu)
                cup_weight = n - len(lam) - len(mu) + length
                samples_c = [factors * (b+1)**length * x[n][0].get(key, Q(0))
                             for b, x in enumerate(samples, 1)]
                controls_c = [(b, e, factors * e**length * x[n][0].get(key, Q(0)))
                              for b, e, x in controls]
                cups[key] = reconstruct(cup_weight, samples_c, controls_c)
    for key in combinations_with_replacement(basis, 3):
        h_weight = n + 2 - sum(map(len, key))
        samples_h = [x[n][1].get(key, Q(0)) for x in samples]
        controls_h = [(b, e, x[n][1].get(key, Q(0))) for b, e, x in controls]
        connected[key] = reconstruct(h_weight, samples_h, controls_h)

    if n >= 2:
        divisor = (2,) + (1,) * (n-2)
        order = {p: i for i, p in enumerate(basis)}
        for part in basis:
            lam, mu = sorted((divisor, part), key=order.get)
            column = divisor_column(part)
            assert all(cups[lam, mu, nu] == column.get(nu, ()) for nu in basis)
    return cups, connected


def checks(tables):
    c = lambda n, lam, mu, nu: tables[n][0][lam, mu, nu]
    controls_c = [
        ((2,), (2,), (2,), ((1,0,1),)), ((2,), (2,), (1,1), ((0,1,1),)),
        ((3,), (3,), (3,), ((2,0,2),(0,1,1))),
        ((3,), (3,), (2,1), ((1,1,2),)), ((3,), (3,), (1,1,1), ((0,2,2),)),
        ((2,1), (2,1), (3,), ((0,0,3),)), ((2,1), (2,1), (2,1), ((1,0,1),)),
        ((2,1), (2,1), (1,1,1), ((0,1,3),)),
        ((4,), (4,), (4,), ((3,0,6),(1,1,7))),
        ((4,), (4,), (2,2), ((2,1,6),(0,2,2))),
        ((2,2), (2,2), (2,2), ((2,0,1),(0,1,2))),
    ]
    controls_h = [
        (((2,), (2,), (2,)), ((1,0,1),)),
        (((2,), (2,), (1,1)), ((0,0,1),)),
        (((3,), (3,), (3,)), ((2,0,2),(0,1,1))),
        (((3,), (3,), (2,1)), ((1,0,3),)),
        (((3,), (2,1), (2,1)), ((0,0,3),)),
        (((4,), (4,), (4,)), ((3,0,6),(1,1,7))),
        (((4,), (4,), (2,2)), ((2,0,3),(0,1,1))),
        (((2,2), (2,2), (2,2)), ((0,0,1),)),
    ]
    for lam, mu, nu, expected in controls_c:
        n = sum(lam)
        if n in tables:
            assert c(n, lam, mu, nu) == expected
    for triple, expected in controls_h:
        n = sum(triple[0])
        if n in tables:
            order = {p: i for i, p in enumerate(partitions(n))}
            key = tuple(sorted(triple, key=order.get))
            assert tables[n][1][key] == expected


def counts(n, cups, connected):
    def census(table, multiplicity, eligible):
        return {
            "unique": len(table),
            "ordered": sum(multiplicity(key) for key in table),
            "nonzero_ordered": sum(multiplicity(key) for key, val in table.items() if val),
            "nonnegative_weight_ordered": sum(multiplicity(key) for key in table if eligible(key)),
            "negative_coefficients_unique": sum(c < 0 for val in table.values() for _, _, c in val),
        }
    return {
        "partitions": len(partitions(n)),
        "cup": census(cups, lambda key: 1 if key[0] == key[1] else 2,
                      lambda key: n >= len(key[0]) + len(key[1]) - len(key[2])),
        "h": census(connected, lambda key: 6 // prod(factorial(m)
                          for m in Counter(key).values()),
                    lambda key: n + 2 >= sum(map(len, key))),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--out", type=Path, default=Path("data"))
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    total = time.monotonic()
    samples = []
    timings = defaultdict(float)
    for b in range(1, args.max_n + 1):
        sample, timing = evaluate(args.max_n, b+1, -1)
        samples.append(sample)
        for n, elapsed in timing.items():
            timings[n] += elapsed
    controls = []
    for t1, t2 in [(1, -1), (5, -2)]:
        sample, timing = evaluate(args.max_n, t1, t2)
        controls.append((t1+t2, -t1*t2, sample))
        for n, elapsed in timing.items():
            timings[n] += elapsed
    tables = {}
    for n in range(1, args.max_n+1):
        start = time.process_time()
        tables[n] = cups, connected = reconstructed_layer(n, samples, controls)
        summary = counts(n, cups, connected)
        timings[n] += time.process_time() - start
        path = args.out / f"n{n}.jsonl"
        with path.open("w") as out:
            json.dump(summary, out, sort_keys=True)
            out.write("\n")
            for family, table in (("cup", cups), ("h", connected)):
                for key, terms in table.items():
                    json.dump([family, key, terms], out, separators=(",", ":"))
                    out.write("\n")
        print(json.dumps({"n": n, "cpu_seconds": round(timings[n], 4), **summary}),
              flush=True)
    checks(tables)
    print(f"Published controls passed. Wall time {time.monotonic() - total:.3f} s.")


if __name__ == "__main__":
    main()
