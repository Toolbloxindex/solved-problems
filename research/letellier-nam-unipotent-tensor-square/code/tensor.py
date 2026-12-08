#!/usr/bin/env python3
"""Compute GL_n unipotent square multiplicities by rational canonical types."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, prod
import json
from time import perf_counter


@cache
def partitions(n, largest=None):
    if n == 0:
        return ((),)
    largest = n if largest is None else min(largest, n)
    return tuple((part,) + rest for part in range(largest, 0, -1)
                 for rest in partitions(n - part, part))


def conjugate(shape):
    return tuple(sum(part >= i for part in shape)
                 for i in range(1, max(shape, default=0) + 1))


def joined(a, b):
    return tuple(sorted(a + b, reverse=True))


@cache
def z(shape):
    return prod(size**count * factorial(count)
                for size, count in Counter(shape).items())


@cache
def character(shape, cycle):
    """Murnaghan–Nakayama via moves on the beta numbers."""
    if not cycle:
        return int(not shape)
    beta = tuple(part + len(shape) - i - 1 for i, part in enumerate(shape))
    steps = cycle[0]
    result = 0
    for i, head in enumerate(beta):
        tail = head - steps
        if tail < 0 or tail in beta:
            continue
        moved = sorted(beta[:i] + (tail,) + beta[i+1:], reverse=True)
        smaller = tuple(part - len(shape) + j + 1 for j, part in enumerate(moved)
                        if part > len(shape) - j - 1)
        height = sum(tail < bead < head for bead in beta)
        result += (-1)**height * character(smaller, cycle[1:])
    return result


@cache
def power_in_complete(k):
    result = defaultdict(int, {(k,): k})
    for j in range(1, k):
        for shape, coefficient in power_in_complete(j).items():
            result[joined(shape, (k - j,))] -= coefficient
    return dict(result)


@cache
def powers_in_complete(cycle):
    if not cycle:
        return {(): 1}
    result = defaultdict(int)
    for a, x in power_in_complete(cycle[0]).items():
        for b, y in powers_in_complete(cycle[1:]).items():
            result[joined(a, b)] += x * y
    return dict(result)


@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n - 1, k - 1, q) + q**k * gaussian(n - 1, k, q)


@cache
def submodules(ambient, sub, q):
    outer, inner = conjugate(ambient), conjugate(sub) + (0,)
    if len(inner) - 1 > len(outer) or any(x > y for x, y in zip(inner, outer)):
        return 0
    return prod(q**(following * (outer[i] - current))
                * gaussian(outer[i] - following, current - following, q)
                for i, (current, following) in enumerate(zip(inner, inner[1:])))


@cache
def flags(ambient, steps, q):
    if len(steps) <= 1:
        return 1
    # Forget the last fixed subspace, and count flags inside that subspace.
    return sum(submodules(ambient, sub, q) * flags(sub, steps[:-1], q)
               for sub in partitions(sum(steps[:-1])))


def local_characteristic(degree, shape, q):
    """Coordinates <F,p_rho> for the flag class function of a primary block."""
    size = sum(shape)
    value = {}
    for cycle in partitions(size):
        coordinate = sum(coefficient * flags(shape, steps, q**degree)
                         for steps, coefficient in powers_in_complete(cycle).items())
        if coordinate:
            value[tuple(degree * k for k in cycle)] = coordinate * degree**len(cycle)
    return value


@cache
def combine_cycles(a, b):
    merged = joined(a, b)
    return merged, z(merged) // (z(a) * z(b))


def multiply(a, b):
    result = defaultdict(int)
    for alpha, x in a.items():
        for beta, y in b.items():
            merged, factor = combine_cycles(alpha, beta)
            result[merged] += x * y * factor
    return {shape: value for shape, value in result.items() if value}


def general_linear_order(n, q):
    return prod(q**n - q**j for j in range(n))


def primary_centralizer(degree, shape, q):
    field = q**degree
    column_sizes = conjugate(shape)
    multiplicities = Counter(shape)
    power = sum(h*h for h in column_sizes) - sum(m*(m+1)//2 for m in multiplicities.values())
    return field**power * prod(field**j - 1 for m in multiplicities.values()
                               for j in range(1, m + 1))


def exact_irreducible_counts(n, q):
    # Include only monic irreducibles with nonzero constant term.
    all_counts = [0]
    for d in range(1, n + 1):
        a, b = divmod(q**d - sum(k*all_counts[k] for k in range(1, d) if d % k == 0), d)
        assert b == 0
        all_counts.append(a)
    all_counts[1] -= 1
    return all_counts


def types_at(n, counts, factors, start=0, used=None):
    if n == 0:
        yield ()
        return
    used = Counter() if used is None else used
    for i in range(start, len(factors)):
        weight, degree, _ = factors[i]
        if weight > n:
            break
        if used[degree] < counts[degree]:
            used[degree] += 1
            for rest in types_at(n - weight, counts, factors, i, used):
                yield (i,) + rest
            used[degree] -= 1


def compute(n, q):
    labels = partitions(n)
    num_labels = len(labels)
    order = general_linear_order(n, q)
    counts = exact_irreducible_counts(n, q)
    factors = sorted((d * m, d, shape) for d in range(1, n+1)
                     for m in range(1, n // d + 1) for shape in partitions(m))
    local = [local_characteristic(d, shape, q) for _, d, shape in factors]
    centralizers = [primary_centralizer(d, shape, q) for _, d, shape in factors]
    cycle_weights = {cycle: factorial(n) // z(cycle) for cycle in labels}
    transform = {cycle: tuple(cycle_weights[cycle] * character(shape, cycle)
                              for shape in labels) for cycle in labels}
    squares = [[0] * num_labels for _ in labels]
    inner = [[0] * num_labels for _ in labels]

    @cache
    def characteristic(indices):
        if not indices:
            return {(): 1}
        if len(indices) == 1:
            return local[indices[0]]
        return multiply(characteristic(indices[:-1]), local[indices[-1]])

    covered = 0
    number_types = 0
    for indices in types_at(n, counts, factors):
        number_types += 1
        counts_by_degree = Counter(factors[i][1] for i in indices)
        ways = prod(comb(counts[d], m) * factorial(m) for d, m in counts_by_degree.items())
        ways, rem = divmod(ways, prod(factorial(k) for k in Counter(indices).values()))
        assert rem == 0
        class_size, rem = divmod(order, prod(centralizers[i] for i in indices))
        assert rem == 0
        weight = ways * class_size
        covered += weight
        terms = [(value, transform[cycle]) for cycle, value in characteristic(indices).items()]
        chars = []
        for column in zip(*(row for _, row in terms), strict=True):
            value, rem = divmod(sum(a*b for (a, _), b in zip(terms, column, strict=True)), factorial(n))
            assert rem == 0
            chars.append(value)
        assert chars[0] == 1

        weighted_chars = [(i, u, weight*u) for i, u in enumerate(chars) if u]
        for i, u, wu in weighted_chars:
            wuu = wu*u
            out = squares[i]
            gram = inner[i]
            for j, v, _ in weighted_chars:
                out[j] += wuu * v
                gram[j] += wu * v

    assert covered == order
    assert all(value == order * (i == j) for i, row in enumerate(inner)
               for j, value in enumerate(row))
    for row in squares:
        for i, value in enumerate(row):
            row[i], rem = divmod(value, order)
            assert rem == 0 and row[i] >= 0
    return labels, squares, number_types


def kronecker(a, b, c):
    n = sum(a)
    numerator = sum(factorial(n) // z(cycle) * character(a, cycle)
                    * character(b, cycle) * character(c, cycle)
                    for cycle in partitions(n))
    value, rem = divmod(numerator, factorial(n))
    assert rem == 0
    return value


def digits(value, base):
    terms = []
    while value:
        value, remainder = divmod(value, base)
        terms.append(remainder)
    return terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degrees", type=int, nargs="+")
    parser.add_argument("--polynomial", action="store_true")
    args = parser.parse_args()
    control = kronecker((2, 2), (2, 2), (3, 1))
    assert control == 0
    print(json.dumps({"example_2_13_kronecker": control}), flush=True)
    for n in args.degrees:
        start = perf_counter()
        labels, values, ntypes = compute(n, 2)
        binary_seconds = perf_counter() - start
        maximum = max(map(max, values))
        if n == 3:
            assert values == [[1, 0, 0], [1, 2, 2], [1, 2, 3]]
        if n == 4:
            assert values[labels.index((2, 2))] == [1, 1, 2, 1, 2]
        record = {"n": n, "labels": labels, "q2": values, "types_q2": ntypes,
                  "seconds_q2": round(binary_seconds, 6), "q2_max": maximum}
        if args.polynomial:
            start = perf_counter()
            base = 1 << maximum.bit_length()
            _, packed, ntypes = compute(n, base)
            polys = [[digits(value, base) for value in row] for row in packed]
            for i, row in enumerate(polys):
                for j, poly in enumerate(row):
                    assert sum(coef << k for k, coef in enumerate(poly)) == values[i][j]
                    assert (poly[0] if poly else 0) >= kronecker(labels[i], labels[i], labels[j])
            record.update({"q_base": base, "types_base": ntypes, "polynomial": polys,
                           "seconds_polynomial": round(perf_counter() - start, 6)})
        print(json.dumps(record, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
