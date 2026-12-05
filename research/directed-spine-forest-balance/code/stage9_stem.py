#!/usr/bin/env python3
"""Exact conditional comparisons and separating certificates for short stems."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, prod

from exact import count
from stage2_audit import closure


def comparison_polynomials(incoming, outgoing):
    """Return integral numerators at ranks 0 through n+1, in ascending powers."""
    n = len(incoming)
    options = [(0, 1) if flag else (0,) for flag in outgoing]
    coefficients = [[Fraction(0)] * (1 + sum(outgoing)) for _ in range(n + 2)]
    for selected in product(*options):
        degree = sum(selected)
        prefix = []
        exponent_sum = 0
        for a, b in zip(incoming, selected, strict=True):
            exponent_sum += 1 + a + b
            prefix.append(exponent_sum)
        sign = (-1) ** degree
        for rank in range(1, n + 2):
            denominator = prod(value + (i >= rank) for i, value in enumerate(prefix, 1))
            coefficients[rank][degree] += Fraction(sign, denominator)
    return coefficients


def nested_integral(incoming, outgoing, rank):
    """Independently integrate each variable up to the following rank."""
    polynomial = {(0, 0): Fraction(1)}
    for index, (a, b) in enumerate(zip(incoming, outgoing, strict=True), 1):
        integrated = defaultdict(Fraction)
        for (degree, power), coefficient in polynomial.items():
            exponent = power + a + 1 + (index == rank)
            integrated[degree, exponent] += coefficient / exponent
            if b:
                integrated[degree + 1, exponent + 1] -= coefficient / (exponent + 1)
        polynomial = integrated
    result = [Fraction(0)] * (1 + sum(outgoing))
    for (degree, _), coefficient in polynomial.items():
        result[degree] += coefficient
    return result


def bernstein(polynomial):
    degree = len(polynomial) - 1
    return [
        sum(Fraction(comb(k, j), comb(degree, j)) * polynomial[j] for j in range(k + 1))
        for k in range(degree + 1)
    ]


def separator(left, right, total):
    """Choose lambda >= 0 with (2-lambda)D-3R+3lambda L positive inside."""
    intercept = bernstein([2 * d - 3 * r for d, r in zip(total, right, strict=True)])
    slope = bernstein([3 * l - d for l, d in zip(left, total, strict=True)])
    if min(slope) >= 0 and max(slope) > 0:
        return Fraction(1), Fraction(0)
    lower = Fraction(0)
    upper = None
    for a, b in zip(intercept, slope, strict=True):
        if b > 0:
            lower = max(lower, -a / b)
        elif b < 0:
            upper = -a / b if upper is None else min(upper, -a / b)
        elif a < 0:
            return None
    if upper is not None and lower > upper:
        return None
    multiplier = lower if upper == lower else lower + 1 if upper is None else (lower + upper) / 2
    certificate = [a + multiplier * b for a, b in zip(intercept, slope, strict=True)]
    assert min(certificate) >= 0
    return (multiplier, Fraction(1)) if max(certificate) > 0 else None


def short_stems():
    print('stem_length,patterns,separators,nested_integral_checks')
    for n in range(1, 6):
        patterns = checks = 0
        for outgoing in product((0, 1), repeat=n):
            if not any(outgoing):
                continue
            for incoming in product((0, 1), repeat=n):
                if incoming == (0, 1):
                    # The two predecessors of the second rank are handled directly.
                    continue
                patterns += 1
                polynomials = comparison_polynomials(incoming, outgoing)
                for rank in range(1, n + 2):
                    assert polynomials[rank] == nested_integral(incoming, outgoing, rank)
                for j, (left, right) in enumerate(zip(polynomials, polynomials[1:])):
                    weights = separator(left, right, polynomials[-1])
                    assert weights is not None, (incoming, outgoing, j)
                    alpha, beta = weights
                    # Recompute the certificate from independent moment polynomials.
                    earlier = nested_integral(incoming, outgoing, j) if j else left
                    later = nested_integral(incoming, outgoing, j + 1)
                    total = nested_integral(incoming, outgoing, n + 1)
                    coefficients = bernstein([
                        alpha * (3 * l - d) + beta * (2 * d - 3 * r)
                        for l, r, d in zip(earlier, later, total, strict=True)
                    ])
                    assert min(alpha, beta, *coefficients) >= 0 and max(coefficients) > 0
                    checks += 1
        assert patterns == 4 ** n - 2 ** n - (3 if n == 2 else 0)
        assert checks == patterns * (n + 1)
        print(n, patterns, checks, checks, sep=',')


def stem_graph(incoming, outgoing):
    n = len(incoming)
    join, competing_leaf = n, n + 1
    edges = [(i, i + 1) for i in range(n)] + [(competing_leaf, join)]
    leaf = n + 2
    inward_labels, outward_labels = {}, {}
    for i, (a, b) in enumerate(zip(incoming, outgoing, strict=True)):
        if a:
            inward_labels[i] = leaf
            edges.append((leaf, i))
            leaf += 1
        if b:
            outward_labels[i] = leaf
            edges.append((i, leaf))
            leaf += 1
    return leaf, edges, inward_labels, outward_labels


def moment_count(polynomial, base, exterior_ranks, order):
    """Integrate the fixed-join count with the exterior rank density."""
    exterior_size = len(exterior_ranks) - 1
    value = sum(
        coefficient * rank_count
        * Fraction(factorial(base + degree + k),
                   factorial(k) * factorial(base + degree + exterior_size + 1))
        for degree, coefficient in enumerate(polynomial)
        for k, rank_count in enumerate(exterior_ranks)
    ) * factorial(order)
    assert value.denominator == 1
    return value.numerator


def exterior_rank_counts(size, edges):
    counts = [0] * size
    for extension in permutations(range(size)):
        ranks = {vertex: rank for rank, vertex in enumerate(extension)}
        if all(ranks[x] < ranks[y] for x, y in edges):
            counts[ranks[0]] += 1
    return counts


def compare_counts(incoming, outgoing, exterior):
    n = len(incoming)
    base_order, edges, ins, outs = stem_graph(incoming, outgoing)
    exterior_vertices = sorted(set(vertex for edge in exterior for vertex in edge) - {0})
    labels = {0: n} | {v: base_order + i for i, v in enumerate(exterior_vertices)}
    edges += [(labels[x], labels[y]) for x, y in exterior]
    order = base_order + len(exterior_vertices)
    ranks = exterior_rank_counts(1 + len(exterior_vertices), exterior)
    polynomials = comparison_polynomials(incoming, outgoing)
    base = n + 1 + sum(incoming)
    exact = [moment_count(p, base, ranks, order) for p in polynomials]
    total = count(order, edges)
    assert exact[-1] == total
    for i, predicted in enumerate(exact[1:-1]):
        recounted = count(order, edges + [(n + 1, i)])
        assert recounted == predicted
    return order, total, exact[1:-1], edges, ins, outs


def count_regressions():
    checked = 0
    for n in range(1, 4):
        for incoming in product((0, 1), repeat=n):
            for outgoing in product((0, 1), repeat=n):
                if any(outgoing):
                    for exterior in ((), ((0, 1), (2, 1))):
                        order, total, counts, edges, ins, _ = compare_counts(incoming, outgoing, exterior)
                        if incoming == (0, 1):
                            witness = count(order, edges + [(0, ins[1])])
                            assert total < 3 * witness < 2 * total
                        else:
                            assert any(total < 3 * k < 2 * total for k in counts)
                        checked += 1
    print('short stems with independent extension recounts:', checked)

    print('stem_length,order,extensions,witness_rank,w_before_rank')
    fixtures = [
        ((1, 0, 1, 0, 1), (1, 1, 0, 1, 1), ((1, 0), (0, 2), (3, 2))),
        ((0,) * 6, (1,) * 6, ((0, 1), (0, 2), (1, 3), (2, 3))),
        ((1, 1, 0, 0, 0, 1, 1), (1, 0, 1, 0, 0, 1, 1), ()),
        (tuple(int(i in (2, 5, 8)) for i in range(10)),
         tuple(int(i in (0, 3, 6, 9)) for i in range(10)), ()),
    ]
    for incoming, outgoing, exterior in fixtures:
        order, total, counts, edges, ins, outs = compare_counts(incoming, outgoing, exterior)
        i = min(range(len(counts)), key=lambda j: abs(2 * counts[j] - total))
        assert total < 3 * counts[i] < 2 * total
        print(len(incoming), order, total, i + 1, counts[i], sep=',')
    # The final fixture has ten strict pairs, a width-four antichain, and a
    # prime six-point induced order outside modular substitutions of arity five.
    up, comp = closure(order, edges)
    splits = set(outs)
    joins = set(ins) | {len(incoming)}
    assert sum(up[s] >> t & 1 for s in splits for t in joins) == 10
    assert all(not (comp[u] >> v & 1) for u, v in combinations(outs.values(), 2))
    t = len(incoming)
    labels = (0, outs[0], ins[2], outs[3], t, t + 1)
    expected = {(0, outs[0]), (0, outs[3]), (0, t),
                (ins[2], outs[3]), (ins[2], t), (t + 1, t)}
    assert {(u, v) for u in labels for v in labels if up[u] >> v & 1} == expected
    for size in range(2, 6):
        for block in combinations(labels, size):
            assert any(len({(up[x] >> y & 1, up[y] >> x & 1) for y in block}) > 1
                       for x in set(labels) - set(block))
    print('order-19 fixture: 10 strict pairs, antichain of size 4, 56 nonmodules checked')


def long_stem_constants():
    c = [Fraction(1)]
    for m in range(1, 7):
        c.append(c[-1] * Fraction(2 * m, 2 * m + 1))
    maxima = [1 / (1 / c[j] + 1 / c[6 - j] - 1) for j in range(1, 6)]
    assert c[6] < Fraction(1, 2) and max(maxima) == Fraction(256, 821)
    assert (1 - max(maxima)) / 2 == Fraction(565, 1642) > Fraction(1, 3)
    print('gap bound for stems of length at least six:', max(maxima))


if __name__ == '__main__':
    short_stems()
    long_stem_constants()
    count_regressions()
