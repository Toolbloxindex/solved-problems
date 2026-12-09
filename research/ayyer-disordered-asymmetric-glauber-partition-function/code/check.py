"""Exact sparse-polynomial replay for Ayyer's open chain. Python standard library."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations
import json
import resource
import sys
import time

# Packed degree vectors. The configured sizes are bounded so base-64 digits
# do not carry, even in products of two cleared kernel numerators.
ONE = {0: 1}


def variable(index):
    return {1 << (6 * index): 1}


def add(left, right, scale=1):
    out = left.copy()
    for monomial, coefficient in right.items():
        value = out.get(monomial, 0) + scale * coefficient
        if value:
            out[monomial] = value
        else:
            out.pop(monomial, None)
    return out


def multiply(left, right):
    if left == ONE:
        return right
    if right == ONE:
        return left
    out = defaultdict(int)
    for a, coefficient_a in left.items():
        for b, coefficient_b in right.items():
            out[a + b] += coefficient_a * coefficient_b
    return {monomial: coefficient for monomial, coefficient in out.items() if coefficient}


def divide_linear(poly, pivot, other=None):
    """Quotient and remainder by x_pivot alone or by x_pivot + x_other."""
    digit = 1 << (6 * pivot)
    buckets = defaultdict(dict)
    for m, coefficient in poly.items():
        buckets[(m // digit) % 64][m] = coefficient
    quotient = {}
    replacement = 0 if other is None else 1 << (6 * other)
    for degree in range(max(buckets, default=0), 0, -1):
        for m, coefficient in buckets[degree].items():
            if not coefficient:
                continue
            quotient[m - digit] = coefficient
            if replacement:
                target = m - digit + replacement
                lower = buckets[degree - 1]
                lower[target] = lower.get(target, 0) - coefficient
    remainder = {m: c for m, c in buckets[0].items() if c}
    return quotient, remainder


def positions(state, size):
    return tuple(i for i in range(1, size + 1) if state & (1 << (i - 1)))


def replay(size, check_residues):
    start = time.process_time()
    s = {i: variable(i - 1) for i in range(1, size + 1)}
    b = {i: variable(size + i - 1) for i in s}
    indices = tuple(range(size + 1))
    pairs = tuple(combinations(indices, 2))
    factor_id = {pair: j for j, pair in enumerate(pairs)}
    one_den = (0,) * len(pairs)
    z_den = (1,) * len(pairs)
    factors = [add(s[j], s[i]) if i else s[j] for i, j in pairs]

    @cache
    def product(powers):
        result = ONE
        for factor, power in zip(factors, powers):
            for _ in range(power):
                result = multiply(result, factor)
        return result

    def lift(poly, current, target):
        return multiply(poly, product(tuple(b - a for a, b in zip(current, target))))

    def combine(terms):
        denominator = tuple(map(max, zip(*(den for _, den, _ in terms))))
        result = {}
        for numerator, den, sign in terms:
            result = add(result, lift(numerator, den, denominator), sign)
        return result, denominator

    def divide_factor(poly, pair):
        i, j = pair
        return divide_linear(poly, j - 1, i - 1 if i else None)

    def clear(numerator, denominator):
        for pair, power in zip(pairs, denominator):
            for _ in range(max(0, power - 1)):
                numerator, remainder = divide_factor(numerator, pair)
                assert not remainder, (size, pair, 'higher pole')
        return lift(numerator, tuple(min(1, p) for p in denominator), z_den)

    # Work in the integral coordinates (s,beta), with alpha=s-beta.
    kernel = {}
    d = {i: add(s[i], b[i], -2) for i in s}
    for i, j in pairs:
        if i == 0:
            previous, den = kernel[0, j - 1] if j > 1 else (ONE, one_den)
            numerator = multiply(d[j], previous)
        else:
            u, den_u = kernel[i - 1, j]
            v, den_v = kernel[i, j - 1] if j > i + 1 else (ONE, one_den)
            numerator, den = combine(((multiply(d[i], u), den_u, 1),
                                      (multiply(d[j], v), den_v, 1)))
        den = list(den)
        den[factor_id[i, j]] += 1
        assert max(den) == 1, (size, (i, j), 'kernel denominator')
        kernel[i, j] = numerator, tuple(den)

    @cache
    def pfaffian(vertices):
        if not vertices:
            return ONE, one_den
        i = vertices[0]
        terms = []
        for j_index, j in enumerate(vertices[1:], 1):
            u, den_u = kernel[i, j]
            v, den_v = pfaffian(vertices[1:j_index] + vertices[j_index + 1:])
            den = tuple(a + b for a, b in zip(den_u, den_v))
            terms.append((multiply(u, v), den, 1 if j_index % 2 else -1))
        return combine(terms)

    scale = 1 << size
    moments = []
    for state in range(scale):
        vertices = positions(state, size)
        if len(vertices) % 2:
            vertices = (0,) + vertices
        moments.append(clear(*pfaffian(vertices)))

    # Inverse character transform, then prove coefficientwise divisibility.
    weights = moments.copy()
    for bit in (1 << i for i in range(size)):
        for mask in range(scale):
            if not mask & bit:
                a, b_poly = weights[mask], weights[mask | bit]
                weights[mask] = add(a, b_poly)
                weights[mask | bit] = add(a, b_poly, -1)
    for numerator in weights:
        assert all(coefficient % scale == 0 for coefficient in numerator.values())
    weights = [{m: c // scale for m, c in poly.items()} for poly in weights]

    # Build stationarity independently in the original configuration basis.
    residual = [{} for _ in weights]
    for state, numerator in enumerate(weights):
        for i in range(1, size + 1):
            bit = 1 << (i - 1)
            current = bool(state & bit)
            previous = i > 1 and bool(state & (bit >> 1))
            rate = b[i] if previous == current else add(s[i], b[i], -1)
            flow = multiply(rate, numerator)
            residual[state] = add(residual[state], flow, -1)
            residual[state ^ bit] = add(residual[state ^ bit], flow)
    assert not any(residual), size
    total = {}
    for numerator in weights:
        total = add(total, numerator)
    assert total == product(z_den)
    transform_cpu = time.process_time() - start

    residues = []
    if check_residues:
        cleared_kernel = {pair: clear(*value) for pair, value in kernel.items()}
        for p, q in pairs:
            # Z times Omega modulo t=(s_p+s_q), treating s_0=0, equals
            # the residue times the common unit (Z/t) in the residue field.
            matrix = {key: divide_factor(value, (p, q))[1]
                      for key, value in cleared_kernel.items()}
            assert matrix[p, q], (size, (p, q), 'zero residue')
            for i, j, k, ell in combinations(indices, 4):
                first = multiply(matrix[i, j], matrix[k, ell])
                second = multiply(matrix[i, k], matrix[j, ell])
                third = multiply(matrix[i, ell], matrix[j, k])
                assert not add(add(first, second, -1), third), (p, q, i, j, k, ell)
            residues.append({"factor": [p, q], "rank": 2, "higher_poles": 0,
                             "pivot_terms": len(matrix[p, q])})

    return {"size": size, "subsets": scale, "states": scale,
            "stationarity_nonzero": sum(bool(r) for r in residual),
            "scaled_stationary_denominators": [1],
            "max_weight_terms": max(map(len, weights)),
            "transform_cpu_s": round(transform_cpu, 6),
            "total_cpu_s": round(time.process_time() - start, 6),
            "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            "residues": residues}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", default=[2, 3, 4, 5])
    parser.add_argument("--residues-at", type=int, default=5)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    if any(not 1 <= size <= 6 for size in args.sizes):
        parser.error("supported sizes are 1 through 6")
    print(json.dumps({"python": sys.version.split()[0], "arithmetic": "integer polynomials"}),
          flush=True)
    for size in args.sizes:
        print(json.dumps(replay(size, size == args.residues_at)), flush=True)


if __name__ == "__main__":
    main()
