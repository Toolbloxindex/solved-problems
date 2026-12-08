"""Exact rational tensor, PBW, atom and shuffle-Hankel controls."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, permutations, product
import json
from math import factorial
import resource
from time import process_time


ONE = {"": Q(1)}
X = {"1": Q(1)}
Y = {"2": Q(1)}


def add(*terms):
    out = defaultdict(Q)
    for term in terms:
        for w, c in term.items():
            out[w] += c
    return {w: c for w, c in out.items() if c}


def scale(a, k):
    return {w: c * k for w, c in a.items() if c * k}


def mul(a, b, cutoff):
    out = defaultdict(Q)
    for u, c in a.items():
        for v, d in b.items():
            if len(u) + len(v) <= cutoff:
                out[u + v] += c * d
    return {w: c for w, c in out.items() if c}


def series(a, cutoff, logarithm=False):
    if logarithm:
        assert a.get("") == 1
        a = add(a, scale(ONE, -1))
    assert "" not in a
    term, result = ONE, {} if logarithm else ONE
    for k in range(1, cutoff + 1):
        term = mul(term, a, cutoff)
        if not term:
            break
        coeff = Q((-1) ** (k - 1), k) if logarithm else Q(1, factorial(k))
        result = add(result, scale(term, coeff))
    return result


def bracket(a, b):
    return add(mul(a, b, 8), scale(mul(b, a, 8), -1))


Z = bracket(X, Y)
U = bracket(X, Z)
W = bracket(Y, Z)
LIE = (X, Y, Z, U, W, bracket(X, U), bracket(X, W), bracket(Y, W))
WEIGHTS = (1, 1, 2, 3, 3, 4, 4, 4)
NAMES = ("x", "y", "z", "u", "v", "r", "s", "t")
GAUSSIAN = scale(add(mul(X, X, 4), mul(Y, Y, 4)), Q(1, 2))


def sym(ids, cutoff):
    terms = []
    for indices in set(permutations(ids)):
        term = ONE
        for index in indices:
            term = mul(term, LIE[index], cutoff)
        terms.append(term)
    return scale(add(*terms), Q(1, len(terms)))


def words(n):
    return ["".join(w) for w in product("12", repeat=n)]


def pbw(a, n):
    monomials = [ids for k in range(1, n + 1)
                 for ids in combinations_with_replacement(range(len(LIE)), k)
                 if sum(WEIGHTS[i] for i in ids) == n]
    syms = [sym(ids, n) for ids in monomials]
    row_words = words(n)
    assert len(row_words) == len(syms)
    rows = [[s.get(w, Q(0)) for s in syms] + [a.get(w, Q(0))] for w in row_words]
    for i in range(len(rows)):
        pivot = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j, row in enumerate(rows):
            if i != j and row[i]:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i])]
    return {ids: row[-1] for ids, row in zip(monomials, rows) if row[-1]}, Counter(
        len(ids) for ids in monomials)


def brownian_moments(n):
    # Stratonovich-to-Ito recurrence in expectation, populated by the final pair.
    result = dict(ONE)
    for k in range(2, n + 1, 2):
        result.update({w: result[w[:-2]] / (k // 2) / 2
                       for w in words(k) if w[-2] == w[-1] and w[:-2] in result})
    return result


@cache
def shuffle(u, v):
    if not u or not v:
        return Counter({u + v: 1})
    out = Counter()
    for w, count in shuffle(u[1:], v).items():
        out[u[0] + w] += count
    for w, count in shuffle(u, v[1:]).items():
        out[v[0] + w] += count
    return out


def shuffle_product(a, b):
    out = defaultdict(Q)
    for u, c in a.items():
        for v, d in b.items():
            for w, k in shuffle(u, v).items():
                out[w] += c * d * k
    return {w: c for w, c in out.items() if c}


def pairing(a, b):
    return sum(c * b.get(w, 0) for w, c in a.items())


def example6c(horizontal):
    # Includes the distinct tensor from the paragraph numbered 4 in Section 6.
    higher = mul(mul(horizontal, horizontal, 6), mul(Z, Z, 6), 6)
    a = add(mul(X, X, 6), scale(higher, -1))
    m = series(a, 6)
    area = {"12": Q(1, 2), "21": Q(-1, 2)}
    f = shuffle_product(horizontal, area)
    moment = pairing(m, shuffle_product(f, f))
    assert moment == -4
    return {"square_coordinate": f, "square_moment": moment,
            "tensor_degree": max(map(len, a)), "heisenberg_pbw_degree": 4}


def atom_control():
    # Start with tensor degree 4 moments and use PBW to construct rational atoms.
    target = add(GAUSSIAN, scale(sym((0, 0, 2), 4), Q(1, 3)))
    moments = series(target, 4)
    fourth, _ = pbw(moments, 4)
    assert pbw(moments, 3)[0] == {}
    assert fourth[(2, 2)] == Q(1, 8)
    correlations = {(i, j): fourth.get((i, j), Q(0))
                    for i in (0, 1) for j in (3, 4)}
    masses = {0: Q(1, 2), 1: Q(1, 6), -1: Q(1, 6), 2: Q(1, 12), -2: Q(1, 12)}
    atoms, expectation = [], {}
    for x, y, sign in product(masses, masses, (-1, 1)):
        weight = masses[x] * masses[y] / 2
        z = Q(x * x - 1, 3) + Q(sign, 6)
        u, v = [x * correlations[0, j] + y * correlations[1, j] for j in (3, 4)]
        coeffs = [x, y, z, u, v] + [fourth.get((j,), Q(0)) for j in (5, 6, 7)]
        ell = add(*(scale(element, c) for element, c in zip(LIE, coeffs)))
        expectation = add(expectation, scale(series(ell, 4), weight))
        atoms.append({"weight": weight, "log_coordinates": coeffs})
    assert sum(a["weight"] for a in atoms) == 1
    assert expectation == moments
    assert series(expectation, 4, logarithm=True) == target
    return {"basis": NAMES, "atoms": atoms, "target": target, "moments": moments}


def hankel(moments, n):
    basis = sum((words(k) for k in range(n + 1)), [])
    rows = [[Q(0) for _ in basis] for _ in basis]
    for i, u in enumerate(basis):
        for j in range(i + 1):
            rows[i][j] = rows[j][i] = Q(pairing(moments, shuffle(u, basis[j])))
    return basis, rows


def quadratic(moments, polynomial):
    return pairing(moments, shuffle_product(polynomial, polynomial))


def psd(basis, rows, moments):
    # Symmetric Schur complements with explicit negative-square certificates.
    polynomials = [{w: Q(1)} for w in basis]
    rank = 0
    for i in range(len(basis)):
        pivot = rows[i][i]
        if pivot < 0:
            assert quadratic(moments, polynomials[i]) == pivot
            return {"status": "indefinite", "pivot": i, "square": polynomials[i], "value": pivot}
        if not pivot:
            for j in range(i + 1, len(basis)):
                cross = rows[j][i]
                if cross:
                    multiplier = -(rows[j][j] + 1) / (2 * cross)
                    f = add(polynomials[j], scale(polynomials[i], multiplier))
                    assert quadratic(moments, f) == -1
                    return {"status": "indefinite", "pivot": i, "square": f, "value": -1}
            continue
        rank += 1
        for j in range(i + 1, len(basis)):
            if not rows[j][i]:
                continue
            ratio = rows[j][i] / pivot
            polynomials[j] = add(polynomials[j], scale(polynomials[i], -ratio))
            for k in range(j, len(basis)):
                rows[k][j] -= ratio * rows[k][i]
    return {"status": "psd", "rank": rank}


def measure(target, n):
    shuffle.cache_clear()
    start = process_time()
    moments = series(target, 2 * n)
    basis, matrix = hankel(moments, n)
    built = process_time()
    result = psd(basis, matrix, moments)
    end = process_time()
    return dict(result, rows=len(basis), end_degree=2 * n,
                build_cpu_s=round(built - start, 6), elimination_cpu_s=round(end - built, 6),
                cumulative_peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=5)
    args = parser.parse_args()
    brownian = brownian_moments(4)
    assert brownian == series(GAUSSIAN, 4)
    assert series(brownian, 4, logarithm=True) == GAUSSIAN
    result = {"brownian": {"moments": brownian, "log": GAUSSIAN},
              "example_6c": example6c(X), "section_6_item_4": example6c(Y),
              "pbw_dimensions": {n: dict(pbw({}, n)[1]) for n in range(1, 5)},
              "atomic_control": atom_control(), "hankel": {}}
    tests = {"brownian": GAUSSIAN}
    for label, ids in (("xxz", (0, 0, 2)), ("xyz", (0, 1, 2))):
        for epsilon in (Q(1, 3), Q(1, 30), Q(1, 300)):
            tests[f"{label}:{epsilon}"] = add(GAUSSIAN, scale(sym(ids, 4), epsilon))
    for label, tensor in tests.items():
        result["hankel"][label] = {n: measure(tensor, n) for n in range(2, args.depth + 1)}
    print(json.dumps(result, indent=2, default=str, sort_keys=True))


if __name__ == "__main__":
    main()
