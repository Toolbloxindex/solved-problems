#!/usr/bin/env python3
"""Exact local coefficient certificate for the planar three-site residue identities."""

from fractions import Fraction
from itertools import product

NAMES = ("c", "eta_v", "eta_w", "v", "dv", "w", "dw")
ZERO_MONOMIAL = (0,) * len(NAMES)


class Poly:
    def __init__(self, value=0):
        if isinstance(value, dict):
            self.terms = {key: Fraction(coef) for key, coef in value.items() if coef}
        else:
            self.terms = {ZERO_MONOMIAL: Fraction(value)} if value else {}

    def __bool__(self):
        return bool(self.terms)

    def __add__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        terms = self.terms.copy()
        for key, coef in other.terms.items():
            terms[key] = terms.get(key, 0) + coef
        return Poly(terms)

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        terms = {}
        for (i, a), (j, b) in product(self.terms.items(), other.terms.items()):
            key = tuple(x + y for x, y in zip(i, j))
            terms[key] = terms.get(key, 0) + a * b
        return Poly(terms)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * (1 / Fraction(scalar))

    def __repr__(self):
        return repr(self.terms)


def variables():
    return [Poly({tuple(int(i == j) for j in range(len(NAMES))): 1})
            for i in range(len(NAMES))]


def series_sum(*terms):
    result = {}
    for scale, series in terms:
        for exponent, coefficient in series.items():
            result[exponent] = result.get(exponent, Poly()) + scale * coefficient
    return {key: value for key, value in result.items() if value}


def series_product(factors, upper):
    result = {0: Poly(1)}
    for index, series in enumerate(factors):
        limit = upper - sum(min(factor) for factor in factors[index + 1:])
        terms = {}
        for (i, a), (j, b) in product(result.items(), series.items()):
            if i + j <= limit:
                terms[i + j] = terms.get(i + j, Poly()) + a * b
        result = {key: value for key, value in terms.items() if value}
    return result


def pole_profile(c):
    # u = 6 A^2 - 4 c, A' = c - A^2, A = 1/z + O(z).
    a = {-1: Poly(1)}
    for j in range(1, 13):
        quadratic = sum(a.get(k, Poly()) * a.get(j - 1 - k, Poly())
                        for k in range(j))
        a[j] = ((c if j == 1 else Poly()) - quadratic) / (j + 2)
    return series_sum((6, series_product((a, a), 10)), (-4, {0: c}))


def regular_profile(eta, value, slope):
    # u'' = u^2 - eta.
    coeffs = [value, slope]
    for j in range(9):
        right = sum(coeffs[k] * coeffs[j - k] for k in range(j + 1))
        coeffs.append((right - (eta if j == 0 else Poly())) / ((j + 1) * (j + 2)))
    return dict(enumerate(coeffs))


def mode_pair(u, pole_order):
    # Solutions of f'' = u f with modes z^(-p) and z^(p+1).
    p = pole_order
    assert not (u.get(-2, Poly()) - p * (p + 1))
    def solve(leading, free):
        coeffs = {-p: Poly(leading)}
        for j in range(1 - p, 11):
            source = sum((u.get(k, Poly()) * coeffs[j - 2 - k]
                          for k in range(-1, j + p - 1)), Poly())
            if j == p + 1:
                assert not source, ('Frobenius resonance', p, source)
                coeffs[j] = Poly(free)
            else:
                coeffs[j] = source / (j * (j - 1) - p * (p + 1))
        return {key: value for key, value in coeffs.items() if value}
    return solve(1, 0), solve(0, 1)


def residue_pair(f, g):
    # [z^-1] (primitive of f) g, independent of the constant of integration.
    assert not f.get(-1, Poly()) and not g.get(-1, Poly())
    return sum((a * g.get(-j - 2, Poly()) / (j + 1)
                for j, a in f.items() if j != -1), Poly())


def sym_tensors(s, r):
    return (((s, s),), ((s, r), (r, s)), ((r, r),))


def alternating_pair(modes, loops):
    s, r = modes
    entries = Poly()
    for xlo, xhi in loops[0]:
        for ylo, yhi in loops[1]:
            f = series_product((xlo, ylo, s), 5)
            g = series_product((xhi, yhi, r), 5)
            f_swap = series_product((xlo, ylo, r), 5)
            g_swap = series_product((xhi, yhi, s), 5)
            entries += residue_pair(f, g) - residue_pair(f_swap, g_swap)
    return entries


def dumbbell_pair(modes, loops):
    s, r = modes
    a, b = [series_sum(*[(1, series_product(pair, 8)) for pair in tensor])
            for tensor in loops]
    f = series_product((s, a), 5)
    g = series_product((r, b), 5)
    f_swap = series_product((r, a), 5)
    g_swap = series_product((s, b), 5)
    return residue_pair(f, g) - residue_pair(f_swap, g_swap)


def check():
    c, ev, ew, v, dv, w, dw = variables()
    profiles = (pole_profile(c), regular_profile(ev, v, dv), regular_profile(ew, w, dw))
    orders = {(0, 0): 3, (0, 1): 2, (0, 2): 2, (1, 1): 0, (1, 2): 0, (2, 2): 0}
    modes = {pair: mode_pair(series_sum((1, profiles[pair[0]]), (1, profiles[pair[1]])), p)
             for pair, p in orders.items()}
    shared = ((0, 1), (0, 2), (1, 2))

    # Verify the original separated products have zero residues before taking primitives.
    count = 0
    for factors in [tuple(modes[pair] for pair in shared)] + [
        (modes[edge], modes[edge], modes[face, face])
        for edge in shared for face in edge
    ]:
        for basis in product(*factors):
            assert not series_product(basis, -1).get(-1, Poly()), (count, basis)
            count += 1
    print(f'{count} local trilinear residue identities over Q[{", ".join(NAMES)}]')

    # The term with three skew edge tensors cannot contribute. The sum of
    # the six leading orders is (-2+3) + (-2+3) + (0+1) = 3 > -2.
    assert sum(min(series) for pair in shared for series in modes[pair]) == 3
    count = 0
    for face in range(3):
        incident = [pair for pair in shared if face in pair]
        opposite, = [pair for pair in shared if face not in pair]
        bridge = (face, face)
        for loops in product(*(sym_tensors(*modes[pair]) for pair in incident)):
            theta = alternating_pair(modes[opposite], loops) / (2 * orders[opposite] + 1)
            dumbbell = dumbbell_pair(modes[bridge], loops) / (2 * orders[bridge] + 1)
            assert not (theta + dumbbell), (face, count, theta + dumbbell)
            count += 1
    print(f'{count} theta/dumbbell outer residue cancellations with unit Wronskians')


if __name__ == '__main__':
    check()
