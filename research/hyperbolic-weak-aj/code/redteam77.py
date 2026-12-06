#!/usr/bin/env python3
"""Independent spot checks for the marked plat and cyclotomic telescope."""

import json
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path


PRIME = 65537
ROOT = Path(__file__).resolve().parents[1]
JONES = json.loads((ROOT / 'data/stage2-candidate77.json').read_text())['coefficients_by_shift']
HABIRO = json.loads((ROOT / 'data/stage3-habiro77.json').read_text())['coefficients_by_shift']


def modpow(value, exponent):
    return pow(value, exponent, PRIME)


def divide(a, b):
    return a * modpow(b % PRIME, -1) % PRIME


def row_product(row, matrix):
    return [sum(a*b for a, b in zip(row, col)) % PRIME for col in zip(*matrix)]


def matvec(matrix, vec):
    return [sum(a*b for a, b in zip(row, vec)) % PRIME for row in matrix]


def kron(a, b):
    return [[x*y % PRIME for x in ra for y in rb] for ra in a for rb in b]


def term_value(row, q, m):
    return sum(c * modpow(q, a) * modpow(m, b) for a, b, c in row) % PRIME


class State:
    def __init__(self, bracket):
        self.bracket = bracket
        self.u = modpow(bracket, 4)

    @cache
    def poch(self, exponent, count):
        return prod(1-modpow(self.u, exponent+j) for j in range(count)) % PRIME

    def gauss(self, n, j):
        return divide(self.poch(1, n), self.poch(1, j)*self.poch(1, n-j))

    def quantum(self, n):
        return divide(modpow(self.bracket, 2*n)-modpow(self.bracket, -2*n),
                      modpow(self.bracket, 2)-modpow(self.bracket, -2))

    def racah(self, r, i, j):
        return sum(divide(modpow(self.u, k)*prod(self.poch(a, k) for a in (-i, i+1, -j, j+1)),
                          self.poch(1, k)**2*self.poch(-r, k)*self.poch(r+2, k))
                   for k in range(min(i, j)+1)) % PRIME

    def plat(self, n):
        # Evaluate the original five-block crossing word by the terminating 4-phi-3.
        r = n-1
        f = [[divide(self.quantum(2*j+1)*self.racah(r, i, j), self.quantum(n))
              for j in range(n)] for i in range(n)]
        a = [(-1)**i * modpow(self.u, i*(i+1)//2) % PRIME for i in range(n)]
        v = [1]+[0]*r
        for power_b, power_a in ((2, -1), (1, -1), (2, 0)):
            v = matvec(f, v)
            v = [val*modpow(weight, power_b) % PRIME for val, weight in zip(v, a)]
            v = matvec(f, v)
            v = [val*modpow(weight, power_a) % PRIME for val, weight in zip(v, a)]
        beta = (-1)**r * modpow(self.bracket, 2*r*(r+2))
        return divide(self.quantum(n)*v[0], beta)

    def node(self, k):
        return (modpow(self.u, k)+modpow(self.u, -k)) % PRIME

    def gaussian_jones(self, n):
        newton = [1]
        for k in range(1, n):
            newton.append(newton[-1]*(self.node(n)-self.node(k)) % PRIME)
        return sum((-1)**j*modpow(self.u, j*(j-1)//2-j*(i+k))*self.gauss(i, j)*self.gauss(k, j)
                   * divide(newton[i]*newton[k], newton[j])
                   for i in range(n) for k in range(n) for j in range(min(i, k)+1)) % PRIME

    @cache
    def laguerre(self, h, p):
        if p < 0:
            return 0
        return (self.poch(1, p)*self.poch(h+2, p)*sum(
            divide(modpow(self.u, j)*self.poch(-p, j), self.poch(1, j)**2*self.poch(h+2, j))
            for j in range(p+1))) % PRIME

    @cache
    def convolution(self, p, s):
        # Multiply 1/(1-u^j z) for j=0,...,p twice by coefficient accumulation.
        if s < 0:
            return 0
        coefficients = [1]+[0]*s
        for j in range(p+1):
            for _ in range(2):
                for i in range(1, s+1):
                    coefficients[i] = (coefficients[i]+modpow(self.u, j)*coefficients[i-1]) % PRIME
        return coefficients[s]

    def summand(self, h, p):
        scale = modpow(self.u, -(h+1)*p)
        return [scale*self.laguerre(h, i)*self.convolution(p, s) % PRIME
                for i in (p, p-1) for s in (h-p, h-p-1)]

    def forward(self, x, v):
        u = self.u
        b = u**2*v
        laguerre = [[x*(-u-2*b+b*(u+1)*x), b*x*(1-x)**2*(1-u*v*x)], [1, 0]]
        w = [[2*u*(v-x), (1+u*x)*(1-u*v*x)],
             [(1+u*x)*divide(v, x)-(1+u*x), 2*(1-u*v*x)]]
        return [[divide(c, u*v*(1-u*x)**3) for c in row] for row in kron(laguerre, w)]

    def backward(self, x, v):
        u = self.u
        laguerre = [[x, -u*v*x*(1-x)**2],
                    [divide(-1, 1-v*x), divide(u*v*x*(x-2), 1-v*x)]]
        w = [[0, 1], [divide(divide(v, x)-1, 1-v*x), divide(2-2*v, 1-v*x)]]
        return kron(laguerre, w)

    def target(self, v):
        return [term_value(row, modpow(self.u, -1), divide(modpow(self.u, 5), v)) for row in HABIRO]

    def row(self, x, v, target):
        total = [target[0], 0, 0, 0]
        for depth in range(5, -1, -1):
            total = row_product(total, self.backward(x, v*modpow(self.u, -depth)))
            total[0] = (total[0]+target[6-depth]) % PRIME
        return total

    def denominator(self, x, v):
        return prod((1-modpow(self.u, -j)*v*x)**2 for j in range(6)) % PRIME


def solve(rows):
    count = len(rows[0])-1
    pivot = 0
    for col in range(count):
        index = next(k for k in range(pivot, len(rows)) if rows[k][col])
        rows[pivot], rows[index] = rows[index], rows[pivot]
        z = modpow(rows[pivot][col], -1)
        rows[pivot] = [c*z % PRIME for c in rows[pivot]]
        for r, row in enumerate(rows):
            if r != pivot and row[col]:
                rows[r] = [(a-row[col]*b) % PRIME for a, b in zip(row, rows[pivot])]
        pivot += 1
    assert all(not any(row) for row in rows[count:])
    return [row[-1] for row in rows[:count]]


def fit_certificate(state, v, target):
    degrees = [12, 12, 14, 14]
    columns = [(component, degree) for component in range(4) for degree in range(degrees[component]+1)]

    def equations(x):
        shifted_x = state.u*x % PRIME
        front = state.forward(x, v)
        lhs = state.row(x, v, target)
        old = state.denominator(x, v)
        new = state.denominator(shifted_x, v)
        return [[(divide(modpow(shifted_x, e)*front[i][j], new)
                  - (divide(modpow(x, e), old) if i == j else 0)) % PRIME
                 for i, e in columns] + [lhs[j]] for j in range(4)]

    coefficients = solve([row for x in range(2, 23) for row in equations(x)])
    for x in range(23, 53):
        for *row, rhs in equations(x):
            assert sum(a*b for a, b in zip(row, coefficients)) % PRIME == rhs

    def evaluate(x):
        denominator = state.denominator(x, v)
        values = [0]*4
        for (i, e), coefficient in zip(columns, coefficients):
            values[i] += coefficient * modpow(x, e)
        return [divide(value, denominator) for value in values]

    return evaluate


def ordinary_bracket(t):
    # Positive generator is t times the vertical smoothing plus t^-1 times the turnback.
    braid = [(1, 1), (1, 1), (0, -1), (1, 1), (0, -1), (1, 1), (1, 1)]
    order = list(range(4))
    orientation = [1, -1, 1, -1]
    writhe = 0
    for i, sign in braid:
        writhe += sign*orientation[order[i]]*orientation[order[i+1]]
        order[i], order[i+1] = order[i+1], order[i]
    assert all(orientation[order[i]] != orientation[order[i+1]] for i in (0, 2))
    assert writhe == -1
    delta = -modpow(t, 2)-modpow(t, -2)
    total = 0
    for smoothings in product((False, True), repeat=len(braid)):
        groups = list(range(4*(len(braid)+1)))

        def join(a, b):
            left, right = groups[a], groups[b]
            groups[:] = [left if group == right else group for group in groups]

        for base in (0, 4*len(braid)):
            join(base, base+1)
            join(base+2, base+3)
        exponent = 0
        for n, ((i, sign), turnback) in enumerate(zip(braid, smoothings)):
            top = 4*n
            bottom = top+4
            exponent += -sign if turnback else sign
            if turnback:
                join(top+i, top+i+1)
                join(bottom+i, bottom+i+1)
            for k in range(4):
                if not turnback or k not in (i, i+1):
                    join(top+k, bottom+k)
        total += modpow(t, exponent)*modpow(delta, len(set(groups))-1)
    return total*modpow(-modpow(t, 3), -writhe) % PRIME


def matrix_product(a, b):
    return [row_product(row, b) for row in a]


def riley_values(m, y, parameter):
    reciprocal = modpow(m, -1)
    identity = [[1, 0], [0, 1]]
    word, reverse = identity, identity
    signs = [(-1)**((i*parameter//21) % 2) for i in range(1, 21)]
    for i, sign in enumerate(signs):
        diagonal = (m, reciprocal) if sign == 1 else (reciprocal, m)
        letter = [[diagonal[0], sign if i % 2 == 0 else 0],
                  [sign*y if i % 2 else 0, diagonal[1]]]
        word = matrix_product(word, letter)
        reverse = matrix_product(letter, reverse)
    longitude = matrix_product(reverse, word)[0][0]*modpow(m, -2*sum(signs))
    return (word[0][0]-(m-reciprocal)*word[0][1]) % PRIME, longitude % PRIME


def interpolate(values):
    return solve([[modpow(i, e) for e in range(len(values))]+[v] for i, v in enumerate(values)])


def trim(polynomial):
    while polynomial and not polynomial[-1]:
        polynomial.pop()
    return polynomial


def resultant(first, second):
    first, second = trim(first.copy()), trim(second.copy())
    value = 1
    while len(second) > 1:
        d, e = len(first)-1, len(second)-1
        residue = first.copy()
        for k in range(d-e, -1, -1):
            ratio = divide(residue[e+k], second[-1])
            for j, coefficient in enumerate(second):
                residue[j+k] = (residue[j+k]-ratio*coefficient) % PRIME
        trim(residue)
        if not residue:
            return 0
        value = value*(-1)**(d*e)*modpow(second[-1], d-len(residue)+1) % PRIME
        first, second = second, residue
    return value*modpow(second[0], len(first)-1) % PRIME if second else 0


def boundary_at(m, parameter):
    samples = [riley_values(m, y, parameter) for y in range(25)]
    riley, longitude = zip(*samples)
    riley_poly = trim(interpolate(riley))
    longitude_poly = interpolate(longitude)
    assert len(riley_poly) == 11
    riley_poly = [divide(c, riley_poly[-1]) for c in riley_poly]
    for value in (0, -(m-modpow(m, -1))**2):
        assert riley_values(m, value, parameter)[0]
    derivative = [j*c % PRIME for j, c in enumerate(riley_poly) if j]
    assert resultant(riley_poly, derivative)
    results = []
    for ell in range(11):
        polynomial = [-c % PRIME for c in longitude_poly]
        polynomial[0] = (polynomial[0]+ell) % PRIME
        results.append(resultant(riley_poly, polynomial))
    return interpolate(results)


def check_boundary():
    comparison = json.loads((ROOT / 'data/comparison.json').read_text())['7_7']
    for m in (3, 5, 7):
        norm = boundary_at(m, 13)
        inverted = boundary_at(m, -13)
        assert inverted == [divide(c, norm[0]) for c in reversed(norm)]
        curve = [sum(c*modpow(m, e) for j, e, c in comparison['A'] if j == i) % PRIME for i in range(9)]
        repeated = [sum(c*modpow(m, e) for j, e, c in comparison['norm_over_A'] if j == i) % PRIME for i in range(4)]
        derivative = [j*c % PRIME for j, c in enumerate(curve) if j]
        assert resultant(curve, derivative)
        assert all(term_value(row, 1, m*m)*curve[-1] % PRIME == curve[j]*term_value(JONES[-1], 1, m*m) % PRIME
                   for j, row in enumerate(JONES))
        for ell in range(1, 13):
            left = (ell-1)*sum(c*modpow(ell, i) for i, c in enumerate(norm))
            first = sum(c*modpow(ell, i) for i, c in enumerate(curve))
            second = sum(c*modpow(ell, i) for i, c in enumerate(repeated))
            assert (left*curve[-1]*repeated[-1]-first*second) % PRIME == 0
    print('M=3,5,7: independent Riley resultants for both signs, square-free degree-eight curve, and q=1 cross-products passed')


def lower_supports(points):
    # Detect every supporting line directly, without constructing a convex hull.
    candidates = {Fraction(y1-y0, x1-x0) for (x0, y0), (x1, y1) in combinations(points, 2)}
    for slope in sorted(candidates):
        weighted = [y-slope*x for x, y in points]
        face = [x for (x, _), value in zip(points, weighted) if value == min(weighted)]
        if len(face) > 1:
            yield slope, face


def polynomial_root_values(points):
    return sorted(-slope for slope, face in lower_supports(points) for _ in range(max(face)-min(face)))


def rank_support_options(sign):
    degree = [min(2*sign*b for _, b, _ in row) for row in JONES]
    valuation = [min(a for a, b, _ in row if 2*sign*b == x) for row, x in zip(JONES, degree)]
    roots = []
    for slope, face in lower_supports(list(enumerate(degree))):
        weighted_edge = [(i, valuation[i]-sign*slope*i*(i-1)/4) for i in face]
        roots.extend((slope, value) for value in polynomial_root_values(weighted_edge))
    assert len(roots) == 8
    return roots


def rank_support_choices(roots, count, sign):
    options = set()
    for subset in combinations(roots, count):
        slope_sum = sum(slope for slope, _ in subset)
        positive_sum = sum(max(0, slope) for slope, _ in subset)
        valuation = sum(root-sign*slope*i/2 for i, (slope, root) in enumerate(subset))
        options.add((slope_sum, positive_sum, valuation))
    return options


def check_span():
    endpoint_roots = []
    for row in (JONES[0], JONES[-1]):
        coefficient_values = {}
        for a, b, _ in row:
            coefficient_values[b*2] = min(a, coefficient_values.get(b*2, a))
        endpoint_roots.append(polynomial_root_values(sorted(coefficient_values.items())))
    trailing, leading = endpoint_roots
    best = {}
    for d in range(len(trailing)+1):
        numerator = sum(sorted(trailing, reverse=True)[:d])
        for e in range(len(leading)+1):
            value = sum(leading[:e])-numerator
            best[d-e] = min(value, best.get(d-e, value))
    at_zero, at_infinity = rank_support_options(1), rank_support_options(-1)
    spans = []
    for r in range(1, 8):
        lo = rank_support_choices(at_zero, r, 1)
        hi = rank_support_choices(at_infinity, r, -1)
        spans.append(max(2*(vinf-vzero-best[szero+sinf])+bzero+binf
                         for szero, bzero, vzero in lo for sinf, binf, vinf in hi if szero+sinf in best))
    assert spans == [108, 122, 122, 136, 162, 190, 220]
    print('Independent supporting-line and root-subset enumeration: spans', ', '.join(map(str, spans)))


def check_local(state):
    values = [state.plat(n) for n in range(1, 18)]
    assert values[1] == ordinary_bracket(state.bracket)
    assert values == [state.gaussian_jones(n) for n in range(1, 18)]
    from_jones = []
    for n, value in enumerate(values, 1):
        basis = 1
        for k, coefficient in enumerate(from_jones, 1):
            value -= basis*coefficient
            basis = basis*(state.node(n)-state.node(k)) % PRIME
        from_jones.append(divide(value, basis))
    assert from_jones == [sum(state.summand(h, p)[0] for p in range(h+1)) % PRIME
                          for h in range(len(values))]
    q = modpow(state.u, -1)
    for n in range(1, len(values)-6+1):
        assert sum(term_value(row, q, modpow(q, n))*from_jones[n+j-1]
                   for j, row in enumerate(HABIRO)) % PRIME == 0
    for n in range(1, 10):
        assert sum(term_value(row, q, modpow(q, n))*values[n+j-1]
                   for j, row in enumerate(JONES)) % PRIME == 0
    for h in (6, 7, 9, 21):
        v = modpow(state.u, h)
        target = state.target(v)
        for p in range(h+2):
            x = modpow(state.u, p)
            original = state.summand(h, p)
            assert matvec(state.forward(x, v), original) == state.summand(h, p+1)
            if p:
                assert matvec(state.backward(x, v), original) == state.summand(h-1, p)
                assert sum(a*b for a, b in zip(state.row(x, v, target), original)) % PRIME == sum(
                    target[j]*state.summand(h-6+j, p)[0] for j in range(7)) % PRIME
        certificate = fit_certificate(state, v, target)
        assert state.summand(h, h+1) == [0]*4
        certificate(modpow(state.u, h+1))
        assert sum(a*b for a, b in zip(certificate(state.u), state.summand(h, 1))) % PRIME == sum(
            target[j]*(h-5+j) for j in range(7)) % PRIME
    print(f't={state.bracket}: 17 marked plat sums and cyclotomic coefficients, 9 Jones windows, 11 cyclotomic windows, four telescope fits with 120 holdout equations each, and both endpoints passed')


def main():
    for bracket in (5, 7):
        check_local(State(bracket))
    check_boundary()
    check_span()


if __name__ == '__main__':
    main()
