"""Exact polynomial certificate for the 3D eight-vertex second-moment bound."""
from collections import defaultdict
import csv
from fractions import Fraction as Q
import hashlib
from itertools import product
from math import comb, prod
import sys


class Polynomial(dict):
    """Sparse trivariate power coefficients over the rationals."""

    @classmethod
    def constant(cls, value):
        return value if isinstance(value, cls) else cls({(0, 0, 0): value})

    def __add__(self, other):
        result = defaultdict(int, self)
        for key, value in self.constant(other).items():
            result[key] += value
        return Polynomial({key: value for key, value in result.items() if value})

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -value for key, value in self.items()})

    def __sub__(self, other):
        return self + -self.constant(other)

    def __rsub__(self, other):
        return self.constant(other) + -self

    def __mul__(self, other):
        result = defaultdict(int)
        for a, x in self.items():
            for b, y in self.constant(other).items():
                result[tuple(i+j for i, j in zip(a, b))] += x*y
        return Polynomial({key: value for key, value in result.items() if value})

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = self.constant(1)
        for _ in range(exponent):
            result *= self
        return result

    def value(self, point):
        return sum(coef*prod(x**degree for x, degree in zip(point, idx))
                   for idx, coef in self.items())


AXES = range(3)
VARIABLES = tuple(Polynomial({tuple(int(i == j) for j in AXES): 1}) for i in AXES)


def one_cap():
    z = VARIABLES
    p = prod(z)
    a = [z[(i+1)%3]*z[(i+2)%3] for i in AXES]
    d, e = sum(a)-2*p, 2*p
    ends = [[1]*3] + [[1-2*z[i] if i == j else 1 for j in AXES] for i in AXES]
    summed = [sum(w[i] for w in ends) for i in AXES]
    k_den = 20*d**2*(4*d+e)
    q_den = 20*(3-p)
    numerator = -k_den*q_den
    for i, j in product(AXES, repeat=2):
        k = (8*d**3*(i == j)
             + e*(d**2*(i == j) + a[i]*a[j] + (d+a[i])*(d+a[j])))
        cap = sum(w[i]*w[j] for w in ends) + summed[i]*summed[j]
        q = 20*(i == j)-p*cap
        numerator += 10*k*q
    assert min(min(idx) for idx in numerator) == 1
    reduced = Polynomial({tuple(j-1 for j in idx): c for idx, c in numerator.items()})
    return reduced, k_den*q_den


def two_caps():
    u, w, t = VARIABLES
    a, b = 1-u, 1-(1-u)*w
    d = (1-u)*(1-w)
    c = d*t
    v = [a, b, c]

    def integrated_power(k, extra_z=0):
        return sum(comb(k, j)*d**(k-j)*c**j*Q(2, j+extra_z+1)
                   for j in range(k+1) if (j+extra_z)%2 == 0)

    i2, i3, i4 = (integrated_power(k) for k in (2, 3, 4))
    j2, j3 = (integrated_power(k, 1) for k in (2, 3))
    l2 = integrated_power(2, 2)
    a2, b2, ab = a*a, b*b, a*b
    s = a2*b2
    k_den = 20*(4+2*d)
    q_den = (8*ab-i2)*s
    q_base = Q(8, 3)*ab*s
    q_entries = {
        (0, 0): q_base-s*i2+Q(2, 3)*a*b2*i3-Q(1, 6)*b2*i4,
        (1, 1): q_base-s*i2+Q(2, 3)*a2*b*i3-Q(1, 6)*a2*i4,
        (2, 2): q_base-s*l2,
        (0, 1): -s*i2+Q(1, 3)*ab*(a+b)*i3-Q(1, 12)*ab*i4,
        (0, 2): -s*j2+Q(1, 3)*a*b2*j3,
        (1, 2): -s*j2+Q(1, 3)*a2*b*j3,
    }
    numerator = -k_den*q_den
    for (i, j), q in q_entries.items():
        k = 8*(i == j)
        for sign in (-1, 1):
            summed = [1+a, 1+b, sign+c]
            k += (d+sign*c)*((i == j) + v[i]*v[j] + summed[i]*summed[j])
        numerator += (10 if i == j else 20)*k*q
    return numerator, k_den*q_den


def bernstein(polynomial, degree):
    factors = [{(a, b): Q(comb(a, b), comb(d, b))
                for a in range(d+1) for b in range(a+1)} for d in degree]
    return {i: sum(prod(factors[k][i[k], j[k]] for k in AXES)*coef
                   for j, coef in polynomial.items() if all(a <= b for a, b in zip(j, i)))
            for i in product(*(range(d+1) for d in degree))}


def report(name, polynomial, degree):
    coeffs = bernstein(polynomial, degree)
    assert min(coeffs.values()) == 0
    payload = "".join(",".join(map(str, (*idx, coef)))+"\n"
                      for idx, coef in coeffs.items()).encode()
    positive = sum(c > 0 for c in coeffs.values())
    print(f"{name} degree={degree} positive={positive} zero={len(coeffs)-positive}"
          f" coefficients_sha256={hashlib.sha256(payload).hexdigest()}")
    return coeffs


def compare_with_hulls(cap_data, double_data, path):
    checked = [0, 0]
    with open(path, newline="") as stream:
        for record in csv.DictReader(stream):
            # All coordinates <= scale ensure this is already a maximal basis.
            a, b, c = sorted((Q(record[key])/12 for key in ("a", "b", "c")), reverse=True)
            if a > 1:
                continue
            h = a+b+c-1
            if a+b-c <= 1:
                point = (h/(2*a), h/(2*b), h/(2*c))
                polynomial, denominator = cap_data
                predicted = prod(point)*polynomial.value(point)/(10*denominator.value(point))
                checked[0] += 1
            else:
                point = (1-a, (1-b)/a, c/(a+b-1))
                polynomial, denominator = double_data
                predicted = polynomial.value(point)/(10*denominator.value(point))
                checked[1] += 1
            assert predicted == Q(record["normalized_second_excess"]), record
    assert all(checked)
    print(f"exact cross-check against hull triangulation single={checked[0]} double={checked[1]}")


def main():
    cap_data, double_data = one_cap(), two_caps()
    single = report("single", cap_data[0], (5, 5, 5))
    assert single[5, 5, 5] == 0
    assert all(single[tuple(4 if i == j else 5 for i in AXES)] == 64 for j in AXES)
    double = report("double", double_data[0], (9, 7, 4))
    assert double[0, 0, 0] == 20
    compare_with_hulls(cap_data, double_data, sys.argv[1])


if __name__ == "__main__":
    main()
