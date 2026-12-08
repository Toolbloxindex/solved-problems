"""Exact reproduction of the published figure-eight benchmark in Q(zeta_10)."""

import cmath
import json
import math
from fractions import Fraction


class Cyclotomic:
    """Q[z]/(z^4-z^3+z^2-z+1), with z=e(1/10)."""

    def __init__(self, value=0):
        self.coefficients = (Fraction(value), 0, 0, 0)

    @classmethod
    def from_coefficients(cls, coefficients):
        out = cls()
        coefficients = list(coefficients)
        for i in range(len(coefficients) - 1, 3, -1):
            term = coefficients.pop()
            for j, sign in enumerate((-1, 1, -1, 1), i - 4):
                coefficients[j] += sign * term
        out.coefficients = tuple((coefficients + [0] * 4)[:4])
        return out

    def __add__(self, other):
        if not isinstance(other, Cyclotomic):
            other = Cyclotomic(other)
        return self.from_coefficients(map(sum, zip(self.coefficients, other.coefficients)))

    __radd__ = __add__

    def __neg__(self):
        return self.from_coefficients(-x for x in self.coefficients)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Cyclotomic):
            other = Cyclotomic(other)
        coefficients = [0] * 7
        for i, a in enumerate(self.coefficients):
            for j, b in enumerate(other.coefficients):
                coefficients[i + j] += a * b
        return self.from_coefficients(coefficients)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = Cyclotomic(1)
        for _ in range(exponent):
            result *= self
        return result

    def __eq__(self, other):
        if not isinstance(other, Cyclotomic):
            other = Cyclotomic(other)
        return self.coefficients == other.coefficients

    def conjugate(self, power):
        return sum(a * z ** (i * power % 10) for i, a in enumerate(self.coefficients))

    def __complex__(self):
        root = cmath.exp(cmath.tau * 1j / 10)
        return complex(sum(float(a) * root**i for i, a in enumerate(self.coefficients)))


z = Cyclotomic.from_coefficients([0, 1])
phi = z + z**9
sqrt5 = 2 * phi - 1
epsilon = phi**2
epsilon_inverse = (phi - 1) ** 2

q = [z ** (3 * k * (k + 5) % 10) for k in range(5)]
E = [epsilon, z, z**9, z**9, z]
def trace(A, B, n):
    if n == 1:
        return phi ** B
    return sqrt5 * Fraction(1, 5) * sum(q[k] ** (A % 5) * E[k] ** B for k in range(5))


def benchmark():
    assert sqrt5**2 == 5 and phi**2 == phi + 1 and epsilon * epsilon_inverse == 1
    assert epsilon.conjugate(3) == epsilon_inverse
    assert E[0] ** 2 == sqrt5 * E[0] + 1
    for k in range(5):
        assert E[k] * E[-k] * q[k] == (E[0] ** 2 if k == 0 else 1)
    fourier_numerator = [
        sum(E[k] * z ** (6 * k * x % 10) for k in range(5)) for x in range(5)
    ]
    even_solutions = [
        (u, v) for u in (z, -z) for v in (z**9, -(z**9))
        if E[0] + 2 * u + 2 * v == sqrt5 * E[0]
    ]
    assert even_solutions == [(E[1], E[2])]
    assert fourier_numerator[0] == sqrt5 * E[0]  # mu = 1
    fourier = [fourier_numerator[k] - sqrt5 * q[k] * E[k] for k in range(5)]
    pentagon = [
        sum(E[k] * E[(x - k) % 5] * E[(y - k) % 5] * q[k] for k in range(5))
        - sqrt5 * (E[x] * E[y] * z ** (6 * x * y % 10) + E[0])
        for x in range(5) for y in range(5)
    ]
    assert all(value == 0 for value in fourier + pentagon)
    assert trace(1, 2, 1) == epsilon
    assert trace(1, 2, 2) == epsilon**2 - 2
    q_float = list(map(complex, q))
    E_float = list(map(complex, E))
    omega = cmath.exp(cmath.tau * 1j / 5)
    denom = math.sqrt(5)
    ft = [sum(E_float[k] * omega ** (3 * k * x % 5) for k in range(5)) / denom
          - q_float[x] * E_float[x] for x in range(5)]
    pent = [
        sum(E_float[k] * E_float[(x - k) % 5] * E_float[(y - k) % 5] * q_float[k]
            for k in range(5)) / denom
        - E_float[0] - E_float[x] * E_float[y] * omega ** (3 * x * y % 5)
        for x in range(5) for y in range(5)
    ]
    t2_float = sum(q_float[k] * E_float[k] ** 2 for k in range(5)) / denom
    eps = (3 + denom) / 2
    conjugate_root = (eps**-1 + cmath.sqrt(eps**-2 - 4)) / 2
    return {
        "exact": {
            "ring": "Q[z]/(z^4-z^3+z^2-z+1), z=e(1/10)",
            "E": [[str(c) for c in value.coefficients] for value in E],
            "fourier_residuals_zero": len(fourier),
            "pentagon_residuals_zero": len(pentagon),
            "even_branch_count_with_mu_1": len(even_solutions),
            "trace_n1": "epsilon",
            "trace_n2": "epsilon^2-2",
            "characteristic_polynomial": "X^2-epsilon*X+1",
            "conjugate_root_abs": "1 because 0<epsilon^-1<2 and product is 1",
        },
        "floating_point": {
            "max_fourier_error": max(map(abs, ft)),
            "max_pentagon_error": max(map(abs, pent)),
            "trace_n2": [t2_float.real, t2_float.imag],
            "trace_n2_absolute_error": abs(t2_float - (eps**2 - 2)),
            "conjugate_root_modulus": abs(conjugate_root),
        },
    }


if __name__ == "__main__":
    print(json.dumps(benchmark(), indent=2))
