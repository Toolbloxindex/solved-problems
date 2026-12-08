"""Compare the signed state-integral kernel with the figure-eight Wronskian."""

import cmath
from fractions import Fraction
import json
import math
import sys


def e(z):
    return cmath.exp(2j * math.pi * z)


def log_pochhammer(x, q):
    result = 0j
    cutoff = 2e-17 * (1 - abs(q))
    while abs(x) > cutoff:
        result += cmath.log(1 - x)
        x *= q
    return result


def wronskian(q):
    terms = math.ceil(math.log(1e-18 * (1 - abs(q))) / math.log(abs(q)))
    powers = [q**k for k in range(1, terms + 1)]
    eisenstein = 1 - 4 * sum(p / (1 - p) for p in powers)
    rows = []
    for descendant in (0, 1):
        g0 = g1 = 0j
        pochhammer = 1 + 0j
        partial = 0j
        for k in range(terms + 1):
            value = (-1)**k * q**(k * (k + 1) // 2 + descendant * k) / pochhammer**2
            g0 += value
            g1 += value * (2 * descendant + eisenstein + 2 * partial)
            if k != terms:
                p = powers[k]
                pochhammer *= 1 - p
                partial += (1 + p) / (1 - p)
        rows.append((g0, g1))
    return tuple(rows)


def determinant(matrix):
    (a, b), (c, d) = matrix
    return a * d - b * c


def product(left, right):
    return tuple(tuple(sum(left[i][k] * right[k][j] for k in range(2)) for j in range(2))
                 for i in range(2))


def inverse(matrix):
    (a, b), (c, d) = matrix
    det = determinant(matrix)
    return ((d / det, -b / det), (-c / det, a / det))


def integral(gamma, tau, panels):
    a, b, c, d = gamma
    j = c * tau + d
    tau_tilde = (a * tau + b) / j
    q = e(tau)
    q_tilde = e(tau_tilde)
    flat_entries = [0j] * 4
    length = 11 * math.sqrt(max(1, abs(j) / c))
    dx = length / panels
    for m in range(c):
        origin = -(m + 0.53) * j / c
        for direction, orientation in ((1 - 1j, -1), (1 + 1j, 1)):
            for k in range(panels + 1):
                z = origin + k * dx * direction
                x = z / j
                y = z + m * tau
                gaussian = (c * z**2 / (2 * j) + (m - 1 / (2 * j) - 0.5) * z
                            + (m * m * tau - m * tau - m) / 2)
                log_phi = log_pochhammer(e(y + tau), q) - log_pochhammer(e(x), q_tilde)
                weight = 1 if k in (0, panels) else 4 if k % 2 else 2
                for row in range(2):
                    for column in range(2):
                        exponent = 2 * log_phi + 2j * math.pi * (gaussian + row * x + (column + 1) * y)
                        flat_entries[2 * row + column] += ((-1)**column * weight * orientation
                                                          * direction * cmath.exp(exponent))
    flat_entries = [value * dx / 3 for value in flat_entries]
    return (tuple(flat_entries[:2]), tuple(flat_entries[2:]))


def compare(gamma, tau):
    a, b, c, d = gamma
    j = c * tau + d
    tau_tilde = (a * tau + b) / j
    q, q_tilde = e(tau), e(tau_tilde)
    ratio_squared = cmath.exp(2 * (log_pochhammer(q, q) - log_pochhammer(q_tilde, q_tilde)))
    local = wronskian(q)
    transformed = wronskian(q_tilde)
    diagonal = ((1, 0), (0, 1 / j))
    expression = product(product(transformed, diagonal), inverse(local))
    expected = tuple(tuple(j**2 * ratio_squared * expression[1 - row][1 - column]
                           for column in range(2)) for row in range(2))
    coarse, fine = (integral(gamma, tau, panels) for panels in (1024, 2048))
    scale = max(abs(value) for row in expected for value in row)
    convergence = max(abs(coarse[i][j] - fine[i][j]) for i in range(2) for j in range(2)) / scale
    error = max(abs(fine[i][j] - expected[i][j]) for i in range(2) for j in range(2)) / scale
    normalized_det = determinant(fine) / (j**3 * ratio_squared**2)
    assert error < 1e-9 and abs(normalized_det - 1) < 1e-9, (gamma, convergence, error, normalized_det)
    return {'gamma': gamma, 'tau': [tau.real, tau.imag], 'refinement_relative_error': convergence,
            'factorization_relative_error': error, 'normalized_determinant_error': abs(normalized_det - 1)}


def check_residue_phases():
    """Use rational tau as a formal specialization in the quadratic phase identity."""
    count = 0
    for a, b, c, d in ((3, -1, 1, 0), (8, -3, 3, -1), (7, 2, 3, 1), (10, 3, 3, 1),
                        (3, 1, 2, 1), (5, 2, 7, 3)):
        assert a * d - b * c == 1
        tau = Fraction(17, 13)
        j = c * tau + d
        tau_tilde = (a * tau + b) / j
        for s in range(10):
            for r in range(10):
                m = (s + a * r) % c
                z = ((s - m) * j + r) / c
                gaussian = (c * z**2 / (2 * j) + (m - 1 / (2 * j) - Fraction(1, 2)) * z
                            + (m * m * tau - m * tau - m) / 2)
                separated = (s * (s - 1) * tau - r * (r - 1) * tau_tilde - s - r) / 2
                assert (gaussian - separated).denominator == 1
                count += 1
    return count


if __name__ == '__main__':
    inputs = [((3, -1, 1, 0), 1.15 + 0.35j), ((8, -3, 3, -1), 1.20 + 0.35j),
              ((7, 2, 3, 1), 0.88 + 0.30j)]
    print(json.dumps({'python': sys.version.split()[0], 'exact_phase_checks': check_residue_phases(),
                      'cases': [compare(*entry) for entry in inputs]}, indent=2))
