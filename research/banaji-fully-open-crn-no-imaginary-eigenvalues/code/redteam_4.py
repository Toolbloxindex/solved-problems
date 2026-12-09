#!/usr/bin/env python3
"""Exact first-order Cartesian section calculation via real circle moments."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb


class Polynomial(dict):
    """Polynomial in cos(t) and sin(t), with rational coefficients."""

    def __add__(self, other):
        if not isinstance(other, Polynomial):
            other = Polynomial({(0, 0): other})
        total = defaultdict(Q, self)
        for exponent, coefficient in other.items():
            total[exponent] += coefficient
        return Polynomial(total)

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Polynomial):
            return Polynomial({e: c * other for e, c in self.items()})
        total = defaultdict(Q)
        for (i, j), a in self.items():
            for (k, l), b in other.items():
                total[i + k, j + l] += a * b
        return Polynomial(total)

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def mean(self):
        total = Q(0)
        for (i, j), coefficient in self.items():
            if i % 2 == 0 and j % 2 == 0:
                # Beta integral divided by 2*pi, for even powers.
                total += coefficient * Q(
                    comb(i, i // 2) * comb(j, j // 2),
                    2 ** (i + j) * comb((i + j) // 2, i // 2),
                )
        return total


def matvec(matrix, vector):
    return tuple(sum(a * b for a, b in zip(row, vector)) for row in matrix)


def main():
    # Cartesian coordinates are (z1/sqrt(3), z2, z3, z4/sqrt(3)).
    # Derive the fundamental solution from K directly: K^2 has eigenvalues
    # -1 and -9, so P1=(K^2+9I)/8 and P3=I-P1.
    k = ((0, 1, 0, 0), (-3, 0, 2, 0), (0, -2, 0, 3), (0, 0, -1, 0))
    c = Polynomial({(1, 0): Q(1)})
    s = Polynomial({(0, 1): Q(1)})
    c3 = 4 * c * c * c - 3 * c
    s3 = 3 * s - 4 * s * s * s

    def evolve(x, sign):
        p1 = tuple((q + 9 * y) * Q(1, 8) for q, y in zip(matvec(k, matvec(k, x)), x))
        p3 = tuple(y - q for y, q in zip(x, p1))
        return tuple(
            c * a + sign * s * b + c3 * d + Q(sign, 3) * s3 * e
            for a, b, d, e in zip(p1, matvec(k, p1), p3, matvec(k, p3))
        )

    # Use section x1+x3/3=0 with positive slow cosine coordinate. The
    # coordinates are (A,C,D), the real initial modal components with slow
    # sine component zero and C=B*cos(phi), D=B*sin(phi).
    section_vectors = ((0, 1, 0, 1), (0, 1, 0, -Q(1, 3)), (Q(1, 3), 0, -1, 0))
    seed = tuple(a - d for a, d in zip(section_vectors[0], section_vectors[2]))
    orbit = evolve(seed, 1)
    damping, coupling = Q(3, 32), Q(9, 8)

    def linear_perturbation(x):
        return (-damping*x[0], -damping*x[1]+coupling*x[2],
                -damping*x[2]-coupling*x[1], -damping*x[3])

    def mean_drift(x, cubic):
        r = list(linear_perturbation(x))
        r[2] += cubic
        return tuple(f.mean() for f in evolve(r, -1))

    drift = mean_drift(orbit, orbit[1] * orbit[1] * orbit[1])
    flow = matvec(k, seed)

    def section_projection(v):
        return v[0] + v[2] * Q(1, 3)

    # Determine the first-order return-time correction from transversality.
    time_shift = -section_projection(drift) / section_projection(flow)
    assert tuple(g + time_shift * f for g, f in zip(drift, flow)) == (0, 0, 0, 0)
    print('Average return-time shift:', time_shift)
    columns = []
    for vector in section_vectors:
        variation = evolve(vector, 1)
        change = mean_drift(variation, 3 * orbit[1] * orbit[1] * variation[1])
        flow_change = matvec(k, vector)
        projected = tuple(g + time_shift * f for g, f in zip(change, flow_change))
        time_change = -section_projection(projected) / section_projection(flow)
        x = tuple(g + time_change * f for g, f in zip(projected, flow))
        assert section_projection(x) == 0
        columns.append(((x[1] + 3*x[3]) / 4, 3*(x[1] - x[3]) / 4, -x[2]))
    matrix = tuple(tuple(32 * a for a in row) for row in zip(*columns))
    assert matrix == ((3, 0, -3), (-54, -12, 54), (-9, 0, -3)), matrix
    # Expand down the middle column: (l+12)(l^2-36).
    print('32 times Cartesian-section derivative:', [[str(x) for x in row] for row in matrix])
    print('Eigenvalues per unit time:', [str(Q(x, 32)) for x in (6, -6, -12)])


if __name__ == '__main__':
    main()
