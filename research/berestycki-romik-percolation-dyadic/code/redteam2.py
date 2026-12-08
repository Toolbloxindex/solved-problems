"""Independent exact checks for the two-term review, using the arXiv v1 formulas."""

from fractions import Fraction
from math import comb, factorial, prod


def catalan(m):
    return comb(2 * m, m) - comb(2 * m, m - 1) if m else 1


def paper_terms(a, b):
    """Scaled leading term and surviving summands, from (5.28) before cancellation."""
    lower = a - 2 * b + 2
    prefactor = Fraction((-1)**(a - 1) * (3*a - 1) * (3*b - 1) * (a - b)
                         * 2**(2*b - 1), factorial(a + b))
    leading = prefactor * (a + 1) * prod(range(lower, 2*a - b - 1))
    terms = {}
    for j in range(1, b):
        factor = prod(range(lower, a - 2*j))
        if factor == 0:
            continue
        x1 = (-12*a**3 - 6*a**2*(4*j - 3) - 2*a*(12*j*j - 10*j - 1)
              - 2*(3*j + 2)*(2*j - 1)*(j - 1))
        terms[j] = prefactor * Fraction(
            (-1)**(j + 1) * catalan(a - 1) * x1 * j * factorial(2*a - b - 2)
            * factorial(a + j - 2) * factorial(2*j) * factor,
            2**(2*j + 2) * factorial(j + 1) * factorial(2*a - j - 2)
            * factorial(j) * (2*j - 1),
        )
    return leading, terms


def p(n, k, ell):
    """Equation (3.2), including its zero extension."""
    if not 0 <= ell <= k <= n:
        return Fraction(0)
    return Fraction(factorial(n + k - 2*ell + 1) * factorial(2*n - k - ell + 1)
                    * (-1)**k * (3*n - 3*k + 2) * catalan(n - k),
                    factorial(k - ell) * factorial(3*n - k + 2 - 2*ell))


def finite_kernel(size, a, b):
    """Equation (4.7), paired using the two indicator conditions."""
    row_a = [p(size - 1, size - a, ell) for ell in range(size - a + 1)]
    row_b = [p(size - 1, size - b, ell) for ell in range(size - b + 1)]
    forward = sum(x*y for x, y in zip(row_a, row_b[1:]))
    backward = sum(x*y for x, y in zip(row_a[1:], row_b))
    return forward - backward


def interpolated_scaled(a, b):
    """Find the leading coefficient via Newton divided differences in t=N^2."""
    degree = a + b - 2
    sizes = [a + i + i//2 for i in range(degree + 1)] + [a + 2*degree + 5]
    nodes = [size**2 for size in sizes]
    differences = [finite_kernel(size, a, b) * prod(
        4*t - j*j for index in (a, b) for j in range(1, index)
    ) for size, t in zip(sizes, nodes, strict=True)]
    for order in range(1, degree + 1):
        differences = [(right - left) / (nodes[i + order] - nodes[i])
                       for i, (left, right) in enumerate(zip(differences, differences[1:]))]
    # The extra node must give a zero divided difference of order degree+1.
    assert differences[0] == differences[1], (a, b, differences)
    return 4 * differences[0]


def main():
    scaled = {}
    interpolations_checked = 0
    boundaries = [multiple * prime**exponent for prime in (2, 3)
                  for exponent in range(1, 7) for multiple in (1, 2)]
    boundary_indices = {index + delta for index in boundaries for delta in range(-2, 3)}
    for e in (0, -1):
        indices = set(range(3 - e, 257)) | {n for n in boundary_indices if n >= 3 - e}
        for n in sorted(indices):
            a, b = 2*n + e, n + 2
            leading, terms = paper_terms(a, b)
            value = leading + sum(terms.values())
            assert leading == 0 and tuple(terms) == (n, n + 1), (a, b, terms)
            assert value.denominator == 1, (a, b, value)
            scaled[a, b] = value
            if n <= 17 or n in (20, 27, 28, 32, 33):
                assert value == interpolated_scaled(a, b), (a, b, value)
                interpolations_checked += 1

    assert tuple(paper_terms(6, 5)[1].values()) == (Fraction(67592, 33), Fraction(-1732640, 33))
    assert scaled[6, 5] == -50456
    assert scaled[20, 12] % 2 == 1
    print(f'{len(scaled)} exact evaluations of (5.28), all integral after scaling')
    print(f'{interpolations_checked} matched exact interpolation from (3.2) and (4.7)')
    for a, b in ((6, 5), (7, 6), (20, 12)):
        print(f'K({a},{b}) = {scaled[a, b]}')


if __name__ == '__main__':
    main()
