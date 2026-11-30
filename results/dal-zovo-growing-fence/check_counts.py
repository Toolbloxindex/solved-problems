"""Exact checks of the counting formula and numerical checks of the asymptotic."""
from fractions import Fraction
from functools import cache
from math import comb, cos, exp, factorial, isclose, lgamma, log, pi, sin, sqrt


def chronological(rows, labels):
    cells = [(i, j - i) for i in range(1, rows + 1) for j in (0, 1)]
    above = [
        sum(
            1 << k
            for k, (a, b) in enumerate(cells)
            if (x, y) != (a, b) and x <= a and y <= b
        )
        for x, y in cells
    ]
    full = (1 << len(cells)) - 1

    @cache
    def visit(seen, left):
        if left == 0:
            return int(seen == full)
        if len(cells) - seen.bit_count() > left:
            return 0
        return sum(
            visit(seen | (1 << i), left - 1)
            for i, mask in enumerate(above)
            if seen & mask == 0
        )

    return visit(0, labels)


def integral_coefficients(max_cells, max_excess):
    # P_d(x) = integral from 0 to 1-x of exp(t*y) P_(d-1)(y) dy.
    # Represent P_d by polynomials in x, one for each degree in t.
    zero = Fraction(0)
    polys = [[Fraction(1)]] + [[] for _ in range(max_excess)]
    data = [[1] + [0] * max_excess]
    for d in range(1, max_cells + 1):
        new_polys = [[zero] * (d + s + 1) for s in range(max_excess + 1)]
        for s, poly in enumerate(new_polys):
            for j in range(s + 1):
                for i, coeff in enumerate(polys[s - j]):
                    p = i + j + 1
                    weight = coeff / (factorial(j) * p)
                    for k in range(p + 1):
                        poly[k] += (-1) ** k * comb(p, k) * weight
        polys = new_polys
        row = [poly[0] * factorial(d + s) for s, poly in enumerate(polys)]
        assert all(v.denominator == 1 for v in row)
        data.append([int(v) for v in row])
    return data


def ribbon_coefficients(max_rows, max_excess):
    data = [[1] + [0] * max_excess]
    for rows in range(1, max_rows + 1):
        row = []
        for s in range(max_excess + 1):
            total = 0
            for j in range(1, rows + 1):
                for h in range(s + 1):
                    n = 2 * j + h
                    entry = sum(
                        comb(n, p) * (j - 1) ** p * comb(n - p - j, h - p)
                        for p in range(h + 1)
                    )
                    total += (
                        (-1) ** (j - 1)
                        * comb(2 * rows + s, n)
                        * entry
                        * data[rows - j][s - h]
                    )
            row.append(total)
        data.append(row)
    return data


def peak_coefficients(max_cells, max_excess):
    data = [[1] + [0] * max_excess]
    choose = [[comb(n, k) for k in range(n + 1)] for n in range(max_cells + max_excess)]
    for d in range(1, max_cells + 1):
        cuts = range((d + 1) % 2, d, 2)
        row = []
        for s in range(max_excess + 1):
            weights = choose[d + s - 1]
            total = row[-1] * len(cuts) if s else 0
            for a in cuts:
                left, right = data[a], data[d - 1 - a]
                total += sum(
                    weights[a + j] * left[j] * right[s - j] for j in range(s + 1)
                )
            row.append(total)
        data.append(row)
    return data


def series_controls(data, max_rows, max_labels):
    # The left side of series (1), after w=t^2*z^2, is multiplied by D.
    # Keep exponential coefficients in t to use exact binomial convolutions.
    @cache
    def denominator(j, n):
        value = Fraction(0)
        for k in range(j, n // 2 + 1):
            coeff = (-1) ** k * comb(k, j) * Fraction(-1, 4) ** (k - j)
            value += coeff * comb(n, 2 * k) * j ** (n - 2 * k)
            if n > 2 * k:
                value += coeff * comb(n, 2 * k + 1) * j ** (n - 2 * k - 1) / 2
        return value

    for r in range(max_rows + 1):
        for n in range(max_labels + 1):
            product = sum(
                comb(n, b) * data[2 * (r - j)][b - 2 * (r - j)] * denominator(j, n - b)
                for j in range(r + 1)
                for b in range(2 * (r - j), n + 1)
            )
            assert product == (Fraction(1, 2) ** n if r == 0 else 0)
    return (max_rows + 1) * (max_labels + 1)


def tilt(t):
    if t == 0:
        k = pi / 2
    else:
        lower, upper = pi / 2, pi
        for _ in range(57):
            mid = (lower + upper) / 2
            if -2 * mid * cos(mid) / sin(mid) < t:
                lower = mid
            else:
                upper = mid
        k = (lower + upper) / 2
    a = t / 2
    q = k * k + a * a
    r = q + a
    lam = exp(a) / sqrt(q)
    first = 0.5 - (a + 1) / (2 * r)
    q_prime = k * k / r + a
    second = ((a + 1) * (q_prime + 0.5) - 0.5 * r) / (2 * r**2)
    prefactor = 2 * lam * k * k / r
    return k, lam, first, second, prefactor


def check_prefactors():
    def simpson(function, upper):
        n = 400
        h = upper / n
        return h / 3 * (
            function(0) + function(upper)
            + sum((4 if j % 2 else 2) * function(j * h) for j in range(1, n))
        )

    for t in (0, 0.25, 1, 3, 6):
        k, lam, first, second, prefactor = tilt(t)
        phi = lambda x: sin(k * (1 - x))
        inner = simpson(lambda x: exp(t * x / 2) * phi(x), 1)
        norm = simpson(lambda x: phi(x) ** 2, 1)
        assert isclose(prefactor, inner**2 / (lam * norm), rel_tol=1e-8)
        for x in (0, 0.13, 0.5, 0.87):
            observed = simpson(lambda y: exp(t * (x + y) / 2) * phi(y), 1 - x)
            assert isclose(observed, lam * phi(x), rel_tol=1e-8)
        if t > 0:
            h = 0.0001
            _, left, left_first, _, _ = tilt(t - h)
            _, right, right_first, _, _ = tilt(t + h)
            assert isclose(first, (log(right) - log(left)) / (2 * h), rel_tol=1e-8)
            assert isclose(second, (right_first - left_first) / (2 * h), rel_tol=1e-8)
    assert isclose(tilt(0)[4], 4 / pi)


def total_log(d, s):
    lo, hi = 0.0, 4 * s / d
    for _ in range(54):
        t = (lo + hi) / 2
        if t * tilt(t)[2] < s / d:
            lo = t
        else:
            hi = t
    t = (lo + hi) / 2
    _, lam, y, variance, prefactor = tilt(t)
    return (
        lgamma(d + s + 1) - lgamma(s + 1)
        + log(prefactor) + d * log(lam)
        + s * (log(d * y) - 1) - 0.5 * log(1 + t * variance / y)
    )


def main():
    integrals = integral_coefficients(16, 24)
    ribbons = ribbon_coefficients(8, 24)
    peaks = peak_coefficients(80, 80)
    assert integrals[1] == [1] * 25
    assert integrals[2] == list(range(1, 26))
    assert integrals[4][:4] == [5, 32, 131, 438]
    for d in range(17):
        assert integrals[d] == peaks[d][:25]
    for r in range(9):
        assert ribbons[r] == integrals[2 * r]
    for r in range(1, 7):
        for s in range(8):
            assert chronological(r, 2 * r + s) == integrals[2 * r][s]
    for d in range(0, 80, 2):
        assert 2 * peaks[d][1] == (d + 1) ** 2 * peaks[d][0] - peaks[d + 2][0]
    n = series_controls(integrals, 8, 24)
    print('48 literal-coordinate cases agree with exact polynomial integration.')
    print('425 peak-deletion and 225 earlier determinant cases agree with integration.')
    print(f'{n} exact denominator-product coefficients, including the empty strip.')
    print('Singleton and two-cell chain controls: all 25 values in each case.')
    print('40 exact one-extra-label identities through 78 cells.')
    check_prefactors()
    print('Five independent quadrature checks of the spectral prefactor and eigenfunction.')
    print('d, s, exact / uniform equivalent, exact / fixed-excess approximation')
    alpha = 0.5 - 2 / pi**2
    for d in (20, 40, 80):
        for s in sorted({0, 1, round(sqrt(d)), d // 5, d}):
            exact = log(peaks[d][s])
            base = log(peaks[d][0]) + s * log(alpha * d * d) - lgamma(s + 1)
            ratio = exp(exact - total_log(d, s))
            assert 0.97 < ratio < 1.03
            print(f'{d}, {s}, {ratio:.8f}, {exp(exact - base):.8g}')
    print('PASS')


if __name__ == '__main__':
    main()
