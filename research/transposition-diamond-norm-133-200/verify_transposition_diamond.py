"""Exact arithmetic certificates for PROOF.md and the audit. Python 3."""

from fractions import Fraction as F
from math import comb


def require(condition, description):
    if not condition:
        raise RuntimeError(description)


def arctangent_lower(n, terms):
    require(terms > 0 and terms % 2 == 0, "odd final power must have a minus sign")
    return sum(F((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(terms))


def check_arithmetic():
    pi_low = 4 * (arctangent_lower(2, 10) + arctangent_lower(3, 10))
    require(pi_low > F(157, 50), "short lower bound for pi")
    require(4 * (arctangent_lower(2, 4) + arctangent_lower(3, 4)) > F(157, 50),
            "four-term audit bound")
    require(F(31831, 50000) * pi_low > 2, "uniform chord coefficient")
    upper = pi_low + sum(F(4, 21 * n ** 21) for n in (2, 3))
    require(7 * upper < 22, "qutrit chord comparison")
    require(F(4 * 4 * 5, 9 * 9) == F(80, 81), "qutrit signs")
    cut = F(1, 450)
    audit = F(899, 1800)
    require(2 * cut == F(1, 15) ** 2, "audit square root")
    require(2 - cut == 4 * audit, "audit purity")
    require(F(100, 157) + cut + F(1, 15) < F(353, 500), "audit sum")
    require(F(353, 500) ** 2 < audit < F(1, 2), "audit comparison")
    main = F(133, 200)
    require(main * main < audit and 3 * main < 2, "strict improvement")
    require(2 * main * F(100, 133) == 1, "converse threshold")


def check_phase(d):
    # Work in Z[w] modulo w**d + 1. Check every row on the geometric vector.
    for j in range(d):
        coeff = [0] * d
        for k in range(d):
            sign = (k > j) - (k < j)
            coeff[k] += sign
            if k + 1 == d:
                coeff[0] += sign
            else:
                coeff[k + 1] -= sign
        coeff[j] -= 1
        if j + 1 == d:
            coeff[0] += 1
        else:
            coeff[j + 1] -= 1
        require(not any(coeff), "phase eigenvector identity at d=" + str(d))


def check_chord(d, c):
    if d == 3:
        require(3 * c * c > 1, "dimension three")
    elif d == 4:
        require(4 * c - 1 > 0 and (4 * c - 1) ** 2 > 2, "dimension four")
    elif d == 5:
        r = 25 * c * c - 5
        require(r > 0 and r * r > 20, "dimension five")
    elif d == 6:
        require(6 * c - 2 > 0 and (6 * c - 2) ** 2 > 3, "dimension six")
    else:
        require(d == 0 and c == F(31831, 50000), "uniform input")


def plus(*polys):
    return [sum(p[j] for p in polys if j < len(p))
            for j in range(max(map(len, polys)))]


def times(*polys):
    product = [F(1)]
    for p in polys:
        result = [F(0)] * (len(product) + len(p) - 1)
        for j, a in enumerate(product):
            for k, b in enumerate(p):
                result[j + k] += a * b
        product = result
    return product


def bernstein_on_interval(p, left, width):
    n = len(p) - 1
    shifted = [sum(comb(j, k) * p[j] * left ** (j - k) * width ** k
                   for j in range(k, n + 1)) for k in range(n + 1)]
    return [sum(shifted[k] * F(comb(i, k), comb(n, k)) for k in range(i + 1))
            for i in range(n + 1)]


def certify(d, c, k, t, a, left, right, refined):
    check_chord(d, c)
    require(0 < c < t < 1 and 2 <= k and a > 0, "parameter domain")
    r = F(1) * k ** (-1)
    require(2 - 2 * r + 2 * r * r < 4 * a * a, "purity at cutoff")
    require(F(3, 2) < 4 * a * a, "large defect")
    require(2 * a > c * (t + t ** (-1)), "sign before squaring")
    require(0 <= left < right <= r, "interval endpoints")
    cross = F(1, 4)
    if refined:
        cross = F(3, 16)
        limit = 1 - k * left
        require(F(2, 25) <= left and right <= F(1, 5), "refinement interval")
        require(13 * left * (1 - right * F(1, 8)) >= 1, "tail absorption")
        require(0 < limit <= F(3, 5), "multiplier")
        require((2 - right) * (2 - F(3, 2) * limit) >= limit, "overlap loss")
        require(10 * c <= 7 * t, "refined slope")
        margin = 4 - 7 * limit ** 2
        require(margin > 0 and margin ** 2 * t ** 2 > 8 * (limit * c) ** 2,
                "radical comparison")
    lam = [1, -k]
    z = plus(times([F(1, 2)], [2, -1], [1, -1]), times([1, -1], [1, -1]),
             [0, 0, cross])
    require(z == [2, F(-7, 2), F(3, 2) + cross], "quadratic expansion")
    q = plus([2, -2, 2], times([-2], lam, [2, -1], [1, -1]), times(lam, lam, z))
    gap = plus([2 * a], times([-c], lam, [t + t ** (-1), -t ** (-1)]))
    # The commutator residual has trace zero, including after transposition.
    hs = F(80, 81) if d == 3 else F(1)
    require(49 * hs >= 32, "trace-zero radical comparison")
    p = plus(times(gap, gap), times([-hs], q))
    require(len(p) == 5, "quartic degree")
    step = F(1, 8) * (right - left)
    coefficients = [b for i in range(8)
                    for b in bernstein_on_interval(p, left + i * step, step)]
    require(len(coefficients) == 40 and min(coefficients) > 0, "quartic positivity")
    lower = min(coefficients) * 1000000
    return divmod(lower.numerator, lower.denominator)[0]


def main():
    check_arithmetic()
    for d in range(2, 33):
        check_phase(d)
    print("Exact arithmetic and geometric vector checks passed")
    cases = (
        (3, F(57736, 100000), F(3), F(9, 10), F(7, 11)),
        (4, F(60356, 100000), F(7, 2), F(23, 25), F(1299, 2000)),
        (5, F(61554, 100000), F(39, 10), F(47, 50), F(655, 1000)),
        (6, F(62201, 100000), F(41, 10), F(47, 50), F(658, 1000)),
        (0, F(31831, 50000), F(5), F(20, 21), F(133, 200)),
    )
    expected = ([303], [460], [837], [483], [334, 9])
    for row, minima in zip(cases, expected):
        end = row[2] ** (-1)
        intervals = [(F(0), end, False)]
        if row[0] == 0:
            split = F(2, 25)
            intervals = [(F(0), split, False), (split, end, True)]
        lower = [certify(*row, *part) for part in intervals]
        require(lower == minima, "coefficient table mismatch")
        label = "d=" + str(row[0]) if row[0] else "uniform"
        print(label, "upper", row[-1], "coefficient minima in millionths", lower)
    print("All certificates passed")


if __name__ == "__main__":
    main()
