"""Independent arithmetic checks for the Pauli theta certificates."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial
from time import process_time


def binom(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def multiply(left, right, degree):
    coefficients = [0] * (degree + 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right[:degree-i+1]):
            coefficients[i+j] += a*b
    return coefficients


def johnson(r, m, s, a):
    """Use Newton differences of the inclusion count."""
    return sum(
        (-1)**(s-j) * comb(s, j) * binom(r-j, a) * binom(m-s+j, a-s+j)
        for j in range(s+1)
    )


def orbit(k, m, t, s, a, d):
    r = k-t
    if a > r:
        return 0
    polynomial = [1]
    for factor in [[1, -1]]*t + [[1, 2]]*(r-a):
        polynomial = multiply(polynomial, factor, d)
    return 3**a * polynomial[d] * johnson(r, m, s, a)


def check_direct_orbits():
    """Compare with explicit row actions on signed test functions."""
    cases = 0
    for n, k in [(3, 1), (4, 2), (6, 3)]:
        m = n-k
        fixed = (1,)*k + (0,)*m
        for t in range(k+1):
            for s in range(min(k-t, m)+1):
                measured = {}
                for support in combinations(range(n), k):
                    for labels in product(range(1, 4), repeat=k):
                        word = dict(zip(support, labels, strict=True))
                        value = 1
                        for i in range(t):
                            value *= {0: 0, 1: 1, 2: -1, 3: 0}[word.get(i, 0)]
                        for i in range(s):
                            value *= int(t+i in word) - int(k+i in word)
                        shift = sum(i >= k for i in support)
                        changes = sum(i < k and label != fixed[i] for i, label in word.items())
                        key = (shift, changes)
                        measured[key] = measured.get(key, 0) + value
                for (a, d), total in measured.items():
                    assert total == orbit(k, m, t, s, a, d)
                    cases += 1
    print(f"Explicit row actions matched {cases} orbit eigenvalues.")


EDGES_4 = [(0, 1), (0, 3), (1, 1), (1, 3), (2, 1), (3, 1)]
EDGES_6 = [(0, 1), (0, 3), (0, 5), (1, 1), (1, 3), (1, 5),
           (2, 1), (2, 3), (3, 1), (3, 3), (4, 1), (5, 1)]
CERTIFICATES = [
    (8, 4, 32, EDGES_4, (420, 140, 35, 105, 70, 35)),
    (13, 6, 3265920, EDGES_6,
     (459625320, 105498855, 122764950, 55744920, 2845755, -3119490,
      -5811300, 6558255, 9390612, 7068699, 5691840, 6248000)),
]


def check_finite():
    for n, k, denominator, edges, coefficients in CERTIFICATES:
        scaled_bound = denominator * comb(n, k)
        eigenvalues = [
            scaled_bound * (1-3**k * int(t == s == 0))
            + sum(y*orbit(k, n-k, t, s, a, d)
                  for (a, d), y in zip(edges, coefficients, strict=True))
            for t in range(k+1) for s in range(k-t+1)
        ]
        assert min(eigenvalues) == 0
        positives = [value for value in eigenvalues if value]
        print(f"n={n}, k={k}: {len(eigenvalues)} eigenvalues, "
              f"{eigenvalues.count(0)} zeros, smallest positive "
              f"{Fraction(min(positives), denominator)}.")


def kernel_coefficients(m, a, s, z):
    """Coefficient of (1+u)^(m+a) / (1+(1+z)u)^a via binomial expansion."""
    return sum(
        comb(m+a, s-i) * comb(a+i-1, i) * (-(1+z))**i
        for i in range(s+1)
    )


def check_family():
    evaluations = 0
    for k in range(3, 19):
        for n in (4*k-5, 4*k-4, 5*k+2):
            m = n-k
            for t in range(k+1):
                r = k-t
                for s in range(r+1):
                    for z in (1, -3):
                        direct = sum(
                            Fraction(johnson(r, m, s, a)*z**a, comb(m, a))
                            for a in range(r+1)
                        )
                        coefficient = kernel_coefficients(m, r-s+1, s, z)
                        spectral = Fraction((1+z)**(r-s)*coefficient, comb(m, s))
                        assert direct == spectral
                    scale = 2**s * comb(m, s)
                    minus = (-1)**s * kernel_coefficients(m, r-s+1, s, -3)
                    plus = 3**k * kernel_coefficients(m, r-s+1, s, 1) if t == 0 else 0
                    assert scale + plus - minus - scale*3**k*int(t == s == 0) >= 0
                    evaluations += 1
    for a in range(1, 65):
        for i, difference in enumerate(
            [0, 1, 6*a+2, 27*a*a+15*a+6, 108*a**3+72*a*a+60*a+24]
        ):
            extra = kernel_coefficients(0, a, i, -3)
            assert factorial(i)*(comb(3*a+i, i)-extra) == difference
    print(f"Closed-form kernel matched and certificate was nonnegative at "
          f"{evaluations} sampled (n,k,t,s) indices.")


def check_examples():
    edges = [(i, (i+1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
    counts = [0]*7
    for chosen in product((0, 1), repeat=6):
        odd = [0]*6
        for i, j in edges:
            odd[i] ^= chosen[j]
            odd[j] ^= chosen[i]
        counts[sum(a or b for a, b in zip(chosen, odd, strict=True))] += 1
    assert counts == [1, 0, 0, 0, 45, 0, 18]
    assert counts[4] + counts[3] == 45 > comb(7, 4)
    for k in range(2, 65):
        n = 2*k-2
        assert binom(n-2,k)+3*binom(n-2,k-2) > comb(n,k)
    print("Wheel witness and sampled padded Bell-pair witnesses checked.")


if __name__ == "__main__":
    start = process_time()
    check_direct_orbits()
    check_finite()
    check_family()
    check_examples()
    print(f"All checks passed in {process_time()-start:.3f} CPU seconds.")
