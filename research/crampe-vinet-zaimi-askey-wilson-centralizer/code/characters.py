"""Replay exact scalar identities for the two counterexample families."""

from fractions import Fraction
import json


def classical(spin, intermediate):
    total = spin * (spin + 1)
    pair = intermediate * (intermediate + 1)
    assert 0 < intermediate <= 2 * spin
    assert abs(intermediate - spin) <= spin <= intermediate + spin
    # The edge (intermediate, spin) witnesses the difference root.
    assert 2 * pair - 3 * total == total - pair
    # The two scalar RHSs in (19) and (20) coincide.
    assert -6 * pair**2 + 8 * total * pair == 0
    # The linear third intermediate Casimir in (24).
    assert 4 * total - 2 * pair == pair
    return {"spin": spin, "total_casimir": total, "intermediate": intermediate,
            "pair_casimir": pair, "matrix_size": 2 * spin + 1}


def quantum_equation(q, twice_spin, twice_intermediate):
    def chi(j):
        return q ** (j + 1) + q ** (-j - 1)

    pair = chi(twice_intermediate)
    return pair * (chi(0) + pair) - 2 * chi(twice_spin)**2


def main():
    x, y = 2, 1
    for _ in range(3):
        x, y = 7*x + 12*y, 4*x + 7*y
        assert x*x - 3*y*y == 1
        print(json.dumps(classical((x - 2) // 4, (y - 1) // 2)))

    lower = Fraction(6531, 5000)
    upper = Fraction(130621, 100000)
    bracket = lower, upper
    twice_spin, twice_intermediate = 7, 8
    for endpoint, sign in ((lower, -1), (upper, 1)):
        value = quantum_equation(endpoint, twice_spin, twice_intermediate)
        polynomial = sum(coefficient * endpoint**degree for degree, coefficient in (
            (36, 1), (34, -2), (28, 1), (26, 1), (18, -2),
            (10, 1), (8, 1), (2, -2), (0, 1),
        ))
        assert endpoint**18 * value == polynomial
        assert sign * value > 0
        print(json.dumps({"twice_spin": twice_spin, "twice_intermediate": twice_intermediate,
                          "q": str(endpoint), "equation": str(value), "sign": sign}))
    for _ in range(40):
        middle = (lower + upper) / 2
        if quantum_equation(middle, twice_spin, twice_intermediate) < 0:
            lower = middle
        else:
            upper = middle
    assert quantum_equation(lower, 7, 8) < 0 < quantum_equation(upper, 7, 8)
    print(json.dumps({"approximate_q": float((lower + upper)/2),
                      "exact_interval": [str(lower), str(upper)]}))

    # All pair spins for three spin-7/2 factors are integral, and all
    # total spins are half-integral. Compare every possible difference.
    lower, upper = bracket
    pair_spins = range(0, 15, 2)
    total_spins = range(1, 22, 2)
    at_lower = {j: lower**(j+1) + lower**(-j-1) for j in range(22)}
    at_upper = {j: upper**(j+1) + upper**(-j-1) for j in range(22)}
    # Each chi_j is increasing for q > 1, so these enclose the entire interval.
    intervals = sorted(
        (at_lower[k] - at_upper[j], at_upper[k] - at_lower[j], k, j)
        for k in total_spins for j in pair_spins
    )
    minimum_gap = min(right[0] - left[1] for left, right in zip(intervals, intervals[1:]))
    assert minimum_gap > Fraction(3, 50)
    print(json.dumps({"disjoint_difference_intervals": len(intervals),
                      "minimum_gap_exceeds": "3/50", "twice_external_spin": 7}))


if __name__ == "__main__":
    main()
