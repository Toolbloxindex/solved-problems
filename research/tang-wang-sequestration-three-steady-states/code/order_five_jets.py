"""Expand the normalized mass-action equations to degree three exactly."""

import json
from fractions import Fraction


VARIABLES = ("1/a1", "1/a2", "1/a3", "1/a4", "d1", "d2", "d3", "d4", "d5")
ZERO_EXPONENTS = (0,) * len(VARIABLES)


class Laurent:
    def __init__(self, value=0):
        terms = {ZERO_EXPONENTS: value} if isinstance(value, int) else value
        self.terms = {exponents: coefficient for exponents, coefficient in terms.items() if coefficient}

    def __add__(self, other):
        terms = self.terms.copy()
        for exponents, coefficient in other.terms.items():
            terms[exponents] = terms.get(exponents, 0) + coefficient
        return Laurent(terms)

    def __neg__(self):
        return Laurent({powers: -coefficient for powers, coefficient in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        terms = {}
        for powers, coefficient in self.terms.items():
            for other_powers, other_coefficient in other.terms.items():
                exponents = tuple(a + b for a, b in zip(powers, other_powers))
                terms[exponents] = terms.get(exponents, 0) + coefficient * other_coefficient
        return Laurent(terms)


def monomial(index, exponent=1):
    powers = list(ZERO_EXPONENTS)
    powers[index] = exponent
    return Laurent({tuple(powers): 1})


def terminal_jet(edges, inverse_edges, losses, zero, one):
    """Use x_(i+1) = (b_i / x_i - d_i - a_(i-1) x_(i-1)) / a_i."""
    previous_delta = (zero, zero, zero)
    delta = (one, zero, zero)
    previous_edge = zero
    for edge, inverse_edge, loss in zip(edges, inverse_edges, losses):
        linear, quadratic, cubic = delta
        inverse_delta = (-linear, linear * linear - quadratic,
                         linear * quadratic + linear * quadratic - linear * linear * linear - cubic)
        inflow = previous_edge + edge + loss
        next_delta = tuple(inverse_edge * (inflow * inv - previous_edge * prev)
                           for inv, prev in zip(inverse_delta, previous_delta))
        previous_delta, delta = delta, next_delta
        previous_edge = edge
    # G = d_n x_n + a_(n-1) x_(n-1) x_n, with both constant concentrations equal to 1.
    linear, quadratic, cubic = delta
    prev_linear, prev_quadratic, prev_cubic = previous_delta
    return (
        losses[-1] * linear + edges[-1] * (linear + prev_linear),
        losses[-1] * quadratic + edges[-1] * (quadratic + prev_quadratic + linear * prev_linear),
        losses[-1] * cubic + edges[-1] * (cubic + prev_cubic + linear * prev_quadratic + quadratic * prev_linear),
    )


def verify():
    edges = [monomial(i, -1) for i in range(4)]
    inverses = [monomial(i) for i in range(4)]
    losses = [monomial(i) for i in range(4, 9)]
    _, quadratic, cubic = terminal_jet(edges, inverses, losses, Laurent(), Laurent(1))
    terms = (quadratic + cubic).terms
    assert terms and min(terms.values()) > 0
    assert all(min(powers) >= 0 for powers in terms)
    # At seven species the same inequality can fail at a valid anchored steady state.
    edges = tuple(map(Fraction, ("1/10", "10", "10", "10", "1", "100000")))
    losses = tuple(map(Fraction, ("1", "1/10", "1", "1/10", "1/10", "1000", "1")))
    jet = terminal_jet(edges, [1 / x for x in edges], losses, Fraction(0), Fraction(1))
    gain, production = 50_000, 60_000
    assert 0 < jet[0] < gain < min(edges[-1] + losses[-1], production * losses[0])
    assert jet[1] + jet[2] < 0
    return {"variables": VARIABLES, "positive_monomials": len(terms),
            "coefficient_sum": sum(terms.values()),
            "terms": [[list(powers), coefficient] for powers, coefficient in sorted(terms.items())],
            "order_seven_obstruction": {"edges": list(map(str, edges)), "losses": list(map(str, losses)),
                                        "terminal_loss_jet": list(map(str, jet)),
                                        "feedback_gain": gain, "production_factor": production}}


if __name__ == "__main__":
    print(json.dumps(verify(), separators=(",", ":")))
