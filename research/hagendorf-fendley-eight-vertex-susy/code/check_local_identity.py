"""Verify the polynomial divergence identity for the eight-vertex matrix."""

from collections import Counter


def multiply(*polynomials):
    result = {(0, 0, 0, 0): 1}
    for polynomial in polynomials:
        terms = Counter()
        for first, a in result.items():
            for second, b in polynomial.items():
                terms[tuple(x + y for x, y in zip(first, second))] += a * b
        result = terms
    return result


def term(coefficient, a=0, b=0, c=0, d=0):
    return {(a, b, c, d): coefficient}


def paths(state, left, right, weights):
    mask = (1 << left) | (1 << right)
    bits = state & mask
    a, b, c, d = weights
    if bits in (0, mask):
        return ((state, a), (state ^ mask, d))
    return ((state, b), (state ^ mask, c))


def verify():
    r = [term(1, a=1), term(1, b=1), term(1, c=1), term(1, d=1)]
    delta = term(1, a=2) | term(1, b=2) | term(-1, c=2) | term(-1, d=2)
    h = [delta, {m: -coefficient for m, coefficient in delta.items()},
         term(4, a=1, b=1), term(4, c=1, d=1)]
    derivative = [
        term(2, a=1, b=2) | term(-2, a=3) | term(-2, a=1, c=2) | term(2, a=1, d=2),
        term(2, b=3) | term(-2, a=2, b=1) | term(2, b=1, c=2) | term(-2, b=1, d=2),
        term(4, b=2, c=1) | term(-4, a=2, c=1),
        {},
    ]
    first, second, bond = (0, 1, r), (0, 2, r), (1, 2, h)
    first_dot, second_dot = (0, 1, derivative), (0, 2, derivative)

    for word in range(8):
        entries = [Counter() for _ in range(8)]
        for sign, operators in (
            (1, (second, first, bond)),
            (-1, (bond, second, first)),
            (1, (second, first_dot)),
            (-1, (second_dot, first)),
        ):
            branches = [(word, ())]
            for operator in operators:
                branches = [
                    (target, coefficients + (weight,))
                    for state, coefficients in branches
                    for target, weight in paths(state, *operator)
                ]
            for target, coefficients in branches:
                for monomial, coefficient in multiply(*coefficients).items():
                    entries[target][monomial] += sign * coefficient
        assert all(not any(entry.values()) for entry in entries), word
    print("All 64 entries agree coefficientwise in Z[a,b,c,d].")


if __name__ == "__main__":
    verify()
