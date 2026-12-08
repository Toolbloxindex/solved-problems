"""Independent exact stress tests for the two estimates in Section 4."""

from collections import defaultdict
from fractions import Fraction


def basis_action(observable, index, sites):
    """Apply a sum of unnormalized one-site Pauli operators to a bit vector."""
    if observable == 'Z':
        yield index, sites - 2 * index.bit_count()
    else:
        for site in range(sites):
            yield index ^ (1 << site), 1


def first_moment(word, sites):
    vector = {0: 1}
    for observable in reversed(word):
        result = defaultdict(int)
        for index, coefficient in vector.items():
            for target, entry in basis_action(observable, index, sites):
                result[target] += coefficient * entry
        vector = result
    return vector[0]


def second_moment_trace(word, sites, left_weight, right_weight):
    density = {(0, 0): 1}
    for observable in reversed(word):
        result = defaultdict(int)
        for (row, column), coefficient in density.items():
            for target, entry in basis_action(observable, row, sites):
                result[target, column] += left_weight * coefficient * entry
            for target, entry in basis_action(observable, column, sites):
                result[row, target] += right_weight * coefficient * entry
        density = result
    return sum(value for (row, column), value in density.items() if row == column)


def trace_control():
    # The left/right multipliers can be independent indeterminates for this identity.
    left_weight, right_weight = 2, 3
    combined = (left_weight + right_weight)**3
    words = ('XXZ', 'XZX', 'ZXX')
    for sites in (1, 2, 4, 8, 16):
        first = [first_moment(word, sites) for word in words]
        second = [second_moment_trace(word, sites, left_weight, right_weight)
                  for word in words]
        assert first == [sites**2, sites * (sites - 2), sites**2]
        discrepancies = [actual - combined * expected
                         for actual, expected in zip(second, first)]
        assert discrepancies == [0, 120 * sites, -120 * sites]
        assert sum(second) == combined * sum(first)
    print('Noncommuting same-group trace: ordered discrepancy 120/m^2 and exact symmetrized identity (5 sizes)')


def endpoint_control():
    # R has 1/(j-i) above the diagonal, so its spectrum is zero. Compute the
    # all-ones Rayleigh quotient of the Hermitian part by independent row sums.
    previous_quotient = 0
    for dimension in (2, 4, 8, 16, 32, 64):
        quotient = sum(Fraction(1, column - row)
                       for row in range(dimension)
                       for column in range(row + 1, dimension)) / dimension
        lower_bound = sum(Fraction(1, distance) for distance in range(1, dimension))
        lower_bound -= Fraction(dimension - 1, dimension)
        assert quotient == lower_bound and quotient > previous_quotient
        previous_quotient = quotient
    print('Nonnormal endpoint stress: nilpotent spectrum and growing exact Hermitian Rayleigh quotient (6 sizes)')


if __name__ == '__main__':
    trace_control()
    endpoint_control()
