"""Independent exact sanity checks for the Stage 2 written proof."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def feasible(rows, variables):
    """Fourier–Motzkin elimination on integer rows (coefficients, RHS)."""
    for _ in range(variables):
        lower = [row for row in rows if row[0] > 0]
        upper = [row for row in rows if row[0] < 0]
        residual = {row[1:] for row in rows if row[0] == 0}
        for left, right in product(lower, upper):
            row = tuple(left[0] * r - right[0] * l
                        for l, r in zip(left[1:], right[1:]))
            divisor = gcd(*row) or 1
            residual.add(tuple(value // divisor for value in row))
        rows = residual
    return all(rhs <= 0 for (rhs,) in rows)


def admits_opposite_signs(generators):
    """Test strict opposite off diagonals with a strictly positive diagonal."""
    n = len(generators)
    nonnegative = {tuple(int(i == j) for j in range(n)) + (0,) for i in range(n)}
    for diagonal, sign in product((0, 3), (-1, 1)):
        tests = ((1, sign), (2, -sign), (diagonal, 1))
        rows = {tuple(mult * g[index] for g in generators) + (1,)
                for index, mult in tests}
        if feasible(rows | nonnegative, n):
            return True
    return False


def columns(network, common_monomial):
    for x, y, dx, dy in network:
        if x and y and common_monomial:
            yield dx, dx, dy, dy
        else:
            if x:
                yield dx, 0, dy, 0
            if y:
                yield 0, dx, 0, dy


def sweep():
    # Each vector has a nonnegative product for the indicated reactant
    # support. A unary flow-like vector can be realized by 2X -> X.
    candidates = [(x, y, dx, dy)
                  for x, y in ((1, 0), (0, 1), (1, 1))
                  for dx, dy in product(range(-1, 2), repeat=2)
                  if (dx or dy) and x + dx >= 0 and y + dy >= 0]
    counts = Counter()
    for size in range(1, 4):
        for network in combinations(candidates, size):
            for common in (False, True):
                counts[common, 'networks'] += 1
                if admits_opposite_signs(tuple(columns(network, common))):
                    counts[common, 'open feasible sign cone'] += 1
                    continue
                if not any((x and dx > 0 or y and dy > 0) and (not common or x + y == 1)
                           for x, y, dx, dy in network):
                    counts[common, 'divergence branch'] += 1
                    continue
                counts[common, 'monotonicity branch'] += 1
                fixed_signs = set()
                for weights in product((1, 2, 4), repeat=size):
                    state_signs = set()
                    for x, y in product((Fraction(1, 2), Fraction(1), Fraction(3)), repeat=2):
                        b = c = 0
                        for (rx, ry, dx, dy), weight in zip(network, weights):
                            # Common mixed monomial x*y. Unary rates use x^2 or y^2.
                            if ry:
                                b += dx * weight * (x if rx else 2 * y)
                            if rx:
                                c += dy * weight * (y if ry else 2 * x)
                        state_signs.add(((b > 0) - (b < 0), (c > 0) - (c < 0)))
                    if not common:
                        fixed_signs.update(state_signs)
                    tested = state_signs if common else fixed_signs
                    assert any(all(b * sign >= 0 and c * sign >= 0 for b, c in tested)
                               for sign in (-1, 1)) or any(
                                   all(pair[i] == 0 for pair in tested) for i in (0, 1)), network
    for group in (False, True):
        print('common monomial' if group else 'independent derivatives',
              {key: count for (mode, key), count in counts.items() if mode == group})


def matrix_witnesses():
    count = 0
    for a, b, c, d in product(range(-4, 5), repeat=4):
        if b * c >= 0 or max(a, d) <= 0:
            continue
        if a <= 0:
            a, b, c, d = d, c, b, a
        off_diagonal_product = -b * c
        epsilon = min(a, Fraction(off_diagonal_product, 1 + abs(d))) / Fraction(4)
        column_scale = epsilon**2 / off_diagonal_product
        x_outflow = a - epsilon / 2
        y_outflow = d * column_scale + epsilon / 2
        diagonal_x = a - x_outflow
        diagonal_y = d * column_scale - y_outflow
        assert min(column_scale, x_outflow, y_outflow) > 0
        assert diagonal_x + diagonal_y == 0
        assert diagonal_x * diagonal_y - b * c * column_scale == 3 * epsilon**2 / 4 > 0
        count += 1
    assert count == 1792
    print(f'{count} exact strict outflow witnesses: passed')


def boundary_cases():
    # A pure unary autocatalyst and a net consuming mixed reaction can
    # have two negative off diagonals. A positive unary cross term then
    # allows one sign to flip before the other.
    mixed = (1, 1, -1, -1)
    autocatalyst = (1, 0, 1, 0)
    assert not admits_opposite_signs(tuple(columns((mixed, autocatalyst), True)))
    opposite_mixed = (1, 1, 1, 1)
    cancelling = (mixed, opposite_mixed, autocatalyst)
    assert not admits_opposite_signs(tuple(columns(cancelling, True)))
    assert admits_opposite_signs(tuple(columns(cancelling, False)))
    converter = (0, 1, 1, 0)
    assert admits_opposite_signs(tuple(columns((mixed, autocatalyst, converter), True)))
    # Exact test of one-sided slope equality, using x^3(1+x^2) and y^2
    # for the two outflows and x^3*y^2 for all mixed reactions.
    for x, y in product(map(Fraction, (1, 2, 5)), repeat=2):
        h = x**3 * y**2
        # Divergence of ((1-x^3-x^5)/h, (1-y^2)/h) by quotient rule.
        divergence = (-(3*x**2 + 5*x**4) - (1-x**3-x**5)*3/x
                      - 2*y - (1-y**2)*2/y) / h
        assert divergence == (-2*x**4 - 3/x - 2/y) / h < 0
    print('competitive boundary, broken sign compatibility, and Dulac equality: passed')


def hopf_blocks():
    # Two planar blocks with the same initial imaginary pair. The first
    # mixed reaction also produces U in the second block.
    base_reactions = [
        ((1, -1, 1, 0), 1, (2, 2, 0, 0)),
        ((0, 1, 0, 0), 1, (0, 2, 0, 0)),
        ((0, 0, 1, -1), 1, (0, 0, 2, 2)),
        ((0, 0, 0, 1), 1, (0, 0, 0, 2)),
    ]
    for mu, damped in ((Fraction(0), False), (Fraction(-1, 4), True),
                       (Fraction(0), True), (Fraction(1, 4), True)):
        reactions = base_reactions[:]
        slopes = (1 + mu, 1 + mu, 4 if damped else 1, 4 if damped else 1)
        inflows = (2, 3, 1, 3)
        for i, (slope, inflow) in enumerate(zip(slopes, inflows)):
            unit = tuple(int(i == j) for j in range(4))
            exponents = tuple(Fraction(slope, 3) * entry for entry in unit)
            assert exponents[i] > 0 and inflow > 0
            reactions.append((unit, inflow, (0, 0, 0, 0)))
            reactions.append((tuple(-entry for entry in unit), 3, exponents))
        assert all(sum(change[i] * rate for change, rate, _ in reactions) == 0
                   for i in range(4))
        jacobian = [[sum(change[i] * rate * powers[j] for change, rate, powers in reactions)
                     for j in range(4)] for i in range(4)]
        assert jacobian[0][2:] == jacobian[1][2:] == [0, 0]
        assert jacobian[2][:2] == [2, 2]
        for start, center in ((0, mu), (2, 3 if damped else 0)):
            a, b = jacobian[start][start:start + 2]
            c, d = jacobian[start + 1][start:start + 2]
            assert a + d == -2 * center and a * d - b * c == center**2 + 3
    print('two coincident imaginary pairs, feedforward coupling, and isolated crossing: passed')


if __name__ == '__main__':
    sweep()
    matrix_witnesses()
    boundary_cases()
    hopf_blocks()
