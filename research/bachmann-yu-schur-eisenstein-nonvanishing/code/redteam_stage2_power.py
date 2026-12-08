"""Recompute scaled Bachmann–Yu transitions from (2.14) and alternants."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod


@cache
def partitions(size, maximum):
    if size == 0:
        return ((),)
    return tuple((part, *rest) for part in range(min(size, maximum), 0, -1)
                 for rest in partitions(size - part, part))


@cache
def alternant_coefficient(exponents, cycles):
    """Coefficient in the Vandermonde times the product of power sums."""
    if not cycles:
        return int(exponents == tuple(range(len(exponents) - 1, -1, -1)))
    total = 0
    for i, exponent in enumerate(exponents):
        reduced = exponent - cycles[0]
        if reduced < 0:
            break
        tail = exponents[i + 1:]
        if reduced in tail:
            continue
        swaps = sum(value > reduced for value in tail)
        position = i + swaps
        updated = exponents[:i] + tail[:swaps] + (reduced,) + exponents[position + 1:]
        total += (-1)**swaps * alternant_coefficient(updated, cycles[1:])
    return total


def character(shape, cycles):
    return alternant_coefficient(tuple(part + len(shape) - 1 - i
                                       for i, part in enumerate(shape)), cycles)


def power_images(maximum):
    bernoulli = [Fraction(1)]
    for n in range(1, 2 * maximum + 1):
        bernoulli.append(-sum(comb(n + 1, j) * bernoulli[j] for j in range(n)) / (n + 1))
    images = [()]
    central = [1]
    for m in range(1, maximum + 1):
        central = [0] + [central[j - 1] + (j * j * central[j] if j < m else 0)
                         for j in range(1, m + 1)]
        constant = -16**m * bernoulli[2*m] / (2 * factorial(2*m))
        images.append(((0, constant),) + tuple(
            (j, Fraction(16**(m - j) * m * factorial(2*j) * central[j], j * factorial(2*m)))
            for j in range(1, m + 1)))
    return images


def transitions(maximum):
    images = power_images(maximum)

    @cache
    def power_product(cycles):
        if not cycles:
            return {(): Fraction(1)}
        result = defaultdict(Fraction)
        for parts, coefficient in power_product(cycles[1:]).items():
            for part, factor in images[cycles[0]]:
                key = tuple(sorted((*parts, part), reverse=True)) if part else parts
                result[key] += coefficient * factor
        return {parts: value for parts, value in result.items() if value}

    @cache
    def centralizer(cycles):
        return prod(part**count * factorial(count) for part, count in Counter(cycles).items())

    def expand(shape):
        result = defaultdict(Fraction)
        size = sum(shape)
        for cycles in partitions(size, size):
            trace = character(shape, cycles)
            if trace:
                weight = Fraction(trace, centralizer(cycles))
                for parts, coefficient in power_product(cycles).items():
                    result[parts] += weight * coefficient
        by_size = defaultdict(list)
        for parts, coefficient in result.items():
            if coefficient:
                by_size[sum(parts)].append((parts, coefficient))
        return by_size

    return expand


def skew_cells(outer, inner):
    padded = inner + (0,) * (len(outer) - len(inner))
    return frozenset((i, j) for i, width in enumerate(outer) for j in range(padded[i], width))


def connected_components(cells):
    remaining = set(cells)
    while remaining:
        boundary = {remaining.pop()}
        component = set(boundary)
        while boundary:
            boundary = {neighbor for i, j in boundary
                        for neighbor in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1))} & remaining
            remaining.difference_update(boundary)
            component.update(boundary)
        yield frozenset(component)


@cache
def tableau_parity(cells):
    if not cells:
        return 1
    return sum(tableau_parity(cells - {(i, j)}) for i, j in cells
               if (i - 1, j) not in cells and (i, j - 1) not in cells) % 2


def check_pair(expansion, outer, inner):
    scaled = sum(coefficient * character(inner, cycles)
                 for cycles, coefficient in expansion[sum(inner)])
    if sum(outer) - sum(inner) == 1:
        (row, column), = skew_cells(outer, inner)
        assert scaled == Fraction(2 * (2 * (column - row) - 1), 3)
    components = tuple(connected_components(skew_cells(outer, inner)))
    w = sum(len(cells).bit_count() for cells in components)
    even = [cells for cells in components if not tableau_parity(cells)]
    normalized = scaled / 2**w
    assert normalized.denominator % 2 == 1 and normalized.numerator % 2 == int(not even), (outer, inner)
    assert all(len(cells) >= 3 for cells in even)
    corners = sum(len(cells) == 3 for cells in even)
    squares = sum(len(cells) == 4 and len({i for i, _ in cells}) == 2
                  and len({j for _, j in cells}) == 2 for cells in even)
    satisfies_second = corners <= 1 and corners + squares == len(even)
    if sum(outer) - sum(inner) <= 4:
        assert satisfies_second, (outer, inner)
    if satisfies_second:
        normalized /= 2**(corners + squares)
        assert normalized.denominator % 2 == 1 and normalized.numerator % 2 == 1, (outer, inner)
    return scaled


def main():
    # Rotated corners with both content parities, a straight corner, a square,
    # mixed and repeated squares, and an excluded two-corner case.
    spot_cases = (
        ((2, 2), (1,)), ((3, 3), (2, 1)), ((2, 1), ()), ((2, 2), ()),
        ((4, 4, 2, 2), (2, 2)), ((4, 4, 2, 1), (2, 2)),
        ((6, 6, 2, 2), (4, 4, 1)), ((4, 3, 2, 1), (2, 2)),
        ((9, 8), (8, 7)), ((9, 8), (7, 7)), ((8, 8), (7, 6)),
    )
    exhaustive = 14
    expand = transitions(max(sum(outer) for outer, _ in spot_cases))
    count = 0
    for size in range(exhaustive + 1):
        for outer in partitions(size, size):
            expansion = expand(outer)
            for weight in range(size + 1):
                for inner in partitions(weight, weight):
                    contained = len(inner) <= len(outer) and all(a <= b for a, b in zip(inner, outer))
                    if contained:
                        check_pair(expansion, outer, inner)
                        count += 1
    print(f"Checked {count} inclusions through outer size {exhaustive}.", flush=True)
    for outer, inner in spot_cases:
        print(outer, inner, check_pair(expand(outer), outer, inner), flush=True)


if __name__ == '__main__':
    main()
