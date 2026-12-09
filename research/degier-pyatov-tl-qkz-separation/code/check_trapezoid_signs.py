"""Exact pointwise orbit-coefficient replay for the Type B trapezoid proof."""

from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb, prod


def tiled_word(size, valley):
    """Compute source contents from tile predecessors, in action order."""
    contents = {}
    for i in range(size):
        for height in range(abs(i - valley) - 1, size - i - 1, 2):
            contents[i, height] = 0
    for i, height in sorted(contents, key=lambda tile: (tile[1], tile[0])):
        contents[i, height] = 1 + max(contents.get((i - 1, height - 1), 0),
                                      contents.get((i + 1, height - 1), 0))
    return sorted(((i, u) for (i, _), u in contents.items()), key=lambda tile: (-tile[1], tile[0]))


def reflected(point, i):
    if i == 0:
        return (-point[0],) + point[1:]
    return point[:i - 1] + (point[i], point[i - 1]) + point[i + 1:]


def sign_flip(point, a):
    return point[:a] + (-point[a],) + point[a + 1:]


def orbit_key(point, prefix):
    return tuple(sorted(point[:prefix])) + point[prefix:]


def run(prime, root, omega, delta, sample):
    def inverse(x):
        return pow(x % prime, -1, prime)

    unit = inverse(pow(root, 2, prime) - pow(root, -2, prime))

    @cache
    def bracket(twice_argument):
        return (pow(root, twice_argument, prime) - pow(root, -twice_argument, prime)) * unit % prime

    @cache
    def theta(z):
        return (bracket(2 * z + omega + delta) * bracket(2 * z + omega - delta)
                * inverse(bracket(4 * z) * bracket(2 * omega + 2))) % prime

    @cache
    def boundary_scalar(content):
        nu = omega + content % 2
        return (bracket(content + omega + nu) * bracket(content + omega - nu)
                * inverse(bracket(2 * content) * bracket(2 * omega + 2))) % prime

    @cache
    def gauge(point):
        return prod(bracket(2 * (1 + a - b)) for a, b in combinations(point, 2)) % prime

    @cache
    def source_tile(point, i, u):
        if i == 0:
            return (theta(point[0]) - boundary_scalar(u)) % prime, -theta(point[0])
        d = 2 * (point[i - 1] - point[i])
        return (bracket(d + 2 * u) * inverse(bracket(2 * u) * bracket(d)) % prime,
                -bracket(d + 2) * inverse(bracket(d)) % prime)

    def clean(distribution):
        return {key: value % prime for key, value in distribution.items() if value % prime}

    def direct(point, word, symmetric_prefix):
        expansion = {point: 1}
        for i, u in reversed(word):
            updated = defaultdict(int)
            for evaluation_point, coefficient in expansion.items():
                diagonal, reflection = source_tile(evaluation_point, i, u)
                updated[evaluation_point] += coefficient * diagonal
                updated[reflected(evaluation_point, i)] += coefficient * reflection
            expansion = clean(updated)
        merged = defaultdict(int)
        outside = inverse(gauge(point))
        for evaluation_point, coefficient in expansion.items():
            merged[orbit_key(evaluation_point, symmetric_prefix)] += (
                outside * coefficient * gauge(evaluation_point))
        return clean(merged)

    def v(point, width, a):
        if a >= width:
            return 0
        return prod(bracket(2 * (z - point[a] - 1)) * inverse(bracket(2 * (z - point[a])))
                    for i, z in enumerate(point[:width]) if i != a) % prime

    @cache
    def row_shifts(point, width, content):
        t = content - width + 1
        ratio = bracket(2 * (t - 1)) * inverse(bracket(2 * t)) % prime
        identity = 0
        flips = []
        for a, z in enumerate(point[:width]):
            weight = (v(point, width, a) - ratio * v(point, width - 1, a)) % prime
            mirror_ratio = prod(bracket(2 * (1 - z - w)) * inverse(bracket(2 * (1 + z - w)))
                                for i, w in enumerate(point) if i != a) % prime
            identity += weight * (theta(z) - boundary_scalar(content))
            flips.append(-weight * theta(z) * mirror_ratio % prime)
        return (identity % prime, *flips)

    def composed(point, rows, symmetric_prefix):
        expansion = {point: 1}
        for width, content in reversed(rows):
            updated = defaultdict(int)
            for location, coefficient in expansion.items():
                diagonal, *flips = row_shifts(location, width, content)
                updated[location] += coefficient * diagonal
                for a, flip in enumerate(flips):
                    updated[sign_flip(location, a)] += coefficient * flip
            expansion = clean(updated)
        merged = defaultdict(int)
        for location, coefficient in expansion.items():
            merged[orbit_key(location, symmetric_prefix)] += coefficient
        return clean(merged), expansion

    def permutation_gauge_row(point, width, content):
        def prefactor(values):
            pair_ratios = prod(bracket(2 * (1 + a - b)) * inverse(bracket(2 * (a - b)))
                               for a, b in combinations(values, 2))
            return pair_ratios * prod(map(theta, values)) % prime

        def add_permutation_sum(result, l, multiplier):
            outside = multiplier * prefactor(point[:l]) * inverse(gauge(point))
            for a in range(l):
                moved = (point[a],) + point[:a] + point[a + 1:]
                flipped = reflected(moved, 0)
                inside = (-1) ** a * inverse(prefactor(moved[1:l]))
                result[orbit_key(moved, width)] += outside * inside * gauge(moved)
                result[orbit_key(flipped, width)] -= outside * inside * gauge(flipped)

        t = content - width + 1
        scale = inverse(bracket(2 * t))
        coefficients = defaultdict(int)
        add_permutation_sum(coefficients, width, 1)
        add_permutation_sum(coefficients, width - 1, -bracket(2 * (t - 1)) * scale)
        coefficients[orbit_key(point, width)] -= bracket(2 * content) * scale * boundary_scalar(content)
        return clean(coefficients)

    assert tiled_word(1, 0) == [(0, 1)]
    assert tiled_word(5, 4) == [(0, 5), (1, 4), (2, 3), (3, 2), (4, 1)]
    row_checks = geometry_checks = truncation_checks = maximal_masks = 0
    for size in range(1, len(sample) + 1):
        point = sample[:size]
        for r in range(1, (size + 1) // 2 + 1):
            width = size - r + 1
            tiles = tiled_word(size, size - 2 * r + 1)
            rows = tuple((width - s, size - 2 * s) for s in range(r))
            row_tiles = [(i, c - i) for l, c in rows for i in range(l)]
            for i in range(size):
                for j in range(i, min(i + 2, size)):
                    assert ([tile for tile in tiles if tile[0] in (i, j)]
                            == [tile for tile in row_tiles if tile[0] in (i, j)])
            geometry_checks += 1
            for l, c in rows:
                row_word = [(i, c - i) for i in range(l)]
                expected = direct(point, row_word, l)
                actual, _ = composed(point, ((l, c),), l)
                assert actual == expected, ('row', size, r, l, c)
                assert permutation_gauge_row(point, l, c) == expected, ('gauges', size, r, l, c)
                row_checks += 1
            expected = direct(point, tiles, size)
            actual, point_coefficients = composed(point, rows, size)
            assert actual == expected, ('truncation', size, r)
            masks = [sum(a != b for a, b in zip(point, location)) for location in point_coefficients]
            assert all(count <= r for count in masks)
            assert masks.count(r) == comb(width, r), ('maximal support', size, r)
            truncation_checks += 1
            maximal_masks += masks.count(r)
        gauge.cache_clear()
        source_tile.cache_clear()
        row_shifts.cache_clear()
    print(f'p={prime} sqrt(q)={root} omega={omega} delta={delta} x={sample}')
    print(f'geometry={geometry_checks} rows={row_checks} truncations={truncation_checks} '
          f'maximal_masks={maximal_masks}')


if __name__ == '__main__':
    run(1_000_000_007, 5, 12, 4, (17, 38, 64, 87, 118, 144, 177, 201, 231, 259, 283))
    run(1_000_000_009, 7, 19, 9, (26, -48, 77, -106, 138, -161, -190, 216, -241, 275, 308))
