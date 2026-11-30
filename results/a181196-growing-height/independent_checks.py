"""Exact finite checks of cell-order cuts, recovery, and transport arithmetic."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, isqrt, prod


def predecessor_masks(rows, width, restricted):
    directions = [(0, 1), (1, 0)]
    if restricted:
        directions += [(1, 1), (1, -1)]
    predecessors = [0] * (rows * width)
    for i in range(rows):
        for j in range(width):
            for di, dj in directions:
                ni, nj = i + di, j + dj
                if 0 <= ni < rows and 0 <= nj < width:
                    predecessors[ni * width + nj] |= 1 << (i * width + j)
    return predecessors


def ideals_by_rank(predecessors):
    """Count ideal chains forward and backward using literal cell edges."""
    n = len(predecessors)
    full = (1 << n) - 1
    layers = [{0: 1}] + [{} for _ in range(n)]
    moves = {}
    for depth, layer in enumerate(layers[:-1]):
        following = layers[depth + 1]
        for ideal, histories in layer.items():
            remaining = full ^ ideal
            successors = []
            while remaining:
                cell = remaining & -remaining
                remaining ^= cell
                required = predecessors[cell.bit_length() - 1]
                if required & ideal == required:
                    successor = ideal | cell
                    successors.append(successor)
                    following[successor] = following.get(successor, 0) + histories
            moves[ideal] = successors
    suffix = {full: 1}
    for layer in reversed(layers[:-1]):
        for ideal in layer:
            suffix[ideal] = sum(suffix[successor] for successor in moves[ideal])
    return layers, suffix


def rectangle_control(rows, width):
    total_cells = rows * width
    hook = factorial(total_cells) * prod(
        Q(factorial(j), factorial(width + j)) for j in range(rows)
    )
    _, ordinary_suffix = ideals_by_rank(predecessor_masks(rows, width, False))
    assert ordinary_suffix[0] == hook
    layers, suffix = ideals_by_rank(predecessor_masks(rows, width, True))
    tableaux = suffix[0]
    normalize = Q(4 ** comb(rows, 2), 2 ** total_cells) / hook
    common = Q(4 ** comb(rows, 2) * prod(
        comb(width + j, j) for j in range(rows)
    ), 2 ** total_cells)

    all_mass = strict_mass = Q(0)
    strict_cuts = set()
    row_mask = (1 << width) - 1
    for rank, layer in enumerate(layers):
        for ideal, prefix in layer.items():
            lengths = tuple(
                ((ideal >> (i * width)) & row_mask).bit_count() for i in range(rows)
            )
            assert tuple(sorted(lengths, reverse=True)) == lengths
            weight = normalize * comb(total_cells, rank) * prefix * suffix[ideal]
            all_mass += weight
            if len(set(lengths)) == rows:
                strict_mass += weight
                strict_cuts.add(lengths)
                predicted = common * prod(comb(width, x) for x in lengths)
                predicted *= prod(
                    Q((x - y) ** 2, (x + y) * (2 * width - x - y))
                    for x, y in combinations(lengths, 2)
                )
                assert weight == predicted
            else:
                assert lengths[0] == width or lengths[-1] == 0
                assert all(x != y or x in (0, width) for x, y in zip(lengths, lengths[1:]))

    assert len(strict_cuts) == comb(width + 1, rows)
    assert all_mass == 4 ** comb(rows, 2) * tableaux / hook
    tied_mass = all_mass - strict_mass
    if rows > 1:
        last_layers, last_suffix = ideals_by_rank(predecessor_masks(rows - 1, width, True))
        assert last_layers[-1][(1 << ((rows - 1) * width)) - 1] == last_suffix[0]
        unnormalized_bound = Q(
            2 * comb(total_cells, width) * last_suffix[0], 2 ** width
        )
        assert tied_mass <= 4 ** comb(rows, 2) * unnormalized_bound / hook
    return tableaux, strict_mass, tied_mass


def capped_recovery():
    """Test rounding and cardinality repair with a saturated interval at zero."""
    def mass(x):
        return min(x, Q(1, 16)) + max(Q(0), min(x, Q(1, 2)) - Q(1, 4)) / 4

    def floor(x):
        return x.numerator // x.denominator

    for n in (129, 256, 511):
        cumulative = [floor(n * mass(Q(j, n))) for j in range(n + 1)]
        jumps = [end - start for start, end in zip(cumulative, cumulative[1:])]
        assert all(jump in (0, 1) for jump in jumps)
        original = [j for j, jump in enumerate(jumps) if jump]
        assert len(original) == n // 8
        for target in (n // 8 - isqrt(n), n // 8, n // 8 + isqrt(n)):
            missing = [j for j in range(n + 1) if j not in original]
            extra = max(0, target - len(original))
            sites = original[:target] + missing[:extra]
            assert len(set(sites)) == target
            tolerance = Q(1 + abs(target - len(original)), n)
            test_points = {Q(j, n) for j in range(n + 1)} | {Q(1, 16), Q(1, 4), Q(1, 2)}
            for x in test_points:
                for count in (sum(j < n * x for j in sites), sum(j <= n * x for j in sites)):
                    assert abs(Q(count, n) - mass(x)) <= tolerance


def quartic_transport():
    # Even semicircle moments are Catalan numbers divided by powers of four.
    m2, m4, m6 = (Q(comb(2 * k, k), (k + 1) * 4 ** k) for k in (1, 2, 3))
    a, b = Q(1, 12), -Q(1, 3)
    assert (2 * b - 4 * a + 1, -4 * b - Q(4, 3)) == (0, 0)
    log_term = -(a * a + 4 * a * b * m2 + b * b * (2 * m4 + 3 * m2 * m2)) / 2
    field_term = -2 * (a * a * m2 + 2 * a * b * m4 + b * b * m6)
    tilt_term = 2 * a * m2 + (2 * b - Q(16, 3) * a) * m4 - Q(16, 3) * b * m6
    assert (log_term, field_term, tilt_term) == (-Q(1, 72), -Q(1, 144), Q(1, 24))
    second_order = log_term + field_term + tilt_term
    energy_term = Q(1, 4) * (2 * m4 + 6 * m2 * m2) - Q(32, 15) * m6
    quartic = -Q(1, 24) + energy_term + second_order
    assert (second_order, quartic) == (Q(1, 48), -Q(1, 32))
    return second_order, quartic


if __name__ == "__main__":
    cases = [(r, n) for n in range(2, 9) for r in range(1, min(n + 1, 4) + 1)]
    cases += [(2, 16), (3, 24)]
    witnesses = {size: rectangle_control(*size) for size in cases}
    print(f"{len(witnesses)} literal cell posets match each strict-cut weight and the deletion bound.")
    for size in ((2, 3), (3, 4), (2, 16)):
        tableaux, strict, tied = witnesses[size]
        print(
            f"{size}: count={tableaux}, strict={strict}, tied={tied}, "
            f"tie probability={tied / (strict + tied)}"
        )
    assert witnesses[(3, 4)] == (29, Q(771, 224), Q(4253, 7392))
    threshold = Q(4 * 9 ** 9 * 64, 2 ** 8 * 8 ** 8 * 63)
    assert threshold == Q(43046721, 117440512) < 1
    print("exp(8G(1/8)) =", threshold)
    capped_recovery()
    print("Saturated half-rank recovery checked at three meshes with both cardinality adjustments.")
    print("Transport coefficient and final quartic coefficient:", *quartic_transport())
    print("PASS")
