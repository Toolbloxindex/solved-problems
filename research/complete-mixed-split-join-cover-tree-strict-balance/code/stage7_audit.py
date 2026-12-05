#!/usr/bin/env python3
"""Replay the exact mixed-incidence short-arm certificate."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact import count


@dataclass(frozen=True)
class Arm:
    length: int
    terminal: int
    inner: int
    outer: int

    def cutoff(self, opposite_inner):
        m = self.terminal + self.inner + self.length + 1
        if self.terminal == 1:
            c = Fraction(self.inner + 1, self.inner + self.length + 1)
            ratio = c / (2 * (c - Fraction(1, 3)))
        else:
            ratio = Fraction(6 * (self.inner + 1), 5 * self.inner)
        cap = (opposite_inner + 1) * m * ratio - m - 1
        return cap.numerator // cap.denominator


@cache
def shuffles(p, q, r, d):
    """Two chain interleavings in which rank p+1 precedes rank r+1."""
    all_shuffles = comb(p + q + r + d + 2, p + q + 1)
    reverse = sum(comb(p + r + d + 1 - k, p) * comb(q + k, q)
                  for k in range(d + 1))
    return all_shuffles - reverse


def moment(left, right, power):
    """Unnormalized integral for the left ratio to the given power."""
    total = 0
    for i in range(left.terminal - power + 1):
        p = left.inner + left.terminal - i
        q = left.outer + left.length + i
        li = comb(left.terminal - power, i) * factorial(p) * factorial(left.length + i - 1)
        for j in range(right.terminal + 1):
            r = right.outer + right.length + j
            d = right.inner + right.terminal - j
            rj = comb(right.terminal, j) * factorial(d) * factorial(right.length + j - 1)
            total += li * rj * shuffles(p, q, r, d)
    return total


@cache
def arm_profile(length, terminal, inner):
    """Count local extensions by the rank at the central edge."""
    path_size = inner + length
    width = path_size + terminal
    profiles = [[0, 0, 0] for _ in range(width + 1)]
    for graft in combinations(range(1, width + 1), terminal):
        path = [rank for rank in range(1, width + 1) if rank not in graft]
        s_rank = path[inner]
        row = profiles[s_rank]
        if terminal == 1:
            row[0] += 1
            row[1] += graft[0] < s_rank
        else:
            x_rank = path[inner + 1]
            row[0] += 3
            row[1] += 3 * (x_rank < graft[3])
            # The upper label of the two-chain has local rank 2, 3, 3
            # in the three extensions of the four-point graft.
            row[2] += (graft[1] < x_rank) + 2 * (graft[2] < x_rank)
    return tuple((rank, *row) for rank, row in enumerate(profiles) if row[0])


@cache
def merge(n_left, n_right, s_rank, t_rank):
    """Count merges by the number of left labels before the right endpoint."""
    total = comb(n_left + n_right, n_left)
    forbidden = sum(
        comb(t_rank - 1 + j, j) * comb(n_right - t_rank + n_left - j, n_left - j)
        for j in range(s_rank)
    )
    return total - forbidden


def rank_counts(left, right):
    left_order = left.inner + left.length + left.terminal + 1 + left.outer
    right_order = right.inner + right.length + right.terminal + 1 + right.outer
    pr_left = arm_profile(left.length, left.terminal, left.inner)
    pr_right = arm_profile(right.length, right.terminal, right.inner)
    total = left_first = left_second = right_first = right_second = 0
    for (s, l0, l1, l2), (t_dual, r0, r1, r2) in product(pr_left, pr_right):
        ways = merge(left_order, right_order, s, right_order + 1 - t_dual)
        total += ways * l0 * r0
        left_first += ways * l1 * r0
        left_second += ways * l2 * r0
        right_first += ways * l0 * r1
        right_second += ways * l0 * r2
    return total, (left_first, left_second), (right_first, right_second)


def compare_integrals(left, right, total, l_counts, r_counts):
    """Use a separate exact order-polytope integration on the same data."""
    norm = moment(left, right, 0)
    four = int(left.terminal == 4) + int(right.terminal == 4)
    scale = factorial(left.inner) * factorial(right.inner) * 8 ** four
    assert scale * total == norm
    for a, b, (first, second) in ((left, right, l_counts), (right, left, r_counts)):
        m1 = moment(a, b, 1)
        if a.terminal == 1:
            assert scale * first == m1
        else:
            m2, m3, m4 = (moment(a, b, j) for j in range(2, 5))
            fourth = norm + m1 + m2 + m3 + m4
            assert 5 * scale * first == 5 * norm - fourth
            assert 15 * scale * second == 10 * (norm + m1 + m2) - 3 * fourth


def necessary(arm, total, counts):
    first, second = counts
    if arm.terminal == 1:
        return 3 * first == total
    return 3 * first >= 2 * total and 3 * second >= 2 * total


def diagram(left, right):
    """Graph at a one-edge center. Use chains for the size-only grafts."""
    n = 4
    s, h, v, u = range(n)
    edges = [(s, h)]
    observed = []

    for arm, inner, terminal, flip in ((left, s, v, False), (right, h, u, True)):
        arm_edges = []
        last = inner
        middle = None
        if arm.length == 2:
            middle = n
            arm_edges.append((last, middle))
            n += 1
            last = middle
        arm_edges.append((last, terminal))
        previous = inner
        for _ in range(arm.inner):
            arm_edges.append((n, previous))
            previous = n
            n += 1
        previous = terminal
        for _ in range(arm.outer):
            arm_edges.append((previous, n))
            previous = n
            n += 1
        if arm.terminal == 1:
            arm_edges.append((n, terminal))
            observed.append(((n, inner), middle, None, None))
            n += 1
        else:
            lo, hi, isolated, top = range(n, n + 4)
            arm_edges += [(lo, hi), (hi, top), (isolated, top), (top, terminal)]
            observed.append((None, middle, top, hi))
            n += 4
        edges.extend((y, x) if flip else (x, y) for x, y in arm_edges)
    return n, tuple(edges), observed


def crosscheck():
    fixtures = []
    for length, left_size, right_size in ((1, 1, 1), (1, 1, 4), (2, 1, 1), (2, 1, 4), (2, 4, 4)):
        for extra in range(3):
            li = (length == 2) + extra
            ri = 1 + extra
            left = Arm(length, left_size, li, extra)
            right = Arm(2, right_size, ri, 2 - extra)
            fixtures.append((left, right))
    for left, right in fixtures:
        n, edges, observations = diagram(left, right)
        total = count(n, edges)
        rank_total, l_counts, r_counts = rank_counts(left, right)
        assert rank_total == total
        for flipped, arm, counts, (pair, x, z, hi) in (
                (False, left, l_counts, observations[0]), (True, right, r_counts, observations[1])):
            def recount(pair):
                relation = tuple(reversed(pair)) if flipped else pair
                return count(n, edges + (relation,))

            if arm.terminal == 1:
                assert recount(pair) == counts[0]
            else:
                assert recount((x, z)) == counts[0]
                assert recount((hi, x)) == counts[1]
        compare_integrals(left, right, total, l_counts, r_counts)
    print(f'independent imposed-relation recount agreed on {len(fixtures)} diagrams')


def certify():
    survivors = []
    left_only = []
    print('left_length,left_terminal,right_terminal,grid,pass_left,pass_both,max_order')
    for length, left_size, right_size in ((1, 1, 1), (1, 1, 4), (2, 1, 1), (2, 1, 4), (2, 4, 4)):
        grid = passed_left = passed_both = max_order = 0
        for a, d in product((0,) if length == 1 else range(1, 4), range(1, 4)):
            e_max = Arm(length, left_size, a, 0).cutoff(d)
            b_max = Arm(2, right_size, d, 0).cutoff(a)
            for e, b in product(range(e_max + 1), range(b_max + 1)):
                left = Arm(length, left_size, a, e)
                right = Arm(2, right_size, d, b)
                grid += 1
                max_order = max(max_order, 4 + length + left_size + right_size + a + d + e + b)
                norm, l_counts, r_counts = rank_counts(left, right)
                assert norm > 0
                compare_integrals(left, right, norm, l_counts, r_counts)
                if necessary(left, norm, l_counts):
                    passed_left += 1
                    if necessary(right, norm, r_counts):
                        passed_both += 1
                        survivors.append((left, right))
                    else:
                        left_only.append((left, right, norm, l_counts, r_counts))
            shuffles.cache_clear()
            merge.cache_clear()
        print(length, left_size, right_size, grid, passed_left, passed_both, max_order, sep=',', flush=True)
    for left, right, total, l_counts, r_counts in left_only:
        n, edges, observations = diagram(left, right)
        _, x, z, _ = observations[1]
        assert count(n, edges) == total
        assert count(n, edges + ((z, x),)) == r_counts[0]
        assert total < 3 * r_counts[0] < 2 * total
        params = (left.inner, right.inner, left.outer, right.outer)
        print(f'one-sided survivor (a,d,e,b)={params} e(P)={total} left={l_counts} right={r_counts}')
    print(f'independent imposed-relation recount agreed on {len(left_only)} one-sided survivors')
    for left, right in survivors:
        print(left, right)
    return survivors


def outside_range_witness():
    left = right = Arm(2, 4, 1, 0)
    n, edges, observations = diagram(left, right)
    _, x, z, _ = observations[0]
    total, l_counts, _ = rank_counts(left, right)
    assert count(n, edges) == total
    assert count(n, edges + ((x, z),)) == l_counts[0]
    assert total < 3 * l_counts[0] < 2 * total
    print(f'outside-census witness n={n} x={x} z={z} x_before_z={l_counts[0]} total={total}')


if __name__ == '__main__':
    crosscheck()
    if certify():
        raise SystemExit('Residual survivors require additional comparisons.')
    outside_range_witness()
