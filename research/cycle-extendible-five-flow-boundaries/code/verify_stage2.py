#!/usr/bin/env python3
"""Replay labelled replacement witnesses and compute the incidence rank cap."""

import itertools
import math
import pathlib


N = 12


def cycle_has_flow(values):
    for initial in range(1, 5):
        x = initial
        for value in values:
            x = (x + value) % 5
            if x == 0:
                break
        else:
            if x == initial:
                return True
    return False


def audit_patterns(receipt):
    all_pairs = set()
    sizes = []
    lower_bounds = []
    support_sizes = []
    for line in receipt.read_text().splitlines():
        if not line.startswith("pairs="):
            continue
        fields = dict(field.split("=", 1) for field in line.split())
        pairs = tuple(tuple(map(int, p.split(","))) for p in fields["pairs"].split("/"))
        values = tuple(map(int, fields["witness"]))
        assert len(values) == N and set(values) <= {1, 2, 3, 4}
        assert sum(values) % 5 == 0
        assert len(set(itertools.chain(*pairs))) == 4
        assert all(0 <= i < N for i in itertools.chain(*pairs))
        assert all((values[a] + values[b]) % 5 == 0 for a, b in pairs)
        assert not cycle_has_flow(values)

        orbit = set()
        for sign, shift in itertools.product((-1, 1), range(N)):
            image = tuple(tuple(sorted((sign * i + shift) % N for i in p)) for p in pairs)
            orbit.add(tuple(sorted(image)))
            moved_values = tuple(values[sign * (j - shift) % N] for j in range(N))
            assert not cycle_has_flow(moved_values)
            assert all((moved_values[a] + moved_values[b]) % 5 == 0 for a, b in image)
            removed = set(itertools.chain(*image))
            assert cycle_has_flow([v for j, v in enumerate(moved_values) if j not in removed])

        assert len(orbit) == int(fields["orbit_size"])
        assert all_pairs.isdisjoint(orbit)
        all_pairs.update(orbit)
        sizes.append(len(orbit))
        support_sizes.append(int(fields["bad_orbits"]))
        if "union_rank_lower" in fields:
            lower_bounds.append(int(fields["union_rank_lower"]))

    expected = set()
    for a, b, c, d in itertools.combinations(range(N), 4):
        expected.update((((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))))
    assert all_pairs == expected
    assert len(sizes) == 84 and sum(sizes) == 1485
    print(f"witnesses: {sum(sizes)} labelled templates in {len(sizes)} orbits")
    print(f"reported bad-orbit range: {min(support_sizes)} to {max(support_sizes)}")
    if lower_bounds:
        assert len(lower_bounds) == len(sizes)
        assert min(lower_bounds) > 5697
        print(f"reported union rank lower bounds: {min(lower_bounds)} to {max(lower_bounds)}")


def cycle_lengths(perm):
    unused = set(range(len(perm)))
    while unused:
        i = min(unused)
        length = 0
        while i in unused:
            unused.remove(i)
            length += 1
            i = perm[i]
        yield length


def invariant_dimension(n):
    terminal_cycles = [
        tuple(cycle_lengths([(r + sign * i) % n for i in range(n)]))
        for r, sign in itertools.product(range(n), (-1, 1))
    ]
    numerator = 0
    for perm in itertools.permutations(range(5)):
        color_cycles = tuple(cycle_lengths(perm))
        for degrees in terminal_cycles:
            numerator += math.prod(sum(k for k in color_cycles if ell % k == 0) - 1
                                   for ell in degrees)
    dimension, remainder = divmod(numerator, 240 * n)
    assert remainder == 0
    return dimension


def full_incidence_rank(n):
    return sum((sum(i == x for i, x in enumerate(p)) - 1)**n
               for p in itertools.permutations(range(5))) // 120


def normalized_good_rows(n):
    def proper_colors(k):
        return (k - 1)**n + (k - 1)*(-1)**n

    union = sum((-1)**(j + 1) * math.comb(5, j) * proper_colors(5 - j)
                for j in range(1, 5))
    count, remainder = divmod(union, 20)
    assert remainder == 0
    return count


def orbit_bound(n):
    fixed_sum = 3**n + 3
    for r, sign in itertools.product(range(n), (-1, 1)):
        if (r, sign) == (0, 1):
            continue
        degrees = tuple(cycle_lengths([(r + sign*i) % n for i in range(n)]))
        fixed_sum += 4**len(degrees) * sum(
            all(pow(a, ell, 5) == 1 for ell in degrees) for a in range(1, 5)
        )
    return fixed_sum // (8*n)


def count_good_boundaries(n):
    count = 0
    for middle in itertools.product(range(1, 5), repeat=n - 2):
        last = (-1 - sum(middle)) % 5
        if last and cycle_has_flow((1, *middle, last)):
            count += 1
    return count


if __name__ == "__main__":
    root = pathlib.Path(__file__).resolve().parents[1]
    audit_patterns(root / "data/stage2-pair-rank.txt")
    expected = {8: 62, 9: 151, 10: 539, 11: 1699, 12: 6226}
    for n, cap in expected.items():
        assert invariant_dimension(n) == cap
        print(f"C{n} invariant dimension: {cap}")
    for n in range(1, 25):
        assert full_incidence_rank(n) == (4**n + 10*2**n + 20 + 44*(-1)**n) // 120
    assert full_incidence_rank(12) == 140152
    assert normalized_good_rows(12) == count_good_boundaries(12) == 130813
    print("C12 unaveraged: full rank 140152, independently counted good rows 130813")
    for n in (13, 14):
        assert orbit_bound(n) < invariant_dimension(n)
        print(f"C{n} averaged: good-orbit upper bound {orbit_bound(n)}, "
              f"full rank {invariant_dimension(n)}")
    for n in (15, 16):
        good_numerator = 3**n + 3 + (8*n - 4) * 4**(n//2 + 1)
        assert 4**n > 240*n + 30*good_numerator
        print(f"C{n} averaged: general estimate strict")
