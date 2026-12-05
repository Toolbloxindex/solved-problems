"""Independent rank-eight audit. Run from the campaign directory."""

import json
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path


# A side contributes at most k selected vertices, topped up by two-edge hits
# in any sides. Test its size multiplicities against all such choices.
def pair_cap(n, max_degree, budget, min_degree=None, max_occurrences=None):
    best = -1
    for counts in product(*(range(n // d + 1) for d in range(2, max_degree + 1))):
        used = sum(d * count for d, count in enumerate(counts, 2))
        if used > n:
            continue
        degrees = [d for d, count in enumerate(counts, 2) for _ in range(count)]
        if min_degree is not None and not any(d >= min_degree for d in degrees):
            continue
        if max_occurrences is not None and degrees.count(max_degree) > max_occurrences:
            continue
        degrees = sorted(degrees + [1] * (n - used), reverse=True)
        if any(sum(degrees[:k]) + 2 * (budget - k) >= n
               for k in range(min(budget, len(degrees)) + 1)):
            continue
        best = max(best, sum(comb(d, 2) for d in degrees))
    return best


def check_pair_caps():
    residual = {
        9: 8 * pair_cap(9, 2, 4),
        11: 8 * pair_cap(11, 2, 5),
        12: 8 * pair_cap(12, 3, 5),
        13: max(8 * pair_cap(13, 3, 5),
                7 * pair_cap(13, 3, 5) + pair_cap(13, 4, 5, 4, 1)),
        14: 8 * pair_cap(14, 3, 5),
    }
    main = {n: 8 * pair_cap(n, 4, 6) for n in range(13, 20)}
    assert list(residual.values()) == [32, 40, 56, 73, 88]
    assert list(main.values()) == [48, 64, 88, 104, 128, 144, 168]
    for caps in (residual, main):
        for n, cap in caps.items():
            assert cap < comb(n, 2)
            print(f"pair cap: n={n}, capacity={cap}, needed={comb(n, 2)}")
    for n in range(13, 20):
        for block_size in range(5, n + 1):
            assert 0 <= n - block_size <= 14
    assert 8 * pair_cap(20, 4, 6) == 184 < comb(20, 2)


def check_triples():
    # Fix a first triple. At each of its three vertices the other triples
    # induce a matching of pairs among the seven outside vertices.
    pairs = [frozenset(pair) for pair in combinations(range(7), 2)]
    matchings = [matching for size in range(4) for matching in combinations(pairs, size)
                 if len(frozenset().union(*matching)) == 2 * size]
    assert len(matchings) == 232
    compatible = [set() for _ in matchings]
    for i, left in enumerate(matchings):
        for j, right in enumerate(matchings):
            if all(len(x & y) == 1 for x in left for y in right):
                compatible[i].add(j)
    unions = [frozenset().union(*matching) for matching in matchings]
    counts = Counter()
    largest_unions = {"star": 0, "nonstar": 0}
    for i, neighbors in enumerate(compatible):
        for j in neighbors:
            for k in neighbors & compatible[j]:
                counts[1 + sum(len(matchings[s]) for s in (i, j, k))] += 1
                kind = "star" if sum(bool(s) for s in (i, j, k)) <= 1 else "nonstar"
                size = 3 + len(unions[i] | unions[j] | unions[k])
                largest_unions[kind] = max(largest_unions[kind], size)
    assert sum(counts.values()) == 9514
    assert largest_unions == {"star": 9, "nonstar": 7}
    print(f"anchored triple families: {dict(sorted(counts.items()))}")
    print(f"largest triple unions: {largest_unions}")


def exact_cover_number(rows):
    universe = (1 << len(rows)) - 1
    masks = set()
    for column in zip(*rows, strict=True):
        for label in set(column):
            masks.add(sum(1 << i for i, value in enumerate(column) if value == label))
    # Only the inclusion-maximal incidence masks are needed for cover size.
    vertices = tuple(sorted((m for m in masks if not any(m != other and m & other == m
                                                         for other in masks)),
                            key=lambda m: (-m.bit_count(), m)))

    @cache
    def subset_cover(start, left, uncovered):
        if uncovered == 0:
            return ()
        if left <= 0 or start == len(vertices):
            return None
        gains = sorted(((m & uncovered).bit_count() for m in vertices[start:]), reverse=True)
        if sum(gains[:left]) < uncovered.bit_count():
            return None
        mask = vertices[start]
        if mask & uncovered:
            tail = subset_cover(start + 1, left - 1, uncovered & ~mask)
            if tail is not None:
                return (mask,) + tail
        return subset_cover(start + 1, left, uncovered)

    for budget in range(1, len(rows) + 1):
        cover = subset_cover(0, budget, universe)
        if cover is not None:
            union = 0
            for mask in cover:
                union |= mask
            assert union == universe and len(cover) == budget
            return budget
    raise AssertionError("every row has a vertex")


def check_witnesses():
    controls = json.loads(Path("data/controls.json").read_text())
    for name, expected in (("rank6_linear13", {1: 78}), ("rank6_abw13", {1: 75, 2: 3})):
        rows = controls[name]["rows"]
        assert len(rows) == len(set(rows)) == 13 and {len(row) for row in rows} == {6}
        agreements = Counter(sum(x == y for x, y in zip(a, b, strict=True))
                             for a, b in combinations(rows, 2))
        assert agreements == expected and exact_cover_number(rows) == 5
        print(f"{name}: intersections={dict(sorted(agreements.items()))}, tau=5")
    for name in ("rank8_plane22", "rank8_h38_22"):
        rows = controls[name]["rows"]
        assert len(rows) == len(set(rows)) == 22 and {len(row) for row in rows} == {8}
        assert all(sum(x == y for x, y in zip(a, b, strict=True)) == 1
                   for a, b in combinations(rows, 2))
        assert exact_cover_number(rows) == 7
        assert exact_cover_number(rows[1:]) == 6
        print(f"{name}: all 231 pairs have unique intersection, tau=7, first-row deletion tau=6")


if __name__ == "__main__":
    check_pair_caps()
    check_triples()
    check_witnesses()
