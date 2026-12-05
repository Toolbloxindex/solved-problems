"""Finite profile replay for the proof, with a second route for the triangle lemma."""

from collections import Counter
from itertools import combinations
from math import comb, factorial, prod
import json
import sys
from time import process_time_ns


def profiles(n, limit):
    if n == 0:
        yield ()
    for first in range(min(n, limit), 0, -1):
        for tail in profiles(n - first, first):
            yield (first,) + tail


def pair_finish(n, chosen, covered):
    return chosen + (n - covered + 1) // 2


def passes_same_side(profile, budget):
    n = sum(profile)
    return all(pair_finish(n, k, sum(profile[:k])) > budget
               for k in range(min(budget, len(profile)) + 1))


def pair_weight(profile):
    return sum(comb(s, 2) for s in profile)


def labeled_count(profile):
    return factorial(sum(profile)) // prod(
        factorial(size) ** number * factorial(number)
        for size, number in Counter(profile).items())


def column_bounds(n, limit, budget, rare_size=None, rare_cap=0):
    domain = list(profiles(n, limit))
    legal = [profile for profile in domain if passes_same_side(profile, budget)]
    pair_values = [max(pair_weight(profile) for profile in legal
                       if (rare_size in profile) == bool(flag))
                   for flag in range(1 + (rare_size is not None))]
    gains = max(0, pair_values[-1] - pair_values[0])
    upper = 8 * pair_values[0] + rare_cap * gains
    result = {
        "indices": n, "max_block": limit, "cover_budget": budget,
        "all_side_profiles": len(domain), "surviving_side_profiles": len(legal),
        "pair_max_without_rare": pair_values[0],
        "max_pairs_eight_sides": upper, "required_pairs": comb(n, 2),
    }
    if rare_size is not None:
        result.update(rare_size=rare_size, rare_cap=rare_cap, pair_max_with_rare=pair_values[1])
    return result


def triangle_families():
    """Normalize one triangle to {0,1,2}, then exhaust compatible additions."""
    first = frozenset(range(3))
    options = [frozenset(triple) for triple in combinations(range(10), 3)
               if len(first.intersection(triple)) == 1]
    histogram = Counter()
    largest_union = 0

    def extend(family, used, remaining):
        nonlocal largest_union
        histogram[len(family)] += 1
        largest_union = max(largest_union, len(used))
        for i, current in enumerate(remaining):
            extend(family + (current,), used | current,
                   [other for other in remaining[i + 1:] if len(other & current) == 1])

    extend((first,), first, options)
    assert largest_union == 9
    return {"counts_by_family_size": dict(histogram), "largest_union": largest_union,
            "total_families": sum(histogram.values())}


def replay():
    baseline = []
    for n, rank, budget, cap in ((13, 6, 4, 5), (18, 8, 6, 7), (19, 8, 6, 7),
                                 (20, 8, 6, 7), (21, 8, 6, 7), (22, 8, 6, 7)):
        domain = list(profiles(n, cap))
        legal = [p for p in domain if passes_same_side(p, budget)]
        baseline.append({"n": n, "r": rank, "all_profiles": len(domain),
                         "legal_profiles": len(legal),
                         "labeled_first_side_partitions": sum(map(labeled_count, legal))})

    low_degree = {n: column_bounds(n, 4, 6) for n in range(13, 20)}
    residual = {
        11: column_bounds(11, 2, 5),
        12: column_bounds(12, 3, 5),
        13: column_bounds(13, 4, 5, rare_size=4, rare_cap=1),
        14: column_bounds(14, 3, 5),
    }
    assert all(leaf["max_pairs_eight_sides"] < leaf["required_pairs"]
               for leaf in [*low_degree.values(), *residual.values()])
    for n in (11, 12, 13):
        assert pair_finish(n, 1, residual[n]["max_block"] + 1) == 5
    assert pair_finish(13, 2, 4 + 4 - 1) == 5
    assert pair_finish(9, 1, 3) == 4
    assert pair_finish(10, 1, 4) == pair_finish(10, 2, 6) == 4
    assert 9 % 2 == 1 and 9 - 1 == 8
    triangles = triangle_families()

    routes = {}
    for n in range(13, 20):
        route = {"max_degree_at_most_4": f"low_degree[{n}]"}
        for degree in (5, 6, 7):
            rest = n - degree
            if rest <= 10:
                assert pair_finish(n, 1, degree) <= 6
                route[degree] = "pair_finish"
            elif rest <= 13:
                route[degree] = f"residual[{rest}]"
            else:
                assert (rest, degree, n) == (14, 5, 19)
                assert (rest - 5, rest - 4) == (9, 10)
                route[degree] = "9/10-index lemmas and residual[14]"
        routes[n] = route

    adjacent = column_bounds(20, 4, 6)
    assert adjacent["max_pairs_eight_sides"] == 184 < 190
    return {"same_side_scaling": baseline, "low_degree": low_degree,
            "residual_pair_caps": residual, "triangle_exhaustion": triangles,
            "exhaustion_routes": routes, "adjacent_20_low_degree_only": adjacent}


def main():
    start = process_time_ns()
    result = replay()
    elapsed = process_time_ns() - start
    print(json.dumps(result, indent=2))
    print(f"certificate process CPU {elapsed / 1e9:.6f} seconds", file=sys.stderr)


if __name__ == "__main__":
    main()
