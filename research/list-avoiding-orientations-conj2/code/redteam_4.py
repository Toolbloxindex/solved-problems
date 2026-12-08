"""Independent coefficient and cut checks for the Stage 4 review."""

from ast import literal_eval
from collections import defaultdict
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path


def subsets(edges):
    for size in range(len(edges) + 1):
        yield from combinations(edges, size)


def counts(n, edges):
    """Expand the graph polynomial by choosing the tail of each edge."""
    coefficients = defaultdict(int)
    for choices in product((0, 1), repeat=len(edges)):
        score = [0] * n
        for edge, choice in zip(edges, choices):
            score[edge[choice]] += 1
        coefficients[tuple(score)] += (-1) ** sum(choices)
    return coefficients


def forest_components(n, edges):
    labels = list(range(n))
    for u, v in edges:
        first, second = labels[u], labels[v]
        if first == second:
            return None
        labels = [first if label == second else label for label in labels]
    return labels


def root_test(n, host, coefficients):
    tested = positive = 0
    pairs = tuple(combinations(range(n), 2))
    for choices in product((0, 1), repeat=len(host)):
        tails = dict(zip(host, (edge[choice] for edge, choice in zip(host, choices))))
        remaining_pairs = set(pairs)
        minimum = None
        for deleted in subsets(host):
            if minimum is not None and len(deleted) > minimum:
                break
            removed = set(deleted)
            retained = tuple(edge for edge in host if edge not in removed)
            score = tuple(sum(tails[edge] == v for edge in retained) for v in range(n))
            if not coefficients[retained].get(score, 0):
                continue
            minimum = len(deleted)
            labels = forest_components(n, deleted)
            if labels is not None:
                remaining_pairs.difference_update((r, s) for r, s in pairs if labels[r] != labels[s])
            if not remaining_pairs:
                break
        assert minimum is not None and not remaining_pairs, (host, choices, remaining_pairs)
        tested += len(pairs)
        positive += (minimum > 0) * len(pairs)
    return tested, positive


def demand_test(n, host, coefficients):
    support_sizes = list(range(1 << n))
    incident = [sum(mask & ((1 << u) | (1 << v)) != 0 for u, v in host)
                for mask in support_sizes]
    degrees = [incident[1 << v] for v in range(n)]
    witnesses = {score for table in coefficients.values() for score, value in table.items() if value}
    deficits = [0, 0, 0]
    for demand in product(*(range(d + 1) for d in degrees)):
        maximum = 0
        for mask, supply in zip(support_sizes, incident):
            local = [p for v, p in enumerate(demand) if mask & (1 << v)]
            base = sum(local)
            excess = base + sum(p > 0 for p in local) - supply
            if base > supply or excess > 2:
                break
            maximum = max(maximum, excess)
        else:
            assert any(all(a >= b for a, b in zip(score, demand)) for score in witnesses), (host, demand)
            deficits[maximum] += 1
    return deficits


def check_example():
    """Extract the homogeneous coefficient by mixed forward differences."""
    removed = {(0, 1), (2, 3), (4, 5), (5, 6), (6, 7), (7, 8), (4, 8)}
    host = set(combinations(range(9), 2)) - removed
    line = Path("data/stage4-check.log").read_text().splitlines()[-1]
    retained = literal_eval(line.removeprefix("Retained edges: "))
    demand = (3,) * 4 + (2,) * 5
    assert len(set(retained)) == len(retained) == sum(demand) and set(retained) <= host
    weights = [[(-1) ** (p - j) * comb(p, j) for j in range(p + 1)] for p in demand]
    numerator = sum(
        prod(weights[v][x] for v, x in enumerate(point))
        * prod(point[u] - point[v] for u, v in retained)
        for point in product(*(range(p + 1) for p in demand))
    )
    coefficient, remainder = divmod(numerator, prod(map(factorial, demand)))
    assert coefficient == -3 and remainder == 0
    print(f"K9 coefficient from mixed finite differences: {coefficient}")


def main():
    roots = positive_roots = 0
    deficits = [0, 0, 0]
    for n in range(1, 5):
        for host in subsets(tuple(combinations(range(n), 2))):
            coefficients = {retained: counts(n, retained) for retained in subsets(host)}
            tested, positive = root_test(n, host, coefficients)
            roots += tested
            positive_roots += positive
            for index, count in enumerate(demand_test(n, host, coefficients)):
                deficits[index] += count
    print(f"Orders 1–4: {roots} orientation/root-pair checks, {positive_roots} with positive k")
    print(f"Qualifying demands by maximum deficit 0, 1, 2: {deficits}")
    for n, host in (
        (5, tuple(combinations(range(5), 2))),
        (7, ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5))),
        (6, ((0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5))),
    ):
        coefficients = {retained: counts(n, retained) for retained in subsets(host)}
        tested, positive = root_test(n, host, coefficients)
        print(f"Order {n}, {len(host)} edges: {tested} pair checks, {positive} with positive k")
    check_example()


if __name__ == "__main__":
    main()
