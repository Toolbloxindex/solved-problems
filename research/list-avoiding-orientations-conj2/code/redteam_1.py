"""Independent boundary controls for the pinned orientation theorem."""
from itertools import combinations, product
from random import Random


def balanced_high_sets(n, edges):
    degree = [sum(v in edge for edge in edges) for v in range(n)]
    high_sets = set()
    for tails in product(*edges):
        out = [tails.count(v) for v in range(n)]
        imbalance = [2 * out[v] - degree[v] for v in range(n)]
        if all(abs(value) <= 1 for value in imbalance):
            high_sets.add(frozenset(v for v in range(n) if imbalance[v] == 1))
    return high_sets


def coefficient(edges, target):
    """Truncated product of (x_u - x_v), accumulating integer coefficients."""
    zero = (0,) * len(target)
    polynomial = {zero: 1}
    for u, v in edges:
        next_polynomial = {}
        for powers, count in polynomial.items():
            for vertex, sign in ((u, 1), (v, -1)):
                if powers[vertex] == target[vertex]:
                    continue
                new = powers[:vertex] + (powers[vertex] + 1,) + powers[vertex + 1:]
                next_polynomial[new] = next_polynomial.get(new, 0) + sign * count
        polynomial = {powers: count for powers, count in next_polynomial.items() if count}
    return polynomial.get(target, 0)


left = tuple(combinations(range(4), 2))
right = tuple(combinations(range(4, 8), 2))
high_sets = balanced_high_sets(8, left + right + ((0, 4),))
odd = (1, 2, 3, 5, 6, 7)
assert all(any(set(pair) <= high for high in high_sets) for pair in combinations(odd, 2))
assert frozenset((1, 2, 3)) not in high_sets
print("Two K4s joined by a bridge: all 15 permitted pairs, same-side triple impossible.")

removed = {(0, 1), (2, 3), (4, 5), (5, 6), (6, 7), (7, 8), (4, 8)}
edges = sorted(set(combinations(range(9), 2)) - removed)
degree = [sum(v in edge for edge in edges) for v in range(9)]
assert len(edges) == 29 and degree == [7] * 4 + [6] * 5
cut = min(sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges)
          for mask in range(1, (1 << 9) - 1))
assert cut == 6
target = (3, 3, 3, 2, 2, 2, 2, 2, 2)
assert sum(target) + len(target) == 30
rng = Random(92631)
for _ in range(200):
    subgraph = sorted(rng.sample(edges, sum(target)))
    value = coefficient(subgraph, target)
    if value:
        print(f"K9 comparison graph: edge connectivity {cut}; exact coefficient {value}.")
        print(subgraph)
        break
else:
    raise AssertionError("No nonzero coefficient found within sample cap.")

assert coefficient([(0, 1), (0, 2), (1, 2)], (1, 1, 1)) == 0
print("Triangle cancellation control passed.")
