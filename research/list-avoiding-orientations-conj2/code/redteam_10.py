"""Direct signed orientation sums, with no imports from the author replay."""
from itertools import combinations
from math import factorial


def coefficient(edges, score):
    if sum(score) != len(edges):
        return 0
    demand = list(score)

    def visit(i):
        if i == len(edges):
            return 1
        u, v = edges[i]
        total = 0
        for tail, sign in ((u, 1), (v, -1)):
            if demand[tail]:
                demand[tail] -= 1
                total += sign * visit(i + 1)
                demand[tail] += 1
        return total

    return visit(0)


for m in range(2, 5):
    pairs = {(v, v + 1) for v in range(0, 2 * m, 2)}
    edges = tuple(e for e in combinations(range(2 * m), 2) if e not in pairs)
    score = [m - 1] * (2 * m)
    assert abs(coefficient(edges, score)) == factorial(m)
    for u, v in sorted(pairs):
        for z in (u, v):
            raised = score.copy()
            raised[z] += 1
            assert abs(coefficient(edges + ((u, v),), raised)) == factorial(m - 1)
    raised = score.copy()
    raised[0] += 1
    raised[2] += 1
    assert coefficient(edges + ((0, 1), (2, 3)), raised) == 0
    print(f"order {2*m}: uniform and all single restorations pass; double cancels")

# At the two-edge-connectivity boundary, one odd near-complete shore
# requires a selected edge whose opposite endpoint has zero demand.
a = tuple(e for e in combinations(range(5), 2) if e != (3, 4))
cut = ((0, 5), (1, 6), (2, 7))
# Make vertex 5 a degree-two port, while keeping connectivity >= 2.
b = ((5, 6), (6, 7), (7, 8), (6, 8))
edges = a + b + cut
degrees = [sum(v in e for e in edges) for v in range(9)]
assert degrees[5] == 2
minimum = min(
    sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges)
    for mask in range(1, (1 << 9) - 1)
)
assert minimum == 2
s_b = sum(d % 2 for d in degrees[5:])
assert minimum == max(2, s_b + 4 - 5)
p = [(d - 1) // 2 for d in degrees]
# Try spanning subgraphs directly, prioritizing those retaining (0, 5).
witness = next(
    (subgraph, c)
    for subgraph in combinations(edges, sum(p))
    if (0, 5) in subgraph and (c := coefficient(subgraph, p))
)
print(f"selected zero-demand port: lambda={minimum}, s_B={s_b}, p={p}, witness={witness}")
