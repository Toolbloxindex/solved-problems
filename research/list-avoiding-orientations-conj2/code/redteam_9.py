"""Brute-force the stage-nine joining identity without importing writer code."""

from functools import cache
from itertools import combinations, product

N = 5


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def counts(vertices):
    return tuple(vertices.count(v) for v in range(N))


@cache
def coefficients(edges):
    result = {}
    for choices in product((0, 1), repeat=len(edges)):
        score = counts(tuple(edge[i] for edge, i in zip(edges, choices)))
        result[score] = result.get(score, 0) + (-1) ** sum(choices)
    return {score: value for score, value in result.items() if value}


def main():
    left_edges = tuple(combinations(range(3), 2))
    right_edges = ((3, 4),)
    cross_edges = tuple(product(range(3), range(3, 5)))
    checked = shared_head = shared_tail = raised_only = 0
    for cut in subsets(cross_edges):
        for selected in subsets(cut):
            other = tuple(edge for edge in cut if edge not in selected)
            tails = counts(tuple(u for u, _ in selected))
            heads = counts(tuple(v for _, v in selected))
            incoming = counts(tuple(v for _, v in cut))
            for left, right in product(subsets(left_edges), subsets(right_edges)):
                for (a, ca), (b, cb) in product(
                    coefficients(left).items(), coefficients(right).items()
                ):
                    target = tuple(a[i] + b[i] + tails[i] + incoming[i]
                                   - 2 * heads[i] for i in range(N))
                    if min(target) < 0:
                        continue
                    values = []
                    for kept in subsets(selected):
                        increment = counts(tuple(v for _, v in kept))
                        raised = tuple(x + y for x, y in zip(target, increment))
                        values.append(coefficients(left + right + other + kept)
                                      .get(raised, 0))
                    assert sum(values) == (-1) ** len(other) * ca * cb
                    assert any(coefficients(edges).get(target, 0)
                               for edges in subsets(left + right + cut))
                    checked += 1
                    shared_head += max(heads) > 1
                    shared_tail += max(tails) > 1
                    raised_only += not values[0]
    print(f"{checked} exact expansion and retained-subgraph checks")
    print(f"{shared_head} shared-head, {shared_tail} shared-tail, "
          f"{raised_only} zero empty-selection coefficient")


if __name__ == "__main__":
    main()
