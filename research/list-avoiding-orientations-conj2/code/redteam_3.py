"""Independent boundary and certificate checks for the symmetric cut."""

from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import re


def connected(order, edges):
    reached = {0}
    while True:
        grown = reached | {v for u, v in edges if u in reached} | {
            u for u, v in edges if v in reached
        }
        if grown == reached:
            return len(reached) == order
        reached = grown


def hall_deficit(order, edges, demand):
    endpoints = [(1 << u) | (1 << v) for u, v in edges]
    weights = [q + 1 if q else 0 for q in demand]
    return max(
        sum(w for i, w in enumerate(weights) if subset & (1 << i))
        - sum(bool(subset & edge) for edge in endpoints)
        for subset in range(1 << order)
    )


def boundary_check():
    counts = Counter()
    for n in range(2, 6):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            host = [edge for i, edge in enumerate(possible) if mask & (1 << i)]
            if not connected(n, host):
                continue
            for u, v in possible:
                edges = host + [(a + n, b + n) for a, b in host] + [(u, n + v), (v, n + u)]
                d = [sum(w in edge for edge in edges) for w in range(n)]
                if sum(x % 2 for x in d) > 2:
                    continue
                if any(not connected(2 * n, edges[:i] + edges[i + 1:]) for i in range(len(edges))):
                    continue
                p = [(x - 1) // 2 for x in d]
                if not p[u] and not p[v]:
                    deficit = hall_deficit(2 * n, edges, p + p)
                    counts["both zero", deficit] += 1
                else:
                    for port in (u, v):
                        if p[port]:
                            q = p.copy()
                            q[port] -= 1
                            deficit = hall_deficit(n, host, q)
                            counts["positive port", deficit] += 1
    assert all(deficit <= 1 for _, deficit in counts)
    print("Maximum Hall deficit by marked labelled case:", sorted(counts.items()))


def half_coefficients(edges, target):
    zero = (0,) * len(target)
    coeff = {zero: 1}
    for u, v in edges:
        next_coeff = Counter()
        for score, value in coeff.items():
            for tail, sign in ((u, 1), (v, -1)):
                if score[tail] < target[tail]:
                    new_score = score[:tail] + (score[tail] + 1,) + score[tail + 1:]
                    next_coeff[new_score] += value * sign
        coeff = {score: value for score, value in next_coeff.items() if value}
    return coeff


def coefficient(edges, target):
    if min(target) < 0:
        return 0
    split = len(edges) // 2
    left = half_coefficients(edges[:split], target)
    right = half_coefficients(edges[split:], target)
    return sum(value * right.get(tuple(t - s for t, s in zip(target, score)), 0)
               for score, value in left.items())


def certificate_check():
    lines = Path("data/stage3-gluing.log").read_text().splitlines()
    for line in lines:
        match = re.fullmatch(
            r"(.*) retained (.*) tail mask (\d+) local coefficients (.*) global Eulerian difference (\d+)",
            line,
        )
        assert match
        name, retained, mask, pair, expected = match.groups()
        retained, mask, pair = literal_eval(retained), int(mask), literal_eval(pair)
        n = 7
        host = set(combinations(range(n), 2))
        if "minus" in name:
            host -= {(0, 2), (2, 3), (3, 4), (0, 4)}
        assert len(set(retained)) == len(retained) and set(retained) <= host
        p = tuple((sum(w in e for e in host) + (w < 2) - 1) // 2 for w in range(n))
        tails = [e[(mask >> i) & 1] for i, e in enumerate(retained)]
        q = (p[0] - 1,) + p[1:]
        alternate = (p[0], p[1] - 1) + p[2:]
        assert tuple(tails.count(w) for w in range(n)) == q
        assert (coefficient(retained, q), coefficient(retained, alternate)) == pair
        full = retained + tuple((a + n, b + n) for a, b in retained) + ((0, n + 1), (1, n))
        value = coefficient(full, p + p)
        assert value == -int(expected) == -sum(c * c for c in pair) < 0
        print(name, "direct full graph-polynomial coefficient", value)


if __name__ == "__main__":
    boundary_check()
    certificate_check()
