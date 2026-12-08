"""Replay certificates for the three-edge cut theorem."""

from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_stage3 import degrees
from check_stage4 import exact_coefficient
from check_stage5 import max_deficit
from verify import scores, signed_eulerian


def reduced(demand, port):
    return tuple(value - (vertex == port) for vertex, value in enumerate(demand))


def local_rows(edges, demand, ports, required, seed):
    """Find a nonzero row entry for each required port and keep the full rows."""
    rng = Random(seed)
    remaining = set(required)
    rows = []
    for port in required:
        assert max_deficit(edges, reduced(demand, ports[port])) <= 2
    for _ in range(120):
        retained = tuple(sorted(rng.sample(edges, sum(demand) - 1)))
        row = tuple(exact_coefficient(retained, len(demand), reduced(demand, port))
                    for port in ports)
        covered = {index for index in remaining if row[index]}
        if covered:
            rows.append((retained, row))
            remaining.difference_update(covered)
            if not remaining:
                return rows
    raise AssertionError("sample cap exhausted")


def prescribed_orientation(edges, demand):
    """Match an incident edge to every tail slot at each vertex."""
    incident = [[] for _ in demand]
    for index, (u, v) in enumerate(edges):
        incident[u].append(index)
        incident[v].append(index)
    tails = [None] * len(edges)

    def augment(vertex, seen):
        for index in incident[vertex]:
            if index in seen:
                continue
            seen.add(index)
            if tails[index] is None or augment(tails[index], seen):
                tails[index] = vertex
                return True
        return False

    for vertex, count in enumerate(demand):
        for _ in range(count):
            assert augment(vertex, set())
    return tuple(edge if tail == edge[0] else edge[::-1]
                 for edge, tail in zip(edges, tails))


def check_gluing(name, local_a, local_b, demands, cuts, expect_two_zeros=False):
    size_a = len(demands[0])
    demand = demands[0] + demands[1]
    for retained_a, a in local_a:
        for retained_b, b in local_b:
            values = tuple(-(a[i] * b[j] + a[j] * b[i])
                           for i, j in combinations(range(3), 2))
            if not any(values):
                continue
            if expect_two_zeros:
                assert sum(value == 0 for value in values) == 2
            print(f"{name}: local rows {a} and {b}; pair coefficients {values}")
            pair_index = next(i for i, value in enumerate(values) if value)
            i, j = tuple(combinations(range(3), 2))[pair_index]
            edges = tuple(sorted(retained_a
                                 + tuple((u + size_a, v + size_a) for u, v in retained_b)
                                 + (cuts[i], cuts[j])))
            assert len(edges) == sum(demand)
            arcs = prescribed_orientation(edges, demand)
            assert scores(len(demand), arcs) == demand
            diff = signed_eulerian(len(demand), arcs)
            flips = sum(tail > head for tail, head in arcs)
            assert (-1) ** flips * diff == values[pair_index]
            print(f"  retained directions {arcs}")
            print(f"  signed Eulerian count {diff}")
            return
    raise AssertionError("no nonzero cut pair")


def main():
    prism_a = (((0, 1), (0, 2)), (1, -1, -1))
    prism_b = (((0, 1), (1, 2)), (1, -1, 1))
    for edges, row in (prism_a, prism_b):
        assert row == tuple(exact_coefficient(edges, 3, reduced((1, 1, 1), i))
                            for i in range(3))
    check_gluing("triangular prism", [prism_a], [prism_b], ((1,) * 3, (1,) * 3),
                 tuple((i, i + 3) for i in range(3)), expect_two_zeros=True)

    cliques = tuple(tuple(combinations(range(n), 2)) for n in (9, 11))
    demands = ((4,) * 3 + (3,) * 6, (5,) * 3 + (4,) * 8)
    rows = [local_rows(edges, demand, (0, 1, 2), (0, 1, 2), seed)
            for edges, demand, seed in zip(cliques, demands, (6109, 6111))]
    check_gluing("K9 and K11", *rows, demands, tuple((i, i + 9) for i in range(3)))

    # A vertex of degree three meets one degree-four vertex and two core vertices.
    core = tuple(combinations(range(11), 2))
    side_b = core + ((0, 11), (1, 11), (2, 11))
    ports = (11, 3, 4)
    degree = degrees(12, side_b)
    demand_b = tuple((d + int(v in ports) - 1) // 2 for v, d in enumerate(degree))
    assert sum((d + int(v in ports)) % 2 for v, d in enumerate(degree)) == 5
    assert demand_b[11] == 1
    # Cuts splitting the core have at least ten edges. Check the others exactly.
    host = tuple((u + 1, v + 1) for u, v in side_b) + tuple((0, p + 1) for p in ports)
    assert [sum((u in side) != (v in side) for u, v in host)
            for side in ({0}, {12}, {0, 12})] == [3, 4, 5]
    rows_b = local_rows(side_b, demand_b, ports, (0,), 6134)
    check_gluing("singleton cut", [((), (1, 1, 1))], rows_b, ((1,), demand_b),
                 tuple((0, p + 1) for p in ports))


if __name__ == "__main__":
    main()
