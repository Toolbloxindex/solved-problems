"""Check the mixed example and the local palette implications without the disk solver."""

import json
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path


CAMPAIGN = Path(__file__).resolve().parents[1]


def subsets(universe, bound):
    return [set(values) for size in range(bound + 1) for values in combinations(universe, size)]


def local_checks():
    counts = Counter()
    available = range(5)
    for outgoing in subsets(range(8), 3):
        for last in subsets(range(8), 4):
            witnesses = [pair for pair in combinations(available, 2)
                         if any(c not in outgoing for c in pair) and any(c not in last for c in pair)]
            assert witnesses
            for successor in range(9):
                assert any(c != successor and not (c in outgoing and successor in outgoing)
                           for c in witnesses[0])
                counts["successor rows"] += 1
            counts["reserve palette pairs"] += 1

    reserved = {0, 1}
    for size in (3, 4):
        for colors in combinations(range(6), size):
            mark = set(colors)
            for row in permutations(colors):
                vertex, a, *back = row
                b = back[-1]
                # A rainbow on the old face with fixed x,y in a digon is detected
                # by the new mark on the outgoing or middle edge.
                if size == 3:
                    assert {a, b} <= mark - {vertex}
                else:
                    assert set(back) <= mark - {vertex, a}
                counts["digon rainbow rows"] += 1
                if vertex not in reserved:
                    continue
                if size == 3:
                    assert {a, b} <= mark
                elif len(mark & reserved) == 1:
                    assert set(row[1:]) == mark - {vertex}
                elif a not in reserved and b not in reserved:
                    assert {a, b} == mark - reserved
                else:
                    continue
                counts["peel rainbow rows"] += 1

    # The untrimmed successor can let a rainbow escape the double-hit edge rule.
    v, a, third, successor = (0, 2, 3, 1)
    mark = {0, 1, 2, 3}
    assert {v, a, third, successor} == mark
    assert a not in reserved and successor in reserved
    assert not {a, successor} <= mark - reserved
    counts["last-face negative control"] = 1
    return dict(counts)


def check_example(data):
    graph = defaultdict(set)
    darts = Counter()
    links = defaultdict(dict)
    for face in data["faces"]:
        assert len(face) == len(set(face)) == 3
        for i, v in enumerate(face):
            before, after = face[i - 1], face[(i + 1) % 3]
            graph[v].add(after)
            assert before not in links[v]
            links[v][before] = after
            darts[v, after] += 1
    assert all(n == darts[w, v] == 1 for (v, w), n in darts.items())
    assert len(graph) == data["vertices"] == 314
    assert len(darts) == data["edges"] * 2
    assert len(graph) - len(darts) // 2 + len(data["faces"]) == 2
    for v, neighbors in graph.items():
        start = next(iter(neighbors))
        current = links[v][start]
        visited = {start}
        while current not in visited:
            visited.add(current)
            current = links[v][current]
        assert current == start and visited == neighbors

    def no_cut_after(removed):
        depth = {}

        def visit(v, parent, level):
            depth[v] = level
            low = level
            children = 0
            for w in graph[v] - {removed, parent}:
                if w in depth:
                    low = min(low, depth[w])
                else:
                    reached = visit(w, v, level + 1)
                    assert parent is None or reached < level, (removed, v)
                    low = min(low, reached)
                    children += 1
            assert parent is not None or children == 1
            return low

        visit(next(v for v in graph if v != removed), None, 0)
        assert len(depth) == len(graph) - 1

    for v in graph:
        no_cut_after(v)
    core = {v for v in graph if len(graph[v]) >= 11}
    assert core == set(data["core"]) and len(core) == 64
    singletons = Counter(len(graph[v]) for v in graph.keys() - core if graph[v] <= core)
    assert singletons == {3: 81, 4: 1}
    lists, colors = (data["witness"][key] for key in ("lists", "colors"))
    assert graph.keys() == lists.keys() == colors.keys()
    for v, neighbors in graph.items():
        assert len(set(lists[v])) == min(10, len(neighbors)) and colors[v] in lists[v]
        assert all(colors[w] != colors[v] for w in neighbors)
    return {"one-vertex deletion articulation checks": len(graph),
            "verified full coloring": True, "degree-three singletons": singletons[3],
            "degree-four singletons": singletons[4]}


if __name__ == "__main__":
    data = json.loads((CAMPAIGN / "data/stage3-replay.json").read_text())
    print(json.dumps({"local": local_checks(), "example": check_example(data["mixed_example"])},
                     indent=2, sort_keys=True))
