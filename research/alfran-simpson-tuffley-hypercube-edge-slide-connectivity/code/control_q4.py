"""Find and independently replay short genuine edge-slide paths in Q4."""

from collections import defaultdict, deque

from cube import assignments, bits, edges, move1, replay, signatures, translate


class Cube4:
    def __init__(self):
        self.edges = [(v ^ b, v) for v in range(1, 16) for b in bits(v)]
        self.index = {e: k for k, e in enumerate(self.edges)}
        self.transforms = [
            [(self.index[translate(e, d)], d) for d in bits(15 ^ (e[0] ^ e[1]))]
            for e in self.edges
        ]

    def encode(self, edge_set):
        return sum(1 << self.index[e] for e in edge_set)

    def decode(self, mask):
        return [self.edges[b.bit_length() - 1] for b in bits(mask)]

    def neighbors(self, mask):
        graph = [0] * 16
        selected = [(b, b.bit_length() - 1) for b in bits(mask)]
        for _, k in selected:
            x, y = self.edges[k]
            graph[x] |= 1 << y
            graph[y] |= 1 << x
        for b, k in selected:
            x, y = self.edges[k]
            graph[x] ^= 1 << y
            graph[y] ^= 1 << x
            side = 0
            todo = 1 << x
            while todo:
                current = todo & -todo
                side |= current
                adjacent = graph[current.bit_length() - 1]
                todo = (todo ^ current) | (adjacent & ~side)
            graph[x] |= 1 << y
            graph[y] |= 1 << x
            for other, d in self.transforms[k]:
                flag = 1 << other
                if mask & flag:
                    continue
                a, c = self.edges[other]
                if bool(side & (1 << a)) != bool(side & (1 << c)):
                    yield mask ^ b ^ flag, (k, d)

    def reverse(self, path):
        return [(self.index[translate(self.edges[k], d)], d)
                for k, d in reversed(path)]


def explicit_swaps(section, cube):
    initial = edges(section)
    for i in bits(15):
        for j in bits(15 ^ i):
            for k in bits(15 ^ i ^ j):
                for a in (0, 15 ^ i ^ j ^ k):
                    u, v, x, y = a | j, a | i | j, a | j | k, a | i | j | k
                    if section[u - 1] != j or section[v - 1] != i:
                        continue
                    top = section[x - 1], section[y - 1]
                    slides = move1(a, i, j, k)
                    if top == (k, j):
                        slides = tuple((translate(e, d), d) for e, d in reversed(slides))
                    elif top != (j, k):
                        continue
                    result = list(section)
                    result[x - 1], result[y - 1] = reversed(top)
                    assert replay(initial, slides, 4) == edges(result)
                    yield tuple(result), [(cube.index[e], d) for e, d in slides]


def three_cycle(a, b):
    changes = [(x, y) for x, y in zip(a, b) if x != y]
    return len(changes) == 3 and len({x for x, _ in changes}) == 3


def certify(a, cube):
    caps = {1 << i: r for i, r in enumerate(a)}
    configs = list(assignments([list(bits(v)) for v in range(1, 16)], caps))
    graph = defaultdict(list)

    def link(source, target, path, kind):
        graph[source].append((target, path, kind))
        graph[target].append((source, cube.reverse(path), kind))

    for section in configs:
        for target, path in explicit_swaps(section, cube):
            if section < target:
                link(section, target, path, "swap")

    midpoint = defaultdict(list)
    for section in configs:
        mask = cube.encode(edges(section))
        for neighbor, first in cube.neighbors(mask):
            for mid, second in cube.neighbors(neighbor):
                if mid != mask:
                    midpoint[mid].append((section, (first, second)))
    for visits in midpoint.values():
        for i, (section, left) in enumerate(visits):
            for target, right in visits[:i]:
                if three_cycle(section, target):
                    link(section, target, [*left, *cube.reverse(right)], "three-cycle")

    first = configs[0]
    queue = deque([first])
    seen = {first}
    records = []
    while queue:
        section = queue.popleft()
        for target, path, kind in graph[section]:
            if target not in seen:
                slides = [(cube.edges[k], d) for k, d in path]
                assert replay(edges(section), slides, 4) == edges(target)
                records.append({
                    "parent": section,
                    "target": target,
                    "kind": kind,
                    "slides": slides,
                })
                queue.append(target)
                seen.add(target)
    assert len(seen) == len(configs), (a, len(seen), len(configs))
    return {"signature": a, "root": first, "states": len(seen), "edges": records}


if __name__ == "__main__":
    import json
    from time import process_time
    start = process_time()
    cube = Cube4()
    results = [certify(a, cube) for a in signatures(4)]
    print(json.dumps(results, separators=(",", ":")))
    print("seconds", process_time() - start, "states", sum(r["states"] for r in results))
