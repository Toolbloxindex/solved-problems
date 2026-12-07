"""Check the first full coloring and all one-vertex deletion articulation tests."""

import json
from itertools import pairwise
from pathlib import Path


certificate = json.loads(Path("data/stage2-replay.json").read_text())["control"]
lists = certificate["first_certificate"]["lists"]
colors = certificate["first_certificate"]["coloring"]
neighbors = {v: set() for v in lists}
darts = set()
for face in certificate["faces"]:
    assert len(set(face)) == len(face) == 3
    for v, w in pairwise(face + face[:1]):
        assert (v, w) not in darts
        darts.add((v, w))
        neighbors[v].add(w)
assert all((w, v) in darts for v, w in darts)
assert len(neighbors) - len(darts) // 2 + len(certificate["faces"]) == 2
assert lists.keys() == colors.keys()
assert all(colors[v] in lists[v] for v in colors)
assert all(colors[v] != colors[w] for v, w in darts)
assert all(len(set(lists[v])) == min(9, len(neighbors[v])) for v in neighbors)


for removed in neighbors:
    discovery, low = {}, {}
    root = next(v for v in neighbors if v != removed)

    def visit(v, parent):
        discovery[v] = low[v] = len(discovery)
        children = 0
        for w in sorted(neighbors[v] - {removed, parent}):
            if w not in discovery:
                children += 1
                visit(w, v)
                low[v] = min(low[v], low[w])
                assert parent is None or low[w] < discovery[v], (removed, v)
            else:
                low[v] = min(low[v], discovery[w])
        assert parent is not None or children <= 1, (removed, root)

    visit(root, None)
    assert len(discovery) == len(neighbors) - 1

print(f"Verified the stored full nine-list coloring and {len(neighbors)} deletion articulation checks.")
