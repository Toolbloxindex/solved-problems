"""Finite languages represented by shared prefix trees.

Node 0 is the empty language and -1 forbids the empty word.
All equal tuples of successors share an index.
"""


from collections import deque


class Trees:
    def __init__(self, size):
        empty = (0,)*size
        self.nodes = [empty]
        self.ids = {empty: 0}

    def add(self, *children):
        number = self.ids.setdefault(children, len(self.nodes))
        if number == len(self.nodes):
            self.nodes.append(children)
        return number



LEFT = {1: 100, 100: -1, -1: -100, -100: 1}
DIST = {x+100*y: abs(x)+abs(y) for x in range(-40, 41) for y in range(-40, 41)}


def deletion_words(trees, depth):
    # The trial starts at the origin with incoming direction east.
    # Targets are the predecessor and directions deleted before step one.
    blocked = {0}
    targets = {-1}

    def visit(x, d, remaining):
        if x in blocked:
            return 0
        if x in targets:
            return -1
        if remaining == 0 or DIST[x] > remaining+1:
            return 0
        blocked.add(x)
        left = LEFT[d]
        a = visit(x+d, d, remaining-1)
        old_forward = x+d in blocked
        blocked.add(x+d)
        b = visit(x+left, left, remaining-1)
        old_left = x+left in blocked
        blocked.add(x+left)
        c = visit(x-left, -left, remaining-1)
        blocked.remove(x)
        if not old_forward:
            blocked.remove(x+d)
        if not old_left:
            blocked.remove(x+left)
        return trees.add(a, b, c)

    a = visit(1, 1, depth-1)
    targets.add(1)
    b = visit(100, 100, depth-1)
    targets.add(100)
    c = visit(-100, -100, depth-1)
    return trees.add(a, b, c)


def deletion_rows(depth):
    trees = Trees(3)
    root = deletion_words(trees, depth)
    pending = deque([()])
    ids = {(): 0}
    rows = []
    nodes = trees.nodes
    assert min(nodes[root]) > 0
    while pending:
        active = pending.popleft()
        row = []
        for i, initial in enumerate(nodes[root]):
            advanced = tuple(c for j in active if (c := nodes[j][i]))
            if -1 in advanced:
                continue
            u = advanced+(initial,)
            if u not in ids:
                ids[u] = len(ids)
                pending.append(u)
            row.append(ids[u])
        rows.append(tuple(row))
    print("Deletion states", len(rows), "edges", sum(map(len, rows)), flush=True)
    del trees, ids, nodes
    labels = [0]*len(rows)
    while True:
        groups = {}
        updated = [groups.setdefault(tuple(sorted(labels[u] for u in row)), len(groups))
                   for row in rows]
        if updated == labels:
            print("Quotient", len(groups), sum(map(len, groups)), flush=True)
            return list(groups)
        labels = updated
