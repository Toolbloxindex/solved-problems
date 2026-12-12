"""Reconstruct the numerical witnesses for inspection, using Python 3 only.

The Lean project never invokes this script. Run from any working directory.
"""
from pathlib import Path
import re

LIB = Path(__file__).resolve().parents[1] / "Bunkbed54v"
RUNS = {"H": "10AC 6C 4BC 6B 10AB 5B 5BC 5C",
        "P": "9AC 9C 1BC 8B 9AB 7B 5BC 6C"}


def require(test, name):
    if not test:
        raise ValueError(name)


def value(file, name):
    text = (LIB / (file + ".lean")).read_text(encoding="utf-8")
    match = re.search(r"^def " + name + r" : [^\n]+? :=\s*(0x[0-9a-f]+|[0-9]+)", text, re.M)
    return int(match.group(1), 0)


def packed(items, width):
    out = 0
    for i, x in enumerate(items):
        require(0 <= x < (1 << width), "field overflow")
        out += x << (i * width)
    return out


def partitions(prefix=()):
    if len(prefix) == 6:
        yield prefix
    else:
        for i in range(max(prefix, default=-1) + 2):
            yield from partitions(prefix + (i,))


def transition(state, op):
    tip, hub = 4 + op // 4, op % 4
    if hub == 3:
        labels = [6 if i == tip else c for i, c in enumerate(state)]
    else:
        labels = [state[hub] if c == state[tip] else c for c in state]
    order = list(dict.fromkeys(labels))
    return INDEX[tuple(order.index(x) for x in labels)]


STATES = list(partitions())
INDEX = {s: i for i, s in enumerate(STATES)}
SEED = INDEX[(0, 1, 2, 3, 3, 4)]
TABLE = [[transition(s, op) for s in STATES] for op in range(8)]


def rows(graph):
    result = []
    for token in RUNS[graph].split():
        length = token.rstrip("ABC")
        result.extend([token[len(length):]] * int(length))
    return result


def checkpoint(graph):
    ops = []
    for row in rows(graph):
        if ops:
            ops.append(3)
        ops.extend("ABC".index(c) for c in row)
    file = "Eval" + graph
    vector = [int(s[3] == s[4]) + (int(s[3] == s[5]) << 264) for s in STATES]
    for layer, offset in enumerate((4, 0)):
        for i, op in enumerate(reversed(ops), 1):
            vector = [x + vector[j] for x, j in zip(vector, TABLE[op + offset])]
            if i in (26, 52, 78, 104, len(ops)):
                field = "w" + str(5 * layer + i // 26 - 1)
                require(packed(vector, 528) == value(file, field), file + "." + field)
    cross, same = divmod(vector[SEED], 1 << 264)
    require((same, cross) == (value(file, "sameN"), value(file, "crossN")), file)
    print(graph, "edges", len(ops), "same", same, "cross", cross, "gap", same - cross)


def planar():
    a, b, c = 54, 55, 56
    edges = [(i, i + 1) for i in range(53)]
    edges += [(i, a + "ABC".index(h)) for i, row in enumerate(rows("P")) for h in row]
    neighbors = [set() for _ in range(57)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    rot = []
    for i in range(54):
        order = [i-1, c, b, i+1, a]
        if i >= 43:
            order = [i-1, b, i+1, c] if i < 47 else [i-1, b, c, i+1]
        rot.append([j for j in order if j in neighbors[i]])
    rot.extend([sorted(neighbors[a]), sorted(neighbors[b], reverse=True),
                [*range(18, -1, -1), *range(43, 47), *range(53, 46, -1)]])
    codes, seen, sizes = [0] * (57 * 57), set(), []
    for v, row in enumerate(rot):
        require(len(row) == len(neighbors[v]) and set(row) == neighbors[v], "rotation")
        for w in row:
            if (v, w) in seen:
                continue
            orbit = []
            x, y = v, w
            while (x, y) not in seen:
                orbit.append((x, y))
                seen.add((x, y))
                x, y = y, rot[y][(rot[y].index(x) + 1) % len(rot[y])]
            require((x, y) == (v, w), "face")
            for j, (x, y) in enumerate(orbit):
                codes[57*x+y] = len(sizes) + 128 * ((-j) % len(orbit))
            sizes.append(len(orbit))
    require(packed(codes, 12) == value("RotationData", "fields"), "face fields")
    print("P darts", len(seen), "faces", len(sizes), "Euler", 57 - len(edges) + len(sizes))
    xs, ys = (value("Coordinates", k) for k in ("xData", "yData"))
    points = [((xs >> (21*i)) % 2**21, (ys >> (21*i)) % 2**21) for i in range(57)]

    def det(e, v):
        x, y = points[e[0]]
        u, w = points[e[1]]
        p, q = points[v]
        return (u-x)*(q-y) - (w-y)*(p-x)

    require(len(set(points)) == 57, "positions")
    for i, e in enumerate(edges):
        for v in range(57):
            require(v in e or det(e, v), "vertex on edge line")
        for f in edges[:i]:
            if set(e).isdisjoint(f):
                require(det(e, f[0])*det(e, f[1]) > 0 or det(f, e[0])*det(f, e[1]) > 0,
                        "crossing")
    print("P integer coordinates in vertex order", points)


if __name__ == "__main__":
    require(value("Table", "labels") == packed((x for s in STATES for x in s), 3), "labels")
    require(value("Table", "seed") == SEED, "seed")
    for k, table in enumerate(TABLE):
        require(value("Table", "t" + str(k)) == packed(table, 8), "table")
    for case in RUNS:
        checkpoint(case)
    planar()
