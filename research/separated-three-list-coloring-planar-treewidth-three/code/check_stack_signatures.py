"""Cross-check the fixed-point masks and replay the sharpness constructions."""

from itertools import combinations, product
from pathlib import Path
import sys


def normalize(rows):
    membership = sorted(
        sum(1 << i for i in range(3) if color in rows[i])
        for color in set().union(*rows)
    )
    return tuple(
        tuple(k for k, support in enumerate(membership) if support & (1 << i))
        for i in range(3)
    )


def boundary_types():
    types = set()
    a = (0, 1, 2)
    for b in combinations(range(6), 3):
        for c in combinations(range(max(a + b) + 4), 3):
            types.add(normalize((a, b, c)))
    return sorted(types)


def allowed_rejections(rows):
    words = list(product(*rows))
    private = [
        i for i, word in enumerate(words)
        if all(word[a] not in rows[b] for a, b in product(range(3), repeat=2) if a != b)
    ]
    yield (), 0
    for i in private:
        yield (words[i],), 1 << i
    for i, j in combinations(private, 2):
        if all(a != b for a, b in zip(words[i], words[j])):
            yield (words[i], words[j]), (1 << i) | (1 << j)


def sharpness_witness(rows, boundary_edges, rejected):
    lists = list(rows)
    edges = list(boundary_edges)
    if rejected:
        p = rejected[0]
        lists.append(p)
        edges.extend((i, 3) for i in range(3))
    if len(rejected) == 2:
        q = rejected[1]
        for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            edges.extend((v, len(lists)) for v in (i, j, 3))
            lists.append((q[i], q[j], p[k]))
    assert all(len(set(lists[i]) & set(lists[j])) <= 1 for i, j in edges)
    proper = {
        w for w in product(*rows) if all(w[i] != w[j] for i, j in boundary_edges)
    }
    extended = {
        word[:3] for word in product(*lists)
        if all(word[i] != word[j] for i, j in edges)
    }
    assert proper - extended == set(rejected)


def main():
    types = boundary_types()
    assert len(types) == 39
    lines = Path(sys.argv[1]).read_text().splitlines()
    assert lines[-1] == "Fixed point"
    masks = [set(map(int, row.split()[1:])) for row in lines if row.startswith("Masks ")]
    assert len(masks) == 3 * len(types)
    assert masks[39:78] == masks[78:]
    witnesses = 0
    for rows, computed in zip(types, masks[78:]):
        allowed = list(allowed_rejections(rows))
        union = {m for _, m in allowed}
        maximal = {m for m in union if all(m == v or m & v != m for v in union)}
        assert computed == maximal
        edges = [(i, j) for i, j in combinations(range(3), 2)
                 if len(set(rows[i]) & set(rows[j])) <= 1]
        for n in range(len(edges) + 1):
            for boundary in combinations(edges, n):
                for rejected, _ in allowed:
                    sharpness_witness(rows, boundary, rejected)
                    witnesses += 1
    print(f"39 canonical types; {sum(map(len, masks[78:]))} exact maximal masks")
    print(f"{witnesses} sharpness witnesses checked by complete vertex-color enumeration")


if __name__ == "__main__":
    main()
