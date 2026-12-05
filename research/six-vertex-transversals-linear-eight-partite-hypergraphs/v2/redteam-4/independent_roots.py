"""Generate marked roots by integer allocations to point cells.

Each fixed prefix partitions the 20 points by membership. Its stabilizer
contains arbitrary permutations inside each cell. A new ordered block is
therefore determined up to that stabilizer by the number taken from each cell.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import json

STAGE = Path("stage-4")
POINTS = tuple(1 << i for i in range(20))


def side_caps():
    caps = {}
    for f in (0, 1):
        for a in range(4):
            scores = [
                10 * f + 6 * a + 3 * b + c
                for b in range(7) for c in range(11)
                if 5 * f + 4 * a + 3 * b + 2 * c <= 20
                and 3 * f + 2 * a + b < 8
            ]
            if scores:
                caps[f, a] = max(scores)
    assert caps == {(0, 0): 19, (0, 1): 21, (0, 2): 22, (0, 3): 23,
                    (1, 0): 23, (1, 1): 24, (1, 2): 25}
    print("Side caps:", caps, flush=True)


def cells_for(blocks):
    cells = defaultdict(list)
    for point in POINTS:
        cells[tuple(bool(block & point) for block in blocks)].append(point)
    return tuple(tuple(cell) for cell in cells.values())


def four_sets(cells, avoid):
    # Every cell is wholly inside or outside avoid, which only uses prefix blocks.
    prefixes = [
        tuple(sum(cell[:take]) for take in range(min(4, len(cell)) + 1))
        for cell in cells if not (cell[0] & avoid)
    ]

    def allocate(start, left, block):
        if not left:
            yield block
            return
        for i in range(start, len(prefixes)):
            first_points = prefixes[i]
            for take in range(1, min(left, len(first_points) - 1) + 1):
                yield from allocate(i + 1, left - take, block | first_points[take])

    yield from allocate(0, 4, 0)


def clean_extension(prefix, block):
    if any((other & block).bit_count() >= 2 for other in prefix):
        return False
    return all(not creates_cover(block, group)
               for size in range(1, min(5, len(prefix)) + 1)
               for group in combinations(prefix, size))


def creates_cover(block, group):
    union = block
    for other in group:
        union |= other
    return union.bit_count() >= 10 + 2 * len(group)


def verify_roster(anchors, expected):
    k = len(anchors)
    depth = 6 - k

    @cache
    def admissible(prefix, block):
        return clean_extension(prefix, block)

    def signature(root, renamings):
        def encodings():
            for rename in renamings:
                mapped = sorted((rename[i], b, c) for i, b, c in root)
                for flips in product((False, True), repeat=len(root)):
                    columns = [b for (_, first, second), flip in zip(mapped, flips, strict=True)
                               for b in ((second, first) if flip else (first, second))]
                    columns = [*anchors_in_order(rename), *columns]
                    rows = tuple(sorted(sum(1 << j for j, b in enumerate(columns) if b & p)
                                        for p in POINTS))
                    yield tuple(i for i, _, _ in mapped), rows
        return min(encodings())

    @cache
    def anchors_in_order(rename):
        return tuple(anchors[old] for old in sorted(range(k), key=rename.__getitem__))

    identity = tuple(range(k))
    def rows(blocks):
        return Counter(tuple(bool(b & p) for b in blocks) for p in POINTS)
    anchor_rows = rows(anchors)
    symmetries = tuple(p for p in permutations(range(k))
                       if rows(anchors_in_order(p)) == anchor_rows)

    found = set()
    for sides in combinations(range(k), depth):
        roots = [()]
        for side in sides:
            representatives = {}
            anchor = anchors[side]
            for root in roots:
                prefix = (*anchors, *(b for _, x, y in root for b in (x, y)))
                for b in four_sets(cells_for(prefix), anchor):
                    if not admissible(prefix, b):
                        continue
                    extended = (*prefix, b)
                    for c in four_sets(cells_for(extended), anchor | b):
                        if not admissible(extended, c):
                            continue
                        entry = (*root, (side, b, c))
                        representatives.setdefault(signature(entry, (identity,)), entry)
            roots = list(representatives.values())
        found.update(signature(root, symmetries) for root in roots)

    observed = {signature(root, symmetries) for root in expected}
    assert len(observed) == len(expected), (k, len(observed), len(expected))
    assert found == observed, (k, len(found), len(observed), len(found - observed),
                               len(observed - found))
    print(f"k={k}: all {len(found)} marked-side orbit signatures match", flush=True)


def read_rosters(path, k):
    cases = defaultdict(list)
    if k == 5:
        data = (STAGE / "seed-five.jsonl").read_text().splitlines()
        labels = [tuple(row) for line in data
                  for row in json.loads(line)["representatives"]]
    else:
        labels = None
    lines = path.read_text().splitlines()
    if labels is not None:
        assert len(labels) == len(lines)
    for index, line in enumerate(lines):
        count, target, order, *payload = map(int, line.split())
        assert (count, target, order) == (k, 30 - 3 * k, 6)
        anchors = tuple(payload[:k])
        assert all(b.bit_count() == 5 for b in anchors)
        if k == 5:
            b, c = payload[k:]
            side, recorded_b, recorded_c = labels[index]
            assert (b, c) == (recorded_b, recorded_c)
            root = ((side, b, c),)
        else:
            assert len(payload[k:]) == 3 * (6 - k)
            root = tuple(zip(*[iter(payload[k:])] * 3, strict=True))
        assert len({i for i, _, _ in root}) == 6 - k
        assert all(b.bit_count() == c.bit_count() == 4 and
                   0 <= i < k and not (b & c or anchors[i] & (b | c))
                   for i, b, c in root)
        prefix = anchors
        for _, b, c in root:
            assert clean_extension(prefix, b)
            prefix += (b,)
            assert clean_extension(prefix, c)
            prefix += (c,)
        cases[anchors].append(root)
    return cases


if __name__ == "__main__":
    side_caps()
    for k, filename in ((5, "five-seeded.input"), (4, "four-strong.input"),
                        (3, "three-packed.input")):
        for anchors, expected in read_rosters(STAGE / filename, k).items():
            verify_roster(anchors, expected)
