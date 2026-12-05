"""Independent checks of the pinned near-cover and local placement claims."""

import json
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path


HERE = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(8), 2))
EDGE_BIT = {pair: 1 << i for i, pair in enumerate(PAIRS)}
BLOCKS = ((0, 11, 8, 4), (1, 3, 7, 9), (5, 2, 6, 10))
BITS = tuple(1 << i for i in range(12))
FULL = (1 << 12) - 1
CUBE = range(FULL + 1)
ODD = tuple(x for x in CUBE if x.bit_count() & 1)
EVEN = tuple(x for x in CUBE if not x.bit_count() & 1)


def distance(x, y):
    return (x ^ y).bit_count()


def diameter(points):
    return max((distance(x, y) for x, y in combinations(points, 2)), default=0)


def check_holes():
    words = [int(s, 2) for s in (HERE / 'raval-near-cover.txt').read_text().splitlines()]
    centers = [x | ((1 - (x.bit_count() % 2)) << 11) for x in words]
    assert len(set(centers)) == 15 and set(centers) <= set(ODD)
    holes11 = {x for x in range(1 << 11) if min(distance(x, c) for c in words) > 3}
    holes = {x for x in EVEN if min(distance(x, c) for c in centers) > 3}
    assert {x & 2047 for x in holes} == holes11
    assert len(holes11) == len(holes) == 28
    hubs = [w for w in ODD if sum(w ^ bit in holes for bit in BITS) == 12]
    assert hubs == [2647]
    hub, = hubs
    a, b, c = BLOCKS
    triple_masks = {BITS[a[r]] | BITS[b[s]] | BITS[c[r ^ s]]
                    for r in range(4) for s in range(4)}
    assert {x ^ hub for x in holes} == set(BITS) | triple_masks
    print('Pinned near-cover: 2020/2048 covered in both spaces; unique hub 2647; all 28 holes matched')
    return centers, hub, triple_masks


def degree_bounded_graphs(limit):
    degrees = [0] * 8

    def generate(start, graph):
        yield graph
        for i in range(start, len(PAIRS)):
            u, v = PAIRS[i]
            if degrees[u] < limit and degrees[v] < limit:
                degrees[u] += 1
                degrees[v] += 1
                yield from generate(i + 1, graph | (1 << i))
                degrees[u] -= 1
                degrees[v] -= 1

    yield from generate(0, 0)


def check_two_rows():
    candidates = set()
    for ordering in permutations(range(4)):
        for flips in range(4):
            mask = 0
            for i, flip in ((0, flips & 1), (2, flips >> 1)):
                a, b = 2 * ordering[i], 2 * ordering[i + 1]
                for u, v in ((a, b + flip), (a + 1, b + 1 - flip)):
                    mask |= EDGE_BIT[tuple(sorted((u, v)))]
            candidates.add(mask)
    assert len(candidates) == 12
    survivor_counts = Counter()
    for graph in degree_bounded_graphs(2):
        survivor_counts[sum(not (mask & graph) for mask in candidates)] += 1
    assert not survivor_counts[0]
    print(f'Two rows: {survivor_counts.total()} labeled max-degree-two graphs; '
          f'{survivor_counts[1]} have just one surviving second matching')


def check_three_rows():
    direction_masks = set()
    count = 0
    for graph in degree_bounded_graphs(1):
        direction_masks.add(frozenset(u ^ v for u, v in PAIRS if graph & EDGE_BIT[u, v]))
        count += 1
    directions = set(range(1, 8))
    # Normalize a completion of the first matching to difference 1.
    triples = [(a, b, c) for a, b, c in permutations(directions, 3)
               if a != 1 and a ^ b ^ c != 0]
    for forbidden_b in direction_masks:
        for forbidden_c in direction_masks:
            assert any(b not in forbidden_b and c not in forbidden_c for _, b, c in triples)
    print(f'Three rows: {count} matchings compressed to {len(direction_masks)} realized direction sets; '
          f'{len(direction_masks)**2} ordered cases checked')


def verify_placements(centers, hub, triple_masks):
    examples = json.loads((HERE.parent / 'stage-12/examples.json').read_text())
    examples['singleton'] = {'points': [1]}
    examples['same-parity-diameter-six'] = {'points': [0, 63]}
    examples['mixed-one-isolated'] = {'points': [0, 255, 1]}
    examples['dense-even-radius-four'] = {'points': [x for x in EVEN if x.bit_count() <= 4]}
    assert diameter(examples['mixed-one-isolated']['points']) == 8
    for name, example in examples.items():
        points = example['points']
        assert len(points) == len(set(points)) and diameter(points) <= 8
        colors = {}
        occupancies = []
        max_color_distance = 0
        for parity in (0, 1):
            part = {x ^ parity for x in points if x.bit_count() % 2 == parity}
            if not part:
                continue
            # Break pivot ties in the opposite direction from the draft examples.
            occupied, pivot, occupied_bits = max(
                (len(neighbors), z, neighbors) for z in ODD
                for neighbors in [tuple(bit for bit in BITS if z ^ bit in part)]
            )
            occupancies.append(occupied)
            row_bits = occupied_bits[:4]
            extras = [bit for bit in reversed(BITS) if bit not in occupied_bits]
            row_bits += tuple(extras[:4 - len(row_bits)])
            free = tuple(bit for bit in BITS if bit not in row_bits)
            antipode = pivot ^ FULL
            a, b, c = BLOCKS
            live = [r for r in range(4) if row_bits[r] not in occupied_bits]
            for ordering in permutations(free):
                if all(antipode ^ row_bits[r] ^ ordering[s] ^ ordering[4 + (r ^ s)] not in part
                       for r in live for s in range(4)):
                    break
            else:
                raise AssertionError((name, occupied, 'no hole placement'))
            permutation = dict(zip(a + b + c, row_bits + ordering, strict=True))

            def transform(x):
                relative = x ^ hub
                return antipode ^ sum(bit for i, bit in permutation.items() if relative & BITS[i])

            assert all(transform(hub ^ mask) not in part for mask in set(BITS) | triple_masks)
            placed = [transform(x) for x in centers]
            for x in part:
                color = next(i for i, ctr in enumerate(placed) if distance(x, ctr) <= 3)
                colors[x ^ parity] = color
            max_color_distance = max(max_color_distance, max(
                diameter([x for x in part if colors[x ^ parity] == i]) for i in range(15)))
        assert set(colors) == set(points) and max_color_distance <= 6
        assert all(distance(x, y) <= 7 for x, y in combinations(points, 2) if colors[x] == colors[y])
        print(f'{name}: n={len(points)}, d={diameter(points)}, max occupancies={occupancies}, '
              f'colors={len(set(colors.values()))}')


if __name__ == '__main__':
    geometry = check_holes()
    check_two_rows()
    check_three_rows()
    verify_placements(*geometry)
