"""Independently verify the near-cover and explicit colorings using support sets."""
import argparse
from itertools import combinations
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
COORDINATES = frozenset(range(12))


def support(word):
    return frozenset(i for i, bit in enumerate(format(word, '012b')[::-1]) if bit == '1')


def verify_cover():
    seed = ROOT.parent / 'stage-11/raval-near-cover.txt'
    centers = []
    for row in seed.read_text().splitlines():
        assert len(row) == 11 and set(row) <= {'0', '1'}
        point = frozenset(i for i, bit in enumerate(reversed(row)) if bit == '1')
        centers.append(point if len(point) % 2 else point | {11})
    assert len(set(centers)) == 15
    all_even = [frozenset(point) for k in range(0, 13, 2) for point in combinations(range(12), k)]
    assert len(all_even) == 2048
    h = frozenset((0, 1, 2, 4, 6, 9, 11))
    assert h == support(2647)
    offsets = {point ^ h for point in all_even if all(len(point ^ c) > 3 for c in centers)}
    rows = (0, 11, 8, 4)
    columns = (1, 3, 7, 9)
    symbols = (5, 2, 6, 10)
    table = ((0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))
    assert set(rows + columns + symbols) == COORDINATES
    expected = {frozenset((i,)) for i in range(12)}
    expected |= {frozenset((r, c, symbols[table[i][j]]))
                 for i, r in enumerate(rows) for j, c in enumerate(columns)}
    assert offsets == expected
    print('near-cover: 15 distinct odd centers; 2020/2048 covered; complement = 12 singletons + 16 Latin triples')
    return centers, h


def matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    a, *others = vertices
    for b in others:
        for smaller in matchings([c for c in others if c != b]):
            yield smaller | {frozenset((a, b))}


def check_three_matching_case():
    # Complete each forbidden matching arbitrarily. Fix the first by relabeling
    # its four pairs to direction 1. The other two range over all matchings.
    directions = {d: {frozenset((v, v ^ d)) for v in range(8)} for d in range(1, 8)}
    all_matchings = list(matchings(list(range(8))))
    assert len(set(all_matchings)) == 105
    allowed = [set(d for d, pairs in directions.items() if not (m & pairs)) for m in all_matchings]
    for left in allowed:
        for right in allowed:
            assert any(a != b and c not in (a, b, a ^ b)
                       for a in left for b in right for c in range(2, 8))
    print('three live rows: checked all 11025 ordered pairs with the first forbidden matching fixed')


def check_example(example, centers, h):
    points = [support(word) for word in example['points']]
    colors = example['colors']
    assert len(set(points)) == len(colors) == len(points)
    assert set(colors) <= set(range(15))
    pairs = list(combinations(range(len(points)), 2))
    assert max(len(points[i] ^ points[j]) for i, j in pairs) == 8
    assert all(len(points[i] ^ points[j]) <= 7 for i, j in pairs if colors[i] == colors[j])
    for parity, record in example['placements'].items():
        part = [(p, k) for p, k in zip(points, colors) if len(p) % 2 == int(parity)]
        possible = {p ^ {j} for p, _ in part for j in COORDINATES}
        stars = {c: sum(len(c ^ p) == 1 for p, _ in part) for c in possible}
        pivot = support(record['pivot'])
        assert stars[pivot] == max(stars.values()) == record['max_neighbors']
        perm = record['permutation']
        assert set(perm) == COORDINATES and len(perm) == len(COORDINATES)
        images = [frozenset(perm[i] for i in (c ^ h)) ^ (COORDINATES ^ pivot) for c in centers]
        assert images == [support(c) for c in record['centers']]
        assert all(len(p ^ images[k]) <= 3 for p, k in part)
    assert all(str(len(p) % 2) in example['placements'] for p in points)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--examples', type=Path, default=ROOT / 'examples.json')
    args = p.parse_args()
    centers, center = verify_cover()
    check_three_matching_case()
    examples = json.loads(args.examples.read_text())
    for label, item in examples.items():
        check_example(item, centers, center)
        stars = {k: v['max_neighbors'] for k, v in item['placements'].items()}
        print(f'{label}: {len(item["points"])} points, {len(set(item["colors"]))} colors, max stars {stars}')
    assert {min(4, v['max_neighbors']) for item in examples.values()
            for v in item['placements'].values()} == {1, 2, 3, 4}
    assert any(len(item['placements']) == 2 for item in examples.values())


if __name__ == '__main__':
    main()
