"""Construct an explicit partition from an isometric image of Raval's near-cover."""
from collections import Counter
from itertools import combinations, permutations
import argparse
import json
from pathlib import Path


BLOCKS = ((0, 11, 8, 4), (1, 3, 7, 9), (5, 2, 6, 10))
HOLE_CENTER = 2647
FULL = 4095
COORDINATE_BITS = (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048)
COVER_FILE = Path(__file__).resolve().parents[1] / 'stage-11/raval-near-cover.txt'


def lifted_centers():
    words = [int(line, 2) for line in COVER_FILE.read_text().splitlines()]
    return [x | ((1 - x.bit_count() % 2) << 11) for x in words]


def place(words):
    counts = Counter(x ^ bit for x in words for bit in COORDINATE_BITS)
    center = min(counts, key=lambda x: (-counts[x], x))
    occupied = [i for i, bit in enumerate(COORDINATE_BITS) if center ^ bit in words]
    occupied_rows = min(4, len(occupied))
    other = [i for i in range(12) if i not in occupied]
    first = occupied[:occupied_rows] + other[:4 - occupied_rows]
    remaining = [i for i in range(12) if i not in first]
    antipode = center ^ FULL
    blocked = [set() for _ in range(4)]
    for r in range(occupied_rows, 4):
        base = antipode ^ COORDINATE_BITS[first[r]]
        blocked[r] = {COORDINATE_BITS[u] | COORDINATE_BITS[v] for u, v in combinations(remaining, 2)
                      if base ^ COORDINATE_BITS[u] ^ COORDINATE_BITS[v] in words}
    for order in permutations(remaining):
        if all((COORDINATE_BITS[order[s]] | COORDINATE_BITS[order[4 + (r ^ s)]]) not in blocked[r]
               for r in range(occupied_rows, 4) for s in range(4)):
            break
    else:
        raise ValueError('No placement found for a same-parity set of diameter at most eight')
    permutation = [None] * 12
    for a, b in zip(sum(BLOCKS, ()), (*first, *order)):
        permutation[a] = b
    centers = [antipode ^ sum(COORDINATE_BITS[permutation[i]] for i in range(12)
                              if (x ^ HOLE_CENTER) & COORDINATE_BITS[i])
               for x in lifted_centers()]
    return {'pivot': center, 'max_neighbors': counts[center], 'permutation': permutation,
            'centers': centers}


def partition(words):
    if any(type(x) is not int or not 0 <= x <= FULL for x in words):
        raise ValueError('Expected cube words encoded as integers from 0 to 4095')
    words = sorted(set(words))
    if any((x ^ y).bit_count() > 8 for x, y in combinations(words, 2)):
        raise ValueError('Input diameter exceeds eight')
    result = {'points': words, 'placements': {}, 'colors': [None] * len(words)}
    for parity in (0, 1):
        selected = [(i, x) for i, x in enumerate(words) if x.bit_count() % 2 == parity]
        if selected:
            item = place({x for _, x in selected})
            result['placements'][str(parity)] = item
            for i, word in selected:
                result['colors'][i] = next(j for j, c in enumerate(item['centers'])
                                           if (word ^ c).bit_count() <= 3)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('points', type=Path, help='JSON array of integer cube words')
    args = p.parse_args()
    print(json.dumps(partition(json.loads(args.points.read_text())), separators=(',', ':')))


if __name__ == '__main__':
    main()
