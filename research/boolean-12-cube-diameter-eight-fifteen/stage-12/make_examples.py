"""Generate explicit examples for every occupancy branch and two prior controls."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from construct import partition


def example(m):
    z = 1
    antipode = 4095 ^ z
    points = {z ^ (1 << i) for i in range(m)}
    counts = Counter(x ^ (1 << i) for x in points for i in range(12))
    for t in combinations(range(m, 12), 3):
        x = antipode ^ sum(1 << i for i in t)
        near = [x ^ (1 << i) for i in range(12)]
        if all(counts[c] < m for c in near):
            points.add(x)
            counts.update(near)
    assert max(counts.values()) == m
    return points


def main():
    examples = {f'star-{m}': partition(example(m)) for m in range(1, 5)}
    points = example(2)
    opposite = [x ^ 4 for x in sorted(points)]
    opposite = [x for x in opposite if all((x ^ y).bit_count() <= 7 for y in points)]
    assert len(opposite) > 1
    examples['mixed'] = partition(points | set(opposite))
    for filename, key in (('stage-11/boundary.json', 'points'), ('stage-3/all-spare-2.json', 'vertices')):
        record = json.loads(Path(filename).read_text())
        examples[filename] = partition(record[key])
    print(json.dumps(examples, indent=2))


if __name__ == '__main__':
    main()
