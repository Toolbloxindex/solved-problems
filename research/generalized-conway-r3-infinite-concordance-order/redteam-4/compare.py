"""Compare independent path ranks to frozen matrices and extract Jordan intervals."""

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from independent import combine, rank


def matrix_paths(record):
    groups = defaultdict(list)
    action = defaultdict(dict)
    degree_of = {}
    for i, h, q in record['v']:
        groups[h, q].append(i)
        degree_of[i] = h, q
    for source, target, unit, dot in record['d']:
        assert unit == 0
    for source, target, unit, dot in record['e']:
        if unit:
            h, q = degree_of[source]
            assert degree_of[target] == (h-2, q+4)
            assert target not in action[source]
            action[source][target] = unit
    operator = [action[i] for i in range(len(degree_of))]
    result = []
    for (h, q), group in sorted(groups.items()):
        arrow = [operator[i] for i in group]
        square = combine(arrow, operator)
        assert not any(combine(square, operator))
        result.append([h, q, len(group), rank(arrow), rank(square)])
    return result


def intervals(paths):
    # Greedy inversion. At the highest remaining h in a diagonal, every
    # remaining vector starts a block. Their lengths are resolved by E and E^2.
    remaining = {(h, q): [d, a, b] for h, q, d, a, b in paths}
    blocks = Counter()
    for h, q in sorted(remaining, reverse=True):
        dimension, first, second = remaining[h, q]
        assert dimension >= first >= second >= 0
        for length, number in enumerate((dimension-first, first-second, second), 1):
            if number:
                blocks[h, q, length] = number
                for step in range(length):
                    row = remaining[h-2*step, q+4*step]
                    for power in range(length-step):
                        row[power] -= number
        assert remaining[h, q] == [0, 0, 0]
    return blocks


def main():
    generated = {record['n']: record['paths'] for record in map(
        json.loads, (HERE / 'independent.jsonl').read_text().splitlines())}
    replay = Counter()
    for source in ('stage4-f3', 'stage4-tail-f3', 'stage4-alt-f3'):
        filename = HERE.parent / 'data' / (source + '.jsonl')
        for record in map(json.loads, filename.read_text().splitlines()):
            if record['id'].startswith('C_3_'):
                n = int(record['id'].split('_')[-1])
                assert record['field'] == 3 and matrix_paths(record) == generated[n], (source, n)
                replay[n] += 1
    assert replay == Counter({-s: 2 for s in range(1, 11)})
    for n, paths in sorted(generated.items(), reverse=True):
        blocks = intervals(paths)
        diagonal = Counter()
        for h, q, dimension, _, _ in paths:
            diagonal[q+2*h] += dimension
        short = Counter()
        for (h, q, length), count in blocks.items():
            if q+2*h == 0 and length <= 2:
                short[h-length+1, length] += count
        assert diagonal == {-2: -48*n, 0: 1-48*n}
        assert min(center for center, _ in short) == 1
        low = [(h, d, a, b) for h, q, d, a, b in paths if q+2*h == 0 and h <= 3]
        print(n, dict(sorted(diagonal.items())), sorted(short.items()), low)
    print('All reduced dimensions and ranks of E and E^2 matched both schedules for ten twists.')


if __name__ == '__main__':
    main()
