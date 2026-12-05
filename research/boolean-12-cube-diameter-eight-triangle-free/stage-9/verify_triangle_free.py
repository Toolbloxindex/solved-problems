"""Rebuild the two triangle-free certificates without importing a search module."""
import argparse
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
E = (0, 255)
T = 783


def verify_coloring(domain, colors, q):
    assert len(colors) == len(domain)
    groups = [[] for _ in range(q)]
    for i, c in enumerate(colors):
        assert type(c) is int and -1 <= c < q
        if c >= 0:
            groups[c].append(domain[i])
    for group in groups:
        assert all((u ^ v).bit_count() != 8 for u, v in combinations(group, 2))


def map_word(word, permutation, flip):
    return flip ^ sum(1 << position for i, position in enumerate(permutation) if (word >> i) & 1)


def check_geometry():
    all_words = tuple(range(4096))
    six_trim = tuple(x for x in all_words if x.bit_count() % 2 == 0 and
                     all((x ^ a).bit_count() <= 6 for a in E))
    assert len(six_trim) == 994
    lower = tuple(x for x in six_trim if (x >> 8).bit_count() <= 1)
    third = tuple(x for x in six_trim if (x ^ T).bit_count() <= 6)
    assert len(lower) == 574 and len(third) == 715
    weight_two = [x for x in six_trim if (x >> 8).bit_count() == 2]
    assert len(weight_two) == 420
    for x in weight_two:
        blocks = ([i for i in range(8) if x >> i & 1],
                  [i for i in range(8) if not x >> i & 1],
                  [i for i in range(8,12) if x >> i & 1],
                  [i for i in range(8,12) if not x >> i & 1])
        assert tuple(map(len, blocks)) == (4,4,2,2)
        permutation = sum(blocks, [])
        assert sorted(permutation) == list(range(12))
        assert [map_word(a, permutation, 0) for a in E] == list(E)
        assert map_word(T, permutation, 0) == x
    print('PASS: 994 double-trim words, 574 lower-fibre words, 420 equivalent pins, 715 triple-trim words.')
    return lower,third


def check_full(path, domain, q):
    palettes = [r for l in path.read_text().splitlines() if 'colors' in (r := json.loads(l))]
    assert len(palettes) == 1
    colors = palettes[0]['colors']
    verify_coloring(domain, colors, q)
    assert -1 not in colors
    print('PASS:', path.name, len(domain), 'vertices,', len(set(colors)), 'colors, full palette.')


def check_sat(path, domain, q):
    records = [json.loads(row) for row in path.read_text().splitlines()]
    assert records[-1]['status'] == 'unsat'
    index = {x:i+1 for i,x in enumerate(domain)}
    base = [(-index[x], -index[y]) for x,y in combinations(domain,2) if (x ^ y).bit_count() > 8]
    assert len(base) == 5180
    cuts = set()
    count = 0
    permutations_checked = set()
    for row in records[:-1]:
        colors = row['colors']
        verify_coloring(domain, colors, q)
        count += 1
        holes = [x for x,c in zip(domain,colors) if c < 0]
        for p, flip in row['placements']:
            assert sorted(p) == list(range(12)) and flip in (0,255)
            if (tuple(p),flip) not in permutations_checked:
                assert {map_word(a,p,flip) for a in E} == set(E)
                assert map_word(T,p,flip) == T
                assert set(p[:8]) == set(range(8)) and set(p[8:]) == set(range(8,12))
                permutations_checked.add((tuple(p),flip))
            moved = tuple(sorted(index[map_word(x,p,flip)] for x in holes))
            assert moved not in cuts
            cuts.add(moved)
            base.append(moved)
    n = len(domain)
    with path.with_suffix('.cnf').open() as f:
        assert f.readline().split() == ['p','cnf',str(n),str(len(base))]
        for row, clause in zip(f, base, strict=True):
            assert tuple(map(int,row.split())) == (*clause,0)
    assert records[-1]['palettes'] == count and records[-1]['cuts'] == len(cuts)
    print('PASS:', path.name, n, 'vertices,', count, 'partial palettes,', len(cuts),
          'validated transports; rebuilt DIMACS exactly.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--colors', type=int, default=13)
    parser.add_argument('--lower', type=Path, default=HERE/'lower.jsonl')
    parser.add_argument('--third', type=Path, default=HERE/'third.jsonl')
    args = parser.parse_args()
    lower, third = check_geometry()
    check_full(args.lower, lower, args.colors-2)
    check_sat(args.third, third, args.colors-3)


if __name__ == '__main__':
    main()
