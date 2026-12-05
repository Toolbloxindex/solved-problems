"""Check example inputs against the earlier wing and projection conditions."""
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import random


ROOT = (0, 255, 3855)
MASK = 4095
LOW_WINGS = tuple(1 | sum(1 << i for i in triple) for triple in combinations(range(1,8),3))
SEPARATORS = [sum(1 << k for k,w in enumerate(LOW_WINGS) if (w & ((1 << i) | (1 << j))).bit_count() == 1)
              for i,j in combinations(range(8),2)]
BALLS = [(c,sum(1 << p for p in range(16) if (c^p).bit_count() <= 2))
         for c in range(16) if c.bit_count() <= 2]
BLOCKERS = [[sum(1 << k for k,w in enumerate(LOW_WINGS) if
                 max((w^v).bit_count(),(255^w^v).bit_count()) > 4+r)
             for v in range(256)] for r in range(5)]


def distance(x,y):
    return (x^y).bit_count()


@lru_cache(maxsize=None)
def pack(edge):
    inside = [i for i in range(12) if (edge >> i) & 1]
    outside = [i for i in range(12) if not ((edge >> i) & 1)]
    order = inside + outside
    return tuple(sum(((x >> i) & 1) << j for j,i in enumerate(order)) for x in range(4096))


def earlier(points, a,b):
    permutation = pack(a^b)
    merged = occupied = strong = 0
    for x in points:
        y = permutation[x^a]
        v, p = y & 255, y >> 8
        blocked = BLOCKERS[p.bit_count()][v]
        merged |= blocked
        occupied |= 1 << p
        if blocked.bit_count() > 1:
            strong |= 1 << p
    if merged.bit_count() <= 10:
        return 'stage6'
    if any((merged & separator).bit_count() <= 1 for separator in SEPARATORS):
        return 'stage7-separating'
    if any((occupied & ~ball).bit_count() <= 1 and not (strong & ball & ~(1 << c)) for c,ball in BALLS):
        return 'stage8-including-stage7-projection'
    return None


def edge_data(points):
    assert len(set(points)) == len(points)
    relations = {x:set() for x in points}
    for x,y in combinations(points,2):
        d = distance(x,y)
        assert d <= 8
        if d == 8:
            relations[x].add(y)
            relations[y].add(x)
    return relations


def four_clique(relations):
    for x, near in relations.items():
        for y in near:
            if y <= x:
                continue
            for z in near & relations[y]:
                if z <= y:
                    continue
                if any(w > z for w in near & relations[y] & relations[z]):
                    return True
    return False


def check(points):
    assert all(x.bit_count() % 2 == 0 for x in points)
    assert set(ROOT) <= set(points)
    neighborhood = edge_data(points)
    assert not four_clique(neighborhood)
    single = [x for x in points if len(set(ROOT) & neighborhood[x]) == 1]
    assert single and all(distance(15,x) <= 4 for x in single)
    edge_count = 0
    for x in points:
        for y in neighborhood[x]:
            if y > x:
                if earlier(points,x,y):
                    return None
                edge_count += 1
    return dict(points=len(points), edges=edge_count, single=len(single), outside_median_ball=sum(distance(15,x)>4 for x in points))


def greedy(rng):
    words = [x for x in range(4096) if not x.bit_count() % 2
             and max(ds := [distance(a,x) for a in ROOT]) <= 8
             and (ds.count(8) != 1 or distance(x,15) <= 4)]
    sample = list(ROOT)
    chosen = set(sample)
    for x in rng.sample(words,len(words)):
        if x in chosen or any(distance(x,y) > 8 for y in sample):
            continue
        near = [y for y in sample if distance(x,y) == 8]
        if any(distance(y,z)==8 and (x^y^z) in chosen for y,z in combinations(near,2)):
            continue
        sample.append(x)
        chosen.add(x)
    return sorted(sample)


def main():
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    p.add_argument('--search',type=int)
    p.add_argument('--colors',type=Path)
    args = p.parse_args()
    if args.search is None:
        points = json.loads(args.path.read_text())
        stats = check(points)
        assert stats
        if args.colors:
            rows = json.loads(args.colors.read_text())
            colors = dict(rows)
            assert len(colors) == len(rows) and set(colors) == set(points)
            assert all(type(c) is int and c in range(13) for c in colors.values())
            assert all(distance(x,y) != 8 for x,y in combinations(points,2) if colors[x] == colors[y])
            stats['colors'] = len(set(colors.values()))
        print(stats)
        return
    rng = random.Random(490971)
    for i in range(args.search):
        points = greedy(rng)
        if not any(sum(distance(x,a)==8 for a in ROOT)==1 for x in points):
            continue
        stats = check(points)
        if stats:
            with args.path.open('x') as out:
                json.dump(points,out,separators=(',',':'))
                print(file=out)
            print('trial',i,stats)
            return
    print('No example in',args.search,'trials')


if __name__ == '__main__':
    main()
