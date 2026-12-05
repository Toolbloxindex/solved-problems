#!/usr/bin/env python3
"""Verify actual pointwise coverage, with no generator, SAT, or stage checker imports.
Run from campaign root; emits geometry-derived input for the separate orbit census.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path


def need(ok, issue):
    if not ok:
        raise ValueError(issue)


def rejected(test, issue):
    try:
        test()
    except ValueError as exc:
        need(str(exc).startswith(issue), f'wrong failure: {exc}')
        print('negative control rejected:', exc)
        return
    raise ValueError('negative control passed')


def ham(x, y):
    return (x ^ y).bit_count()


@lru_cache(maxsize=None)
def placement_inverse(p):
    # p[i] is the image of coordinate i. Given a target low byte, pull it back.
    return tuple(sum(((y >> p[i]) & 1) << i for i in range(8)) for y in range(256))


def proper(colors):
    for c in range(13):
        pts = [x for x, col in enumerate(colors) if col == c]
        for x, y in combinations(pts, 2):
            need(ham(x, y) != 8, f'color conflict {x},{y} in {c}')


def cover(colors, r, trim):
    inverse = placement_inverse(tuple(r['map']))
    for x in trim:
        y = (x & 3840) | inverse[x & 255]
        need(colors[y] >= 0, f'uncolored trim vertex {x} (pullback {y}), representative {r["rep"]}')


def main():
    cert = Path('stage-6/cert25/orbit-covers.jsonl')
    config, *rows = map(json.loads, cert.read_text().splitlines())
    need(config == {'m': 10}, 'wrong threshold')
    anchors = (0, 255)
    domain = [x for x in range(4096) if x.bit_count() % 2 == 0 and max(ham(x, a) for a in anchors) <= 8]
    common = [x for x in range(4096) if all(ham(x, a) == 8 for a in anchors)]
    pairs = [(a, b) for a, b in combinations(common, 2) if ham(a, b) == 8]
    need(len(common) == 70 and len(pairs) == 35, 'wrong clique census')
    need(all((a & 3840) == (b & 3840) == 3840 and (a ^ b) == 255 for a, b in pairs), 'wing shape')
    need(all(ham(a,b) <= 8 for a,b in combinations(common,2)), 'mutually incompatible wings')
    profiles = {x: sum(1 << j for j, (a,b) in enumerate(pairs) if max(ham(x,a),ham(x,b)) > 8) for x in domain}
    for x, b in profiles.items():
        lo = x & 255
        v = (x >> 8).bit_count()
        formula = sum(1 << j for j,(a,_) in enumerate(pairs) if abs(lo.bit_count()-2*(lo & a).bit_count()) > v)
        need(b == formula, 'wrong algebraic mask formula')
    eligible = [x for x in domain if profiles[x].bit_count() <= 10]
    print('geometry: full trim', len(domain), 'eligible', len(eligible), 'full profile-size census', sorted(Counter(m.bit_count() for m in profiles.values()).items()))
    # Every omission count from 0 through 11 occurs in valid examples with no wings present.
    for m in range(12):
        s = (*anchors, *((a & 255) | 768 for a, _ in pairs[:m]))
        need(max(ham(x,y) for x,y in combinations(s,2)) == 8 and not set(s).intersection(common), 'boundary example')
        # Compute compatibility from scratch, including an odd translate and the reversed root.
        for t in (0, 2048, 255):
            st = [x ^ t for x in s]
            actual = sum(all(ham(x, w ^ t) <= 8 for x in st for w in wing) for wing in pairs)
            need(actual == 35-m, 'boundary compatibility count')
    need(profiles[831] == profiles[3264] == 0 and ham(831,3264) == 12, 'trim should not be a diameter-eight set')
    print('boundaries: examples with 0..11 blockers and no wings present (also odd translate/reversed edge); distance-12 pair in zero-omission trim')

    eligible_set = set(eligible)
    pals = {}
    reps = []
    ntrim = []
    usage = Counter()
    for r in rows:
        n = r['p']
        if 'rep' not in r:
            need(type(n) is int and n not in pals and (('centers' in r) != ('colors' in r)), 'bad palette')
            colors = [-1]*4096
            if 'centers' in r:
                cs = r['centers']
                need(len(cs)==len(set(cs))==13 and all(type(x) is int and 0<=x<4096 and x.bit_count()%2 for x in cs), 'bad centers')
                for x in eligible:
                    colors[x] = next((i for i,c in enumerate(cs) if ham(x,c) <= 3), -1)
            else:
                for x,c in r['colors']:
                    need(type(x) is type(c) is int and x in eligible_set and 0<=c<13 and colors[x]<0, 'bad explicit color')
                    colors[x] = c
            proper(colors)
            pals[n] = colors
            continue
        mask, size, p = r['rep'], r['orbit_size'], r['map']
        need(type(mask) is int and 0<=mask<1<<35 and mask.bit_count()==10 and type(size) is int and 0<size<=40320, 'bad mask/size')
        need(len(p)==8 and sorted(p)==list(range(8)) and all(type(i) is int for i in p) and n in pals, 'bad placement')
        trim = [x for x in eligible if profiles[x] & ~mask == 0]
        colors = pals[n]
        cover(colors, r, trim)
        if not reps:
            corrupted = colors.copy()
            corrupted[0] = colors[255]
            rejected(lambda: proper(corrupted), 'color conflict')
            corrupted = colors.copy()
            corrupted[0] = -1
            rejected(lambda: cover(corrupted, r, trim), 'uncolored trim vertex 0 ')
        ntrim.append(len(trim))
        reps.append((mask,size))
        usage[n] += 1
    need(len(reps) == 5563 and len(pals) == 35 and len(usage) == 17, 'wrong transcript counts')
    print('pointwise checks:', len(pals), 'proper palettes;', len(reps), 'covered trims;', len(usage), 'used palettes;', sum(ntrim), 'point placements;', 'trim size range', min(ntrim), max(ntrim))
    out = Path('redteam-6/orbit-input.txt')
    out.write_text(' '.join(str(a & 255) for a,_ in pairs)+'\n'+str(len(reps))+'\n'+''.join(f'{r} {s}\n' for r,s in reps))


if __name__ == '__main__':
    main()
