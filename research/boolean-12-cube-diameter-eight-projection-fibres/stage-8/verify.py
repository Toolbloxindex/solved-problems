"""Reconstruct cover CNFs from geometry and independently check every palette."""
import argparse
from itertools import combinations, permutations
from math import comb
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
EDGE = 255
EDGE_POSITIONS = frozenset(range(8))
OUTSIDE = frozenset(range(8, 12))
SUPPORT = [frozenset(i for i in range(12) if (word >> i) & 1) for word in range(4096)]
DOMAIN = [word for word, support in enumerate(SUPPORT)
          if len(support) % 2 == 0 and max(len(support), len(support ^ EDGE_POSITIONS)) <= 8]
WINGS = [(OUTSIDE | set(part), OUTSIDE | (EDGE_POSITIONS - set(part)))
         for part in combinations(range(8), 4) if 0 in part]
BLOCKED = {word: sum(len(SUPPORT[word] ^ a) > 8 or len(SUPPORT[word] ^ b) > 8
                     for a, b in WINGS) for word in DOMAIN}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_palette(domain, colors):
    require(len(colors) == len(domain), 'palette length mismatch')
    require(all(type(c) is int and -1 <= c < 13 for c in colors), 'invalid color index')
    for c in range(13):
        part = [SUPPORT[x] for x, color in zip(domain, colors) if color == c]
        require(all(len(x ^ y) != 8 for x, y in combinations(part, 2)),
                f'distance-eight edge inside color {c}')
    return [word for word, color in zip(domain, colors) if color == -1]


def check_cover(domain, palettes, cuts, output):
    variables = {word: j for j, word in enumerate(domain, 1)}
    clauses = [[variables[0]], [variables[EDGE]]]
    clauses.extend([-variables[x], -variables[y]] for x, y in combinations(domain, 2)
                   if len(SUPPORT[x] ^ SUPPORT[y]) > 8)
    palette_holes = [check_palette(domain, colors) for colors in palettes]
    seen = set()
    domain_set = set(domain)
    checked_moves = set()
    for cut in cuts:
        require(len(cut) in (3, 4), 'invalid cover cut record')
        index, movable, shift = cut[:3]
        outside = cut[3] if len(cut) == 4 else (0, 1, 2, 3)
        require(type(index) is int and 0 <= index < len(palettes), 'invalid palette index')
        require(sorted(movable) == list(range(8)) and shift in (0, EDGE), 'invalid edge isometry')
        require(sorted(outside) == list(range(4)), 'invalid outside permutation')
        projection = [mask(outside[i] for i in range(4) if (t >> i) & 1) for t in range(16)]
        key = tuple(outside), shift
        if key not in checked_moves:
            require({((x & EDGE) ^ shift) + (projection[x >> 8] << 8) for x in domain} == domain_set,
                    'the cover cut moves the trim')
            checked_moves.add(key)
        # Every trim is invariant under every permutation of the eight edge coordinates.
        holes = []
        for word in palette_holes[index]:
            moved = (projection[word >> 8] << 8) + mask(movable[i] for i in SUPPORT[word] & EDGE_POSITIONS)
            holes.append(variables[moved ^ shift])
        clause = tuple(sorted(holes))
        require(clause not in seen, 'duplicate cover cut')
        seen.add(clause)
        clauses.append(clause)
    with output.open('w') as stream:
        print(f'p cnf {len(domain)} {len(clauses)}', file=stream)
        for clause in clauses:
            print(*clause, 0, file=stream)
    print(output.name, 'vertices', len(domain), 'clauses', len(clauses), 'cuts', len(cuts),
          'palettes', len(palettes), 'holes', tuple(map(len, palette_holes)))


def mask(positions):
    return sum(1 << i for i in positions)


def fibre_orbits(count):
    projections = [frozenset(i for i in range(4) if (word >> i) & 1) for word in range(16)]
    classes = {}
    for center, center_set in enumerate(projections):
        if len(center_set) > 2:
            continue
        choices = [z for z, support in enumerate(projections) if len(support ^ center_set) > 2]
        for extra in combinations(choices, count):
            images = []
            for p in permutations(range(4)):
                image_center = mask(p[i] for i in center_set)
                image_extra = tuple(sorted(mask(p[i] for i in projections[z]) for z in extra))
                images.append((image_center, image_extra))
            rep = min(images)
            classes[rep] = classes.get(rep, 0) + 1
    require(sum(classes.values()) == 11 * comb(5, count), 'wrong labelled pattern census')
    print('outside fibres', count, 'orbits', len(classes), 'labelled patterns', sum(classes.values()),
          'orbit sizes', [classes[key] for key in sorted(classes)])
    return classes


def fibre_domain(center, extra, free_center):
    return [x for x in DOMAIN if (x >> 8 in extra or (free_center and x >> 8 == center) or
            (len((SUPPORT[x] ^ SUPPORT[center << 8]) & OUTSIDE) <= 2 and BLOCKED[x] <= 1))]


def check_conditional():
    row = json.loads((HERE / 'conditional-3591.json').read_text())
    anchor = 3591
    require(row['exception'] == anchor and anchor in DOMAIN, 'wrong conditional anchor')
    core = fibre_domain(1, (15,), True)
    require(anchor not in core, 'conditional anchor must be outside the core')
    domain = sorted([anchor, *(x for x in core if len(SUPPORT[x] ^ SUPPORT[anchor]) <= 8)])
    require([x for x, _ in row['colors']] == domain, 'conditional trim mismatch')
    require(not check_palette(domain, [c for _, c in row['colors']]), 'conditional coloring has holes')
    print('conditional-3591', 'vertices', len(domain), 'full coloring')


def check_fibres(count, free_center):
    prefix = 'freecenter' if free_center else f'fibre{count}'
    palette_file = HERE / f'{prefix}.jsonl'
    rows = {}
    for line in palette_file.read_text().splitlines():
        row = json.loads(line)
        key = row['center'], tuple(row['exception'])
        require(key not in rows, f'duplicate fibre orbit {key}')
        rows[key] = row['colors']
    if free_center:
        for row in map(json.loads, (HERE / 'fibre1.jsonl').read_text().splitlines()):
            key = row['center'], tuple(row['exception'])
            if key[0] == 3:
                rows[key] = row['colors']
    classes = fibre_orbits(count)
    require(rows.keys() == classes.keys(), 'fibre representative census mismatch')
    for (center, extra), pairs in sorted(rows.items()):
        domain = fibre_domain(center, extra, free_center)
        require([x for x, _ in pairs] == domain, 'fibre trim mismatch')
        colors = [c for _, c in pairs]
        proof_prefix = "fibre1" if free_center and center == 3 else prefix
        stem = HERE / f"{proof_prefix}-{center}-{'-'.join(map(str, extra))}"
        if not check_palette(domain, colors):
            print(stem.name, 'vertices', len(domain), 'full coloring')
            continue
        proof = json.loads(stem.with_suffix('.json').read_text())
        require(proof['center'] == center and tuple(proof['fibres']) == extra, 'wrong orbit proof')
        require(proof['palettes'][0] == colors, 'wrong first palette')
        check_cover(domain, proof['palettes'], proof['cuts'], stem.with_suffix('.cnf'))


def check_bound(bound):
    stem = HERE / f'weak-{bound}'
    proof = json.loads(stem.with_suffix('.json').read_text())
    require(proof['bound'] == bound, 'wrong blocker threshold')
    domain = [x for x in DOMAIN if BLOCKED[x] <= bound]
    check_cover(domain, proof['palettes'], proof['cuts'], stem.with_suffix('.cnf'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--fibres', type=int)
    mode.add_argument('--bound', type=int)
    mode.add_argument('--conditional', action='store_true')
    parser.add_argument('--free-center', action='store_true')
    args = parser.parse_args()
    require(not args.free_center or args.fibres == 1, 'free center checker expects one fibre')
    require(len(DOMAIN) == 1914 and len(WINGS) == 35, 'unexpected normalized geometry')
    if args.fibres is not None:
        check_fibres(args.fibres, args.free_center)
    elif args.conditional:
        check_conditional()
    else:
        check_bound(args.bound)


if __name__ == '__main__':
    main()
