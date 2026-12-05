"""Independent Stage 10 semantic, LRAT, and case-boundary replay."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

STAGE = Path(__file__).resolve().parents[1] / 'stage-10'
CUBE = range(1 << 12)
ANCHORS = (0, 0x0ff, 0xf0f)


def distance(left, right):
    return (left ^ right).bit_count()


def median(a, b, c):
    return a ^ ((a ^ b) & (a ^ c))


def geometry():
    a, b, c = ANCHORS
    center = median(a, b, c)
    assert center == 15
    all_cases = Counter()
    words = []
    peeled = []
    completion = []
    for word in CUBE:
        radii = [distance(word, anchor) for anchor in ANCHORS]
        if word.bit_count() % 2 or max(radii) > 8:
            continue
        shell = distance(word, center)
        near = radii.count(8)
        all_cases[near, shell] += 1
        if near <= 1:
            peeled.append(word)
        if near == 0 or (near == 1 and shell <= 4):
            words.append(word)
        if near == 3:
            completion.append(word)
    assert sum(all_cases.values()) == 1847
    assert completion == [a ^ b ^ c]
    small = Counter((distance(word, center), sum(distance(word, x) == 8 for x in ANCHORS))
                    for word in words)
    assert small == {(0, 0): 1, (2, 0): 66, (4, 0): 288, (6, 0): 216, (4, 1): 204}
    blocks = [tuple(i for i in range(12) if (anchor ^ center) >> i & 1) for anchor in ANCHORS]
    assert sorted(sum((list(block) for block in blocks), [])) == list(range(12))
    weights = Counter()
    pin_sizes = {}
    for word in CUBE:
        if word.bit_count() % 2:
            continue
        radii = [distance(word, anchor) for anchor in ANCHORS]
        if max(radii) <= 8 and radii.count(8) == 1:
            profile = tuple(sorted(sum(((word ^ center) >> i) & 1 for i in block)
                                   for block in blocks))
            weights[profile] += 1
            if sum(profile) > 4:
                possible = sum(distance(word, other) <= 8 for other in peeled)
                pin_sizes.setdefault(profile, set()).add(possible)
    assert set(weights) == {(0, 1, 3), (0, 2, 2), (1, 2, 3), (2, 3, 3)}
    # Include the singletons exactly at the boundary, and distinguish shell-six
    # core points from shell-six singleton points.
    print('Anchor-neighbor / median-distance distribution:', sorted(all_cases.items()), flush=True)
    print('Single-anchor block profiles:', sorted(weights.items()), flush=True)
    assert len(peeled) == 1639
    assert pin_sizes == {(1, 2, 3): {1583}, (2, 3, 3): {1573}}
    print(f'Single-point proximity trims from {len(peeled)} words: {pin_sizes}.', flush=True)
    assert len(words) == 775
    return words


def read_jsonl(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def rebuild(words):
    palette_data = read_jsonl(STAGE / 'shell4-peeled.jsonl')
    metadata, *palettes, trailer = palette_data
    assert (metadata['q'], metadata['full'], metadata['groups'], metadata['cliques'],
            metadata['pin'], metadata['single_weights']) == (10, False, 3, 0, [], [4])
    assert len(palettes) == 4 and trailer['status'] == 'unsat'
    variables = {word: i for i, word in enumerate(words, 1)}
    pairs = [(variables[u], variables[v], distance(u, v)) for u, v in combinations(words, 2)]
    forbidden = [(-i, -j) for i, j, radius in pairs if radius > 8]
    edges = [(i - 1, j - 1) for i, j, radius in pairs if radius == 8]
    cuts = []
    first_palette_identity = None
    for palette_index, row in enumerate(palettes):
        colors = row['colors']
        assert len(colors) == len(words)
        assert all(type(c) is int and -1 <= c < 10 for c in colors)
        assert all(colors[i] < 0 or colors[j] < 0 or colors[i] != colors[j] for i, j in edges)
        for positions, xor in row['placements']:
            assert sorted(positions) == list(range(12)) and type(xor) is int and xor in CUBE
            bits = [1 << p for p in positions]

            def move(word):
                return xor ^ sum(bits[i] for i in range(12) if word >> i & 1)

            assert {move(a) for a in ANCHORS} == set(ANCHORS)
            assert move(median(*ANCHORS)) == median(*ANCHORS)
            image = [move(word) for word in words]
            assert set(image) == set(words)
            domain = {u: c for u, c in zip(image, colors, strict=True) if c >= 0}
            missing = tuple(sorted(variables[u] for u in variables.keys() - domain.keys()))
            cuts.append(missing)
            if palette_index == 0 and xor == 0 and positions == list(range(12)):
                first_palette_identity = domain
    assert len(forbidden) == 4644 and len(cuts) == len(set(cuts)) == 4072
    assert trailer['cuts'] == 4072 and trailer['palettes'] == 4 and all(cuts)
    with (STAGE / 'shell4-peeled.cnf').open() as source:
        assert next(source).split() == ['p', 'cnf', '775', '8716']
        clauses = []
        for line in source:
            *clause, end = map(int, line.split())
            assert end == 0 and all(0 < abs(lit) <= 775 for lit in clause)
            clauses.append(tuple(clause))
    assert clauses == forbidden + cuts
    print('Semantics: 4 proper palettes, 4,072 placements, 4,644 pair clauses, exact DIMACS match.', flush=True)
    assert first_palette_identity is not None
    return clauses, first_palette_identity


def replay_lrat(clauses):
    """Replay this certificate's ordered RUP fragment, without a SAT solver."""
    database = dict(enumerate(clauses, 1))
    last_id = len(database)
    additions = deletions = 0
    empty_id = None
    with (STAGE / 'shell4.lrat').open() as proof:
        for line in proof:
            assert empty_id is None
            label, *fields = line.split()
            index = int(label)
            if fields[0] == 'd':
                assert index == last_id and fields[-1] == '0'
                for old in fields[1:-1]:
                    del database[int(old)]
                    deletions += 1
                continue
            assert index > last_id
            last_id = index
            tokens = [int(field) for field in fields]
            split = tokens.index(0)
            assert tokens[-1] == 0
            candidate = tuple(tokens[:split])
            assert all(0 < abs(lit) <= 775 for lit in candidate)
            hints = tokens[split + 1:-1]
            assert hints and all(0 < hint < index for hint in hints)
            false = set(candidate)
            for i, hint in enumerate(hints):
                used = database[hint]
                assert not any(-lit in false for lit in used)
                remaining = [lit for lit in used if lit not in false]
                if i == len(hints) - 1:
                    assert not remaining, (index, hint, remaining)
                else:
                    assert len(remaining) == 1, (index, hint, remaining)
                    false.add(-remaining[0])
            database[index] = candidate
            additions += 1
            if not candidate:
                empty_id = index
    assert empty_id == 44238 and additions == 21864
    print(f'LRAT: {additions} ordered RUP additions, {deletions} deletions, empty clause {empty_id}.', flush=True)


def graph(points):
    assert len(set(points)) == len(points)
    near = {x: set() for x in points}
    for x, y in combinations(points, 2):
        radius = distance(x, y)
        assert radius <= 8
        if radius == 8:
            near[x].add(y)
            near[y].add(x)
    return near


def triangles(near):
    for a, neighbors in near.items():
        for b in neighbors:
            if a < b:
                common = neighbors & near[b]
                # Any pair adjacent within an edge's common neighbors closes K4.
                assert all(not near[c] & common for c in common)
                yield from ((a, b, c) for c in common if b < c)


def old_criteria(points, near):
    """Apply the three previous edge criteria from the theorem definitions."""
    mask = 4095
    edge_sizes = Counter()
    for a, neighbors in near.items():
        for b in neighbors:
            if b <= a:
                continue
            difference = a ^ b
            agree = mask ^ difference
            positions = [1 << i for i in range(12) if difference >> i & 1]
            projections = [1 << i for i in range(12) if agree >> i & 1]
            wing_supports = [sum(bits) for bits in combinations(positions, 4) if positions[0] in bits]
            wings = [(a ^ (agree | wing), a ^ (mask ^ wing)) for wing in wing_supports]
            assert len(wings) == 35
            blockers = {x: sum(1 << index for index, (u, v) in enumerate(wings)
                               if max(distance(x, u), distance(x, v)) > 8) for x in points}
            merged = 0
            for blocked in blockers.values():
                merged |= blocked
            compatible = 35 - merged.bit_count()
            tightest = max(sum(not (merged >> index & 1) for index, wing in enumerate(wing_supports)
                               if (wing & (i | j)).bit_count() == 1)
                           for i, j in combinations(positions, 2))
            assert compatible < 25 and tightest < 19
            occupied = {(x ^ a) & agree for x in points}
            for size in range(3):
                for center_bits in combinations(projections, size):
                    center = sum(center_bits)
                    outside = {x for x in occupied if distance(x, center) > 2}
                    if len(outside) <= 1:
                        assert any((x ^ a) & agree not in outside | {center}
                                   and blockers[x].bit_count() > 1 for x in points)
            edge_sizes['edges'] += 1
            edge_sizes['max compatible'] = max(edge_sizes['max compatible'], compatible)
            edge_sizes['max separating compatible'] = max(edge_sizes['max separating compatible'], tightest)
    return edge_sizes


def boundary(identity):
    points = json.loads((STAGE / 'boundary-example.json').read_text())
    colors = dict(json.loads((STAGE / 'boundary-colors.json').read_text()))
    assert set(points) == set(colors) and all(0 <= c < 13 for c in colors.values())
    assert all(x.bit_count() % 2 == 0 for x in points)
    near = graph(points)
    assert ANCHORS in set(triangles(near))
    a, b, c = ANCHORS
    common = [near[a] & near[b], near[a] & near[c], near[b] & near[c]]
    assert sum(map(len, common)) == len(set.union(*common))
    residual = set(points) - set.union(*common)
    cases = Counter(len(set(ANCHORS) & near[x]) for x in points if distance(x, median(*ANCHORS)) > 4)
    assert sum(cases.values()) == 46 and 1 not in cases and 3 not in cases
    assert sum(len(set(ANCHORS) & near[x]) == 1 for x in points) == 43
    assert residual <= identity.keys()
    assert all(colors[x] == identity[x] for x in residual)
    assert all(distance(u, v) <= 7 for u, v in combinations(points, 2) if colors[u] == colors[v])
    edges = old_criteria(points, near)
    assert edges['edges'] == 2913
    # The component containing the designated triangle must fit the shell if
    # the centered theorem is to be applied to that component.
    component = {a}
    frontier = {a}
    while frontier:
        frontier = set.union(*(near[x] for x in frontier)) - component
        component.update(frontier)
    best_radius = min(max(distance(x, candidate) for x in component) for candidate in CUBE)
    assert best_radius > 4
    # All conditions, including the radius-four boundary, survive odd shifts.
    shift = 1
    shifted = [x ^ shift for x in points]
    moved = tuple(x ^ shift for x in ANCHORS)
    odd_graph = graph(shifted)
    assert all(x.bit_count() % 2 for x in shifted)
    assert all(distance(x, median(*moved)) <= 4 for x in shifted
               if len(set(moved) & odd_graph[x]) == 1)
    print(f'Boundary: {len(points)} vertices, {len(residual)} after peeling, {dict(cases)} outside by anchor degree, '
          f'{len(set(colors.values()))} colors, {dict(edges)}. Triangle component size {len(component)}, '
          f'best cube-centre radius {best_radius}. Odd shift passes.', flush=True)


def controls():
    profiles = Counter()
    for row in read_jsonl(STAGE / 'unpeeled-exact.jsonl'):
        points = row.get('witness')
        if points is None:
            continue
        assert all(x.bit_count() % 2 == 0 for x in points)
        near = graph(points)
        index = {x: 1 << i for i, x in enumerate(points)}
        masks = {x: sum(index[y] for y in near[x]) for x in points}
        outside = {}
        fewest = len(points)
        for a, b, c in triangles(near):
            m = median(a, b, c)
            if m not in outside:
                outside[m] = sum(index[x] for x in points if distance(x, m) > 4)
            u, v, w = masks[a], masks[b], masks[c]
            exactly_one = (u ^ v ^ w) & ~(u & v & w)
            fewest = min(fewest, (exactly_one & outside[m]).bit_count())
        assert 0 < fewest < len(points)
        profiles[fewest] += 1
    assert sum(profiles.values()) == 20 and min(profiles) == 28 and max(profiles) == 46
    print('Controls: all 20 exact pilot inputs fail the median criterion at every triangle:', sorted(profiles.items()), flush=True)


if __name__ == '__main__':
    clauses, identity = rebuild(geometry())
    replay_lrat(clauses)
    boundary(identity)
    controls()
