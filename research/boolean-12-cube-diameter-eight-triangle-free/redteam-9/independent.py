"""Independent Stage 9 reconstruction, RUP replay, and end-to-end controls."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

STAGE = Path(__file__).resolve().parents[1] / 'stage-9'
COORDINATES = tuple(1 << i for i in range(12))
SUPPORT = tuple(frozenset(bit for bit in COORDINATES if word & bit)
                for word in range(4096))
EDGE, PIN = 255, 783


def distance(left, right):
    return len(SUPPORT[left] ^ SUPPORT[right])


def outside_weight(word):
    return len(SUPPORT[word] - SUPPORT[EDGE])


def rows(name):
    return [json.loads(line) for line in (STAGE / name).read_text().splitlines()]


def permute(word, destinations):
    return sum(destinations[bit.bit_length() - 1] for bit in SUPPORT[word])


def domains():
    # Generate by block compositions, independently of the radius test.
    words = sorted(sum(low) + sum(high)
                   for j in range(3) for i in range(2 + j, 7 - j)
                   if (i + j) % 2 == 0
                   for low in combinations(COORDINATES[:8], i)
                   for high in combinations(COORDINATES[8:], j))
    assert words == [x for x in range(4096) if distance(x, 0) % 2 == 0
                     and max(distance(x, 0), distance(x, EDGE)) <= 6]
    assert Counter(map(outside_weight, words)) == {0: 126, 1: 448, 2: 420}
    lower = [x for x in words if outside_weight(x) <= 1]
    upper = [x for x in words if distance(x, PIN) <= 6]
    assert len(lower) == 574 and len(upper) == 715 and PIN in upper
    pin_orbit = set()
    for low in combinations(COORDINATES[:8], 4):
        for high in combinations(COORDINATES[8:], 2):
            images = (*low, *sorted(SUPPORT[EDGE] - set(low)), *high,
                      *sorted(set(COORDINATES[8:]) - set(high)))
            assert set(images) == set(COORDINATES)
            assert permute(0, images) == 0 and permute(EDGE, images) == EDGE
            pin_orbit.add(permute(PIN, images))
    assert pin_orbit == {x for x in words if outside_weight(x) == 2}
    print('Geometry: 994 double-trim words, 574 lower, 715 upper, 420 pins in one orbit.')
    return lower, upper


def colors_for(record, words, limit, *, partial):
    colors = record['colors']
    assert len(colors) == len(words)
    assert all(type(c) is int and -int(partial) <= c < limit for c in colors)
    result = {word: c for word, c in zip(words, colors, strict=True) if c >= 0}
    assert all(result[u] != result[v] or distance(u, v) != 8
               for u, v in combinations(result, 2))
    return result


def rebuild(upper):
    number = {word: i for i, word in enumerate(upper, 1)}
    negatives = [(-number[u], -number[v]) for u, v in combinations(upper, 2)
                 if distance(u, v) >= 9]
    raw = rows('third.jsonl')
    assert len(raw) == 5
    assert raw[-1]['status'] == 'unsat'
    domain = set(upper)
    positives = []
    covers = []
    palette_sizes = []
    flips = Counter()
    for row in raw[:-1]:
        palette = colors_for(row, upper, 10, partial=True)
        palette_sizes.append(len(palette))
        for permutation, shift in row['placements']:
            assert sorted(permutation) == list(range(12))
            assert type(shift) is int and 0 <= shift < 4096
            destinations = [COORDINATES[i] for i in permutation]
            image = {u: permute(u, destinations) ^ shift for u in upper}
            assert set(image.values()) == domain
            assert {shift, permute(EDGE, destinations) ^ shift} == {0, EDGE}
            assert image[PIN] == PIN
            holes = domain - {image[u] for u in palette}
            positives.append(tuple(sorted(number[u] for u in holes)))
            covers.append((palette, destinations, shift, holes))
            flips[shift] += 1
    assert len(negatives) == 5180 and len(set(positives)) == len(positives) == 4495
    assert all(positives)  # No vacuous empty cover clause in the supplied bank.
    clauses = negatives + positives
    with (STAGE / 'third.cnf').open() as stream:
        assert next(stream).split() == ['p', 'cnf', '715', '9675']
        for clause, line in zip(clauses, stream, strict=True):
            assert tuple(map(int, line.split())) == (*clause, 0)
    print(f'CNF: 5180 forbidden pairs, 4495 palette complements, exact DIMACS match. '
          f'Palette sizes {palette_sizes}; shift counts {dict(sorted(flips.items()))}.')
    return clauses, covers


def replay(clauses, text):
    """Validate the all-positive-hint LRAT fragment as ordered unit propagation."""
    live = dict(enumerate(clauses, 1))
    last_id = len(live)
    added = deleted = 0
    empty_id = None
    for row in text.splitlines():
        number, *fields = row.split()
        number = int(number)
        assert empty_id is None
        if fields[0] == 'd':
            assert number == last_id and fields[-1] == '0'
            for field in fields[1:-1]:
                del live[int(field)]
                deleted += 1
            continue
        assert number > last_id
        items = list(map(int, fields))
        split = items.index(0)
        clause, hints = items[:split], items[split + 1:-1]
        assert len(clause) == len(set(clause)) and items[-1] == 0 and hints
        assert all(1 <= abs(lit) <= 715 and -lit not in clause for lit in clause)
        false = set(clause)  # Assume the negation of the candidate clause.
        for index, hint in enumerate(hints):
            assert hint > 0 and hint in live
            remaining = set(live[hint]) - false
            if index == len(hints) - 1:
                assert not remaining, (number, hint, 'no conflict')
            else:
                assert len(remaining) == 1, (number, hint, 'not unit')
                unit = remaining.pop()
                assert -unit not in false, (number, hint, 'already satisfied')
                false.add(-unit)
        live[number] = tuple(clause)
        last_id = number
        added += 1
        if not clause:
            empty_id = number
    assert empty_id is not None, 'missing empty clause'
    return added, deleted, empty_id


def neighborhoods(points):
    adjacent = {x: {y for y in points if distance(x, y) == 8} for x in points}
    assert all(not (adjacent[x] & adjacent[y]) for x in points for y in adjacent[x])
    return adjacent


def partition(points, lower, covers):
    """Exercise normalization, restriction of palettes, and parity reuse."""
    assert max(distance(u, v) for u, v in combinations(points, 2)) == 8
    neighborhoods(points)
    result = {}
    branches = []
    for parity in (0, 1):
        same = sorted(x for x in points if distance(x, 0) % 2 == parity)
        edge = next(((u, v) for u, v in combinations(same, 2) if distance(u, v) == 8), None)
        if edge is None:
            result.update(dict.fromkeys(same, 0))
            branches.append('edgeless')
            continue
        u, v = edge
        low = SUPPORT[u ^ v]
        order = sorted(low) + sorted(set(COORDINATES) - low)
        normalized = {sum(COORDINATES[i] for i, bit in enumerate(order)
                          if (x ^ u) & bit): x for x in same}
        adjacent = neighborhoods(normalized)
        paint = dict.fromkeys(adjacent[0], 0) | dict.fromkeys(adjacent[EDGE], 1)
        residual = normalized.keys() - paint.keys()
        assert 0 not in residual and EDGE not in residual
        pin = next((x for x in sorted(residual) if outside_weight(x) == 2), None)
        if pin is None:
            paint.update({x: lower[x] + 2 for x in residual})
            branches.append('lower')
        else:
            neighbors = adjacent[pin] & residual
            paint.update(dict.fromkeys(neighbors, 2))
            residual -= neighbors
            assert pin in residual
            order = (sorted(SUPPORT[pin] & SUPPORT[EDGE])
                     + sorted(SUPPORT[EDGE] - SUPPORT[pin])
                     + sorted(SUPPORT[pin] - SUPPORT[EDGE])
                     + sorted(set(COORDINATES[8:]) - SUPPORT[pin]))
            canonical = {x: sum(COORDINATES[i] for i, bit in enumerate(order)
                                if x & bit) for x in residual}
            assert canonical[pin] == PIN
            needed = set(canonical.values())
            palette, destinations, shift, _ = next(
                cover for cover in covers if needed.isdisjoint(cover[3]))
            transported = {permute(x, destinations) ^ shift: c for x, c in palette.items()}
            paint.update({x: transported[y] + 3 for x, y in canonical.items()})
            branches.append('upper with neighbors' if neighbors else 'upper without neighbors')
        result.update({x: paint[y] for y, x in normalized.items()})
    assert result.keys() == set(points) and set(result.values()) <= set(range(13))
    assert all(distance(u, v) <= 7 for u, v in combinations(points, 2)
               if result[u] == result[v])
    return branches


def reject(operation):
    try:
        operation()
    except (AssertionError, KeyError):
        return
    raise AssertionError('negative control was accepted')


def boundaries(lower, covers):
    assert partition((0, 255, 263, 1), lower, covers) == ['lower', 'edgeless']
    assert partition((0, 255, PIN, 1), lower, covers) == ['upper without neighbors', 'edgeless']
    assert partition((0, 255, PIN, 48, 80, 1), lower, covers) == ['upper with neighbors', 'edgeless']
    assert partition((0, 255, 1, 254), lower, covers) == ['lower', 'lower']
    mixed = (0, 255, PIN, 48, 80, 17, 1, 254)
    assert distance(17, PIN) == 6 and distance(17, EDGE) == 6
    assert partition(mixed, lower, covers) == ['upper with neighbors', 'lower']
    assert partition(tuple(x ^ 1 for x in mixed), lower, covers) == ['lower', 'upper with neighbors']
    fixture = (0, 255, 831, 3155, 2925)
    edges = neighborhoods(fixture)
    seen = {0}
    for _ in fixture:
        seen |= set().union(*(edges[x] for x in seen))
    assert seen == set(fixture)
    assert not any(all(distance(x, c) == 4 for x in fixture) for c in range(4096))
    partition(fixture, lower, covers)
    reject(lambda: partition((0, 255, 3855), lower, covers))
    reject(lambda: partition((0, 255, 511), lower, covers))
    reject(lambda: colors_for({'colors': [0, 0]}, [0, EDGE], 8, partial=False))
    print('Boundary controls: both branches, odd parity normalization, third pin retained, '
          'non-centred connected fixture, and rejected triangle/diameter-nine/bad-color inputs.')


def main():
    lower, upper = domains()
    [record] = [row for row in rows('lower.jsonl') if 'colors' in row]
    full_palette = colors_for(record, lower, 8, partial=False)
    print(f'Lower palette: {len(full_palette)} colored words, {len(set(full_palette.values()))} colors.')
    clauses, covers = rebuild(upper)
    trace = (STAGE / 'third.lrat').read_text()
    added, deleted, empty_id = replay(clauses, trace)
    assert added == 639 and empty_id == 14361
    print(f'LRAT: {added} ordered RUP additions, {deleted} deletions, empty clause {empty_id}.')
    prefix, final = trace.strip().rsplit('\n', 1)
    reject(lambda: replay(clauses, prefix))
    reject(lambda: replay(clauses, prefix + '\n' + final.split()[0] + ' 0 999999 0\n'))
    print('LRAT controls: missing final clause and nonexistent hint rejected.')
    boundaries(full_palette, covers)


if __name__ == '__main__':
    main()
