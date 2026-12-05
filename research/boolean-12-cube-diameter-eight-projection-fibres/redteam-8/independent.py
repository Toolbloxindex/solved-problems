"""Rebuild Stage 8 geometry and independently check the derived LRAT proofs."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
STAGE = HERE.parent / "stage-8"
EDGE = 255
CUBE = range(4096)


def distance(x, y):
    return (x ^ y).bit_count()


def permute(word, destinations):
    return sum(((word >> i) & 1) << j for i, j in enumerate(destinations))


def read_json(name):
    return json.loads((STAGE / name).read_text())


def read_rows(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


DOMAIN = tuple(x for x in CUBE if x.bit_count() % 2 == 0
               and distance(x, 0) <= 8 and distance(x, EDGE) <= 8)
COMMON = [x for x in CUBE if distance(x, 0) == distance(x, EDGE) == 8]
WINGS = [(u, v) for u, v in combinations(COMMON, 2) if distance(u, v) == 8]
BLOCKED = {x: sum(max(distance(x, u), distance(x, v)) > 8 for u, v in WINGS)
           for x in DOMAIN}


def trim(center, exception, *, free_center=True):
    return tuple(x for x in DOMAIN if x >> 8 == exception
                 or (free_center and x >> 8 == center)
                 or (distance(x >> 8, center) <= 2 and BLOCKED[x] <= 1))


def signature(center, exception):
    return center.bit_count(), exception.bit_count(), (center & exception).bit_count()


def check_orbits(representatives):
    canonical = {signature(*pair): pair for pair in representatives}
    assert len(canonical) == len(representatives) == 8
    census = Counter()
    for center in range(16):
        for exception in range(16):
            if distance(center, 0) > 2 or distance(exception, center) <= 2:
                continue
            rep = canonical[signature(center, exception)]
            move = next(p for p in permutations(range(4))
                        if (permute(center, p), permute(exception, p)) == rep)
            image = {((permute(x >> 8, move) << 8) | (x & EDGE))
                     for x in trim(center, exception)}
            assert image == set(trim(*rep))
            census[rep] += 1
    assert sum(census.values()) == 55
    print("labeled trims matched to representatives:", sorted(census.items()))


def check_colors(words, colors):
    assert len(colors) == len(words)
    classes = defaultdict(list)
    for word, color in zip(words, colors):
        assert type(color) is int and -1 <= color <= 12
        classes[color].append(word)
    for color, members in classes.items():
        if color >= 0:
            assert all(distance(x, y) != 8 for x, y in combinations(members, 2))
    return frozenset(classes[-1])


def indexed_colors(rows, expected_words):
    assert tuple(x for x, _ in rows) == expected_words
    return [color for _, color in rows]


@lru_cache(maxsize=256)
def low_permutation(move):
    return tuple(permute(x, move) for x in range(256))


def read_cnf(path, size):
    with path.open() as stream:
        kind, form, n, m = next(stream).split()
        assert (kind, form, int(n)) == ("p", "cnf", size)
        clauses = []
        for line in stream:
            *lits, end = map(int, line.split())
            assert end == 0 and all(0 < abs(lit) <= size for lit in lits)
            clauses.append(tuple(lits))
        assert len(clauses) == int(m)
    return clauses


def audit_case(key, palette_rows):
    words = trim(*key)
    assert 0 in words and EDGE in words
    initial = indexed_colors(palette_rows, words)
    if not check_colors(words, initial):
        print(f"{key}: {len(words)} words, full coloring")
        return None

    center, exception = key
    stem = f"{'fibre1' if center == 3 else 'freecenter'}-{center}-{exception}"
    data = read_json(stem + ".json")
    assert data["center"] == center and data["fibres"] == [exception]
    assert data["palettes"][0] == initial
    holes = [check_colors(words, colors) for colors in data["palettes"]]
    number = {x: j for j, x in enumerate(words, 1)}
    clauses = [(number[0],), (number[EDGE],)]
    clauses.extend((-number[x], -number[y]) for x, y in combinations(words, 2)
                   if distance(x, y) > 8)

    # The trim is a union of complete classes by projection and low weight.
    # This proves invariance under every low permutation without relying on the cuts.
    profiles = {(x >> 8, (x & EDGE).bit_count()) for x in words}
    assert {x for x in CUBE if (x >> 8, (x & EDGE).bit_count()) in profiles} == set(words)
    symmetries = set()
    cuts = set()
    for index, low, shift, *outside in data["cuts"]:
        assert type(index) is int and 0 <= index < len(holes)
        assert sorted(low) == list(range(8)) and shift in (0, EDGE) and len(outside) <= 1
        high = tuple(outside[0]) if outside else tuple(range(4))
        assert sorted(high) == list(range(4))
        high_map = tuple(permute(x, high) for x in range(16))
        if (high, shift) not in symmetries:
            assert {(high_map[p], 8 - w if shift else w) for p, w in profiles} == profiles
            symmetries.add((high, shift))
        low_map = low_permutation(tuple(low))
        cut = tuple(sorted(number[((high_map[x >> 8] << 8) | low_map[x & EDGE]) ^ shift]
                           for x in holes[index]))
        assert cut not in cuts
        cuts.add(cut)
        clauses.append(cut)
    actual = read_cnf(STAGE / (stem + ".cnf"), len(words))
    assert actual == clauses, stem
    print(f"{key}: {len(words)} words, {len(holes)} palettes, {len(cuts)} cuts,"
          f" {len(clauses)} clauses, {len(symmetries)} high-map/shift pairs")
    return stem, clauses, len(words)


def audit_boundaries():
    assert len(DOMAIN) == 1914 and len(COMMON) == 70 and len(WINGS) == 35
    assert Counter(v for pair in WINGS for v in pair) == Counter(COMMON)
    assert all(BLOCKED[x] <= 1 for x in DOMAIN if (x >> 8).bit_count() >= 2)
    assert all(trim(3, z) == trim(3, z, free_center=False) for z in (4, 12, 13))

    # These inputs exercise an exempt center, an exempt heavy outside word,
    # genuine multiple occupancy, and the allowed radius and blocker equalities.
    cases = [(0, 7, (0, EDGE, 3, 783, 1799, 1803)),
             (3, 4, (0, EDGE, 1295, 1031, 1035))]
    for center, exception, points in cases:
        assert max(distance(x, y) for x, y in combinations(points, 2)) == 8
        assert set(points) <= set(trim(center, exception))
        outside = [x for x in points if distance(x >> 8, center) > 2]
        assert len(outside) == 2 and {x >> 8 for x in outside} == {exception}
        assert any(distance(x >> 8, center) == 2 and BLOCKED[x] == 1 for x in points)
        assert any(x >> 8 in (center, exception) and BLOCKED[x] > 1 for x in points)
        odd = [x ^ 2048 for x in points]
        assert all(x.bit_count() % 2 == 1 for x in odd)
        assert tuple(x ^ odd[0] for x in odd) == points
        print("boundary witness", (center, exception), list(zip(points, map(BLOCKED.get, points))))
    assert 0 not in trim(7, 8)
    assert 784 not in DOMAIN  # odd anchor-compatible word
    assert 768 not in DOMAIN  # even, distance above eight to an anchor
    assert set((0, EDGE)) <= set(trim(3, 4)) & set(trim(3, 13))


def audit_comparators():
    source = next(row for row in read_rows(HERE.parent / "stage-7" / "combined.jsonl") if "cover" in row)
    points = source["selected"]
    assert {0, EDGE} <= set(points) <= set(trim(12, 11))
    assert max(distance(x, y) for x, y in combinations(points, 2)) == 8
    remaining = set(points) - {0}
    reached = [0]
    for x in reached:
        new = {y for y in remaining if distance(x, y) == 8}
        reached.extend(new)
        remaining -= new
    assert not remaining
    radius = min(max(distance(x, y) for x in points) for y in CUBE)
    assert radius > 4
    print(f"McCammond–Ziegler comparison: {len(points)} qualifying points, connected, radius {radius}")

    pin = 3591
    words = tuple(sorted({pin} | {x for x in trim(1, 15) if distance(x, pin) <= 8}))
    row = read_json("conditional-3591.json")
    assert row["exception"] == pin and len(words) == 907
    assert not check_colors(words, indexed_colors(row["colors"], words))
    # With projection 14 the low weights are three and five. Swapping the
    # edge endpoints complements the low block, joining the two weight classes.
    fibre = [x for x in DOMAIN if x >> 8 == 14]
    assert pin in fibre and {(x & EDGE).bit_count() for x in fibre} == {3, 5}
    assert len(fibre) == 112
    pilot = [row for row in read_rows(STAGE / "pilot-freecenter.jsonl") if "cover" in row]
    assert len(pilot) == 32
    # Exchange high bits 0/3 and then exchange the anchors. This moves the
    # pilot's center 8 to 1 and pinned word 2040 to 3591.
    def normalize(word):
        return ((permute(word >> 8, (3, 1, 2, 0)) << 8) | (word & EDGE)) ^ EDGE

    assert normalize(2040) == pin
    assert all({normalize(x) for x in row["selected"]} <= set(words) for row in pilot)
    print("auxiliary conditional trim: 907 words, 112 possible pins, 32 stored pilot models contained")


def replay_lrat(path, inputs, size):
    """Check RUP-only LRAT using explicit ordered unit-propagation hints."""
    clauses = dict(enumerate(inputs, 1))
    added = 0
    last_id = len(inputs)
    with path.open() as stream:
        for line in stream:
            tokens = line.split()
            if not tokens or tokens[0] == "c":
                continue
            step = int(tokens[0])
            assert step >= last_id
            if tokens[1] == "d":
                assert tokens[-1] == "0"
                for dead in map(int, tokens[2:-1]):
                    del clauses[dead]
                continue
            assert step > last_id
            clause_end = tokens.index("0", 1)
            conclusion = tuple(map(int, tokens[1:clause_end]))
            assert len(set(conclusion)) == len(conclusion)
            assert all(0 < abs(lit) <= size for lit in conclusion)
            assert tokens[-1] == "0"
            hints = list(map(int, tokens[clause_end + 1:-1]))
            assert hints and all(hint > 0 for hint in hints)
            assigned = {-lit for lit in conclusion}
            for offset, hint in enumerate(hints):
                premise = clauses[hint]
                assert assigned.isdisjoint(premise)
                remaining = [lit for lit in premise if -lit not in assigned]
                if not remaining:
                    assert offset == len(hints) - 1
                    break
                unit, = remaining
                assigned.add(unit)
            else:
                raise ValueError(f"{path}:{step}: no unit conflict")
            added += 1
            if not conclusion:
                print(f"{path.stem}: independent LRAT replay, {added} RUP additions through empty clause")
                return
            clauses[step] = conclusion
            last_id = step
    raise ValueError(f"{path}: missing empty clause")


def main():
    audit_boundaries()
    rows = {}
    for filename in ("freecenter.jsonl", "fibre1.jsonl"):
        for row in read_rows(STAGE / filename):
            if (row["center"] == 3) == (filename == "fibre1.jsonl"):
                z, = row["exception"]
                key = row["center"], z
                assert key not in rows
                rows[key] = row["colors"]
    check_orbits(rows)
    for key, pairs in sorted(rows.items()):
        proof = audit_case(key, pairs)
        if proof and "--lrat" in sys.argv:
            stem, clauses, size = proof
            replay_lrat(HERE / (stem + ".lrat"), clauses, size)
    audit_comparators()


if __name__ == "__main__":
    main()
