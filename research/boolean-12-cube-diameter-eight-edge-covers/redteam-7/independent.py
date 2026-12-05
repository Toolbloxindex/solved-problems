"""Reconstruct the edge families and proof clauses without importing stage code."""
import itertools as it
import json
from pathlib import Path

STAGE = Path(__file__).resolve().parents[1] / "stage-7"
CUBE = range(4096)
ANCHORS = (0, 255)
EDGE_BITS = range(8)
EVEN = {x for x in CUBE if x.bit_count() % 2 == 0}
DISTANCE_EIGHT = [x for x in CUBE if x.bit_count() == 8]
DISTANCE_OVER_EIGHT = [x for x in range(1, 4096) if x.bit_count() > 8]


def distance(x, y):
    return (x ^ y).bit_count()


def wings(a, b):
    common = [x ^ a for x in DISTANCE_EIGHT if distance(x ^ a, b) == 8]
    return {tuple(sorted((u, v))) for u, v in it.combinations(common, 2)
            if distance(u, v) == 8}


def blocked(x, wing):
    return any(distance(x, u) > 8 for u in wing)


def trim(domain, family):
    return {x for x in domain if all(not blocked(x, wing) for wing in family)}


def separating(family, pair, anchor=0):
    mask = sum(1 << i for i in pair)
    return {wing for wing in family if ((wing[0] ^ anchor) & mask).bit_count() == 1}


def relabel(x, source, target):
    return x ^ sum((x >> i & 1) << i for i in source) ^ sum(
        (x >> i & 1) << j for i, j in zip(source, target, strict=True))


def palette(rows, domain):
    assert all(type(x) is int and type(c) is int and 0 <= c < 13 for x, c in rows)
    colors = dict(rows)
    assert len(rows) == len(colors) and colors.keys() == domain
    assert all(colors.get(x ^ delta) != color
               for x, color in colors.items() for delta in DISTANCE_EIGHT)
    return colors


def json_lines(filename):
    with (STAGE / filename).open() as source:
        for line in source:
            yield json.loads(line)


def inside_projection(word, center):
    return distance(word >> 8, center) <= 2


def check_domains(domain, family):
    assert len(domain) == 1914 and len(family) == 35
    row, = json_lines("family-1.jsonl")
    assert row["rep"] == [0] and row["orbit_size"] == 20
    base_pair = (6, 7)
    base_omission = 3840 | 64 | 7
    base_family = separating(family, base_pair)
    base_wing = next(wing for wing in base_family if base_omission in wing)
    domain19 = trim(domain, base_family - {base_wing})
    domain20 = trim(domain, base_family)
    assert (len(domain19), len(domain20)) == (1162, 1150)
    colors19 = palette(row["colors"], domain19)
    colors20 = palette(json.loads((STAGE / "colors.json").read_text()), domain20)

    pair_domains = []
    patterns = 0
    for pair in it.combinations(EDGE_BITS, 2):
        group = separating(family, pair)
        assert len(group) == 20
        current20 = trim(domain, group)
        other = sorted(set(EDGE_BITS) - set(pair))
        order = [*other, *pair]
        assert {relabel(x, order, EDGE_BITS) for x in current20} == colors20.keys()
        pair_domains.append(current20)
        for omit in group:
            with_first = next(u for u in omit if u & (1 << pair[0]))
            triples = sorted(i for i in other if with_first & (1 << i))
            assert len(triples) == 3
            order = [*triples, *sorted(set(other) - set(triples)), *pair]
            assert {relabel(x, order, EDGE_BITS) for x in trim(domain, group - {omit})} == colors19.keys()
            patterns += 1
    assert patterns == 560
    tight_point = min(domain19 - domain20)
    assert sum(blocked(tight_point, wing) for wing in base_family) == 1
    assert sum(all(not blocked(x, wing) for x in (*ANCHORS, tight_point))
               for wing in base_family) == 19
    assert domain19 < trim(domain, base_family - {base_wing, max(base_family)})
    assert all(not blocked(0, wing) and not blocked(255, wing) for wing in family)
    print("19/20: 560 labeled pair/omission choices; all 28 no-omission domains also checked")

    blockers = {x: sum(blocked(x, wing) for wing in family) for x in domain}
    weak = {x for x, count in blockers.items() if count <= 1}
    assert len(weak) == 1340
    centers = {row["center"]: row["colors"] for row in json_lines("projection.jsonl")}
    assert set(centers) == {0, 1, 3}
    projection_domains = []
    for c in range(16):
        if not inside_projection(0, c):
            assert c.bit_count() > 2
            continue
        placement = {x for x in weak if inside_projection(x, c)}
        order = sorted(range(8, 12), key=lambda i: (c >> (i - 8) & 1) == 0)
        canonical = (1 << c.bit_count()) - 1
        canonical_trim = {x for x in weak if inside_projection(x, canonical)}
        assert {relabel(x, order, range(8, 12)) for x in placement} == canonical_trim
        projection_domains.append(placement)
    assert len(projection_domains) == 11
    sizes = [len(palette(rows, {x for x in weak if inside_projection(x, c)}))
             for c, rows in sorted(centers.items())]
    assert sizes == [822, 780, 958]
    boundary = next(x for x in weak if blockers[x] == 1 and distance(x >> 8, 3) == 2)
    too_many = min((x for x in domain if blockers[x] > 1 and inside_projection(x, 3)),
                   key=lambda x: (blockers[x], x))
    too_far = next(x for x in weak if distance(x >> 8, 3) == 3)
    print("projection: 11 centers; canonical sizes", sizes,
          "; inclusive/excluded boundary words", boundary, (too_many, blockers[too_many]), too_far)
    return domain19, pair_domains, projection_domains


def expected_cnf(domain, placements):
    variable = {x: index for index, x in enumerate(sorted(domain), 1)}
    clauses = {(variable[x],) for x in ANCHORS}
    for x in domain:
        for delta in DISTANCE_OVER_EIGHT:
            y = x ^ delta
            if y > x and y in domain:
                clauses.add((-variable[x], -variable[y]))
    selectors = tuple(range(len(domain) + 1, len(domain) + len(placements) + 1))
    for selector, cover in zip(selectors, placements, strict=True):
        outside = sorted(variable[x] for x in domain - cover)
        clauses.update((-selector, -v) for v in outside)
        clauses.add((-selector, *outside))
    clauses.add(selectors)
    return selectors[-1], clauses


def proof_rows(source):
    for line in source:
        *clause, zero = map(int, line.split())
        assert zero == 0 and 0 not in clause
        yield tuple(clause)


def unit_conflict(clauses, assumptions):
    assignment = set(assumptions)
    while True:
        old_size = len(assignment)
        for clause in clauses:
            unassigned = []
            for literal in clause:
                if literal in assignment:
                    break
                if -literal not in assignment:
                    unassigned.append(literal)
            else:
                if not unassigned:
                    return True
                if len(unassigned) == 1:
                    assignment.add(unassigned[0])
        if len(assignment) == old_size:
            return False


def replay(stem, domain, placements):
    nvars, expected = expected_cnf(domain, placements)
    with (STAGE / f"{stem}.cnf").open() as source:
        assert source.readline().split() == ["p", "cnf", str(nvars), str(len(expected))]
        clauses = list(proof_rows(source))
    assert len(clauses) == len(expected) and set(clauses) == expected
    with (STAGE / f"{stem}.rup").open() as source:
        additions = list(proof_rows(source))
    assert not unit_conflict(clauses[:-1], ())
    assert additions == [(-s,) for s in range(len(domain) + 1, nvars + 1)] + [()]
    for clause in additions:
        assert unit_conflict(clauses, (-literal for literal in clause))
        clauses.append(clause)
    print(stem, nvars, "variables,", len(expected), "clauses,", len(additions), "RUP additions")


def witness(filename):
    row = next(row for row in json_lines(filename) if "cover" in row)
    points = set(row["maximal"])
    assert len(points) == len(row["maximal"]) and points <= EVEN
    assert all(not points.intersection(x ^ delta for delta in DISTANCE_OVER_EIGHT) for x in points)
    assert all(points.intersection(x ^ delta for delta in DISTANCE_OVER_EIGHT) for x in EVEN - points)
    colors = dict(row["cover"])
    assert len(colors) == len(row["cover"])
    palette([(x, colors[x]) for x in points], points)
    neighbors = {x: points.intersection(x ^ delta for delta in DISTANCE_EIGHT) for x in points}
    edges = [(a, b) for a in points for b in neighbors[a] if a < b]
    assert ANCHORS in edges

    best_wings = best_separating = projection_candidates = 0
    for a, b in edges:
        common = neighbors[a] & neighbors[b]
        present = {(u, u ^ a ^ b) for u in common if u < (u ^ a ^ b) and (u ^ a ^ b) in common}
        # Maximality ensures every compatible wing endpoint is present.
        best_wings = max(best_wings, len(present))
        if len(present) >= 19:
            bits = [i for i in range(12) if (a ^ b) >> i & 1]
            best_separating = max(best_separating, *(len(separating(present, pair, a))
                                                    for pair in it.combinations(bits, 2)))
        outside = 4095 ^ a ^ b
        projection = {(x ^ a) & outside for x in points}
        projected_centers = [c for c in CUBE if c & outside == c and c.bit_count() <= 2]
        projection_candidates += any(all(distance(x, c) <= 2 for x in projection)
                                     for c in projected_centers)

    root_wings = wings(*ANCHORS)
    compatible = {wing for wing in root_wings if not any(blocked(x, wing) for x in points)}
    center_misses = {c: sorted(x for x in points if not inside_projection(x, c)) for c in range(16)}
    block_max = max(sum(blocked(x, wing) for wing in root_wings) for x in points)
    if filename == "all.jsonl":
        assert best_wings == 24 and len(compatible) == 24
        assert best_separating == 20 and len(separating(compatible, (6, 7))) == 20
        assert block_max == 1 and any(not misses for misses in center_misses.values())
        assert all(any(distance(c, x) > 4 for x in points) for c in CUBE)
    else:
        assert best_wings == 24 and best_separating < 19 and projection_candidates == 0
        assert (len(points), len(edges), center_misses[12]) == (254, 3342, [3064])
        assert len({colors[x] for x in points}) == 6
        assert all(any(distance(c, x) > 4 for x in points) for c in CUBE)
    print(filename, len(points), "vertices,", len(edges), "diameter edges; max wings", best_wings,
          "; max separating (among edges with at least 19 wings)", best_separating,
          "; root blocker max", block_max,
          "; root radius-two centers", [c for c, misses in center_misses.items() if not misses],
          "; edges with a radius-two center", projection_candidates)


if __name__ == "__main__":
    domain = {x for x in EVEN if all(distance(x, a) <= 8 for a in ANCHORS)}
    domain19, pairs, projections = check_domains(domain, wings(*ANCHORS))
    replay("family-1", domain, [domain19])
    replay("projection", domain, projections)
    replay("coverage", domain, pairs)
    witness("all.jsonl")
    witness("combined.jsonl")
