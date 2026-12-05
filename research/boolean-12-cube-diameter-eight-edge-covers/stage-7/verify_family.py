"""Verify every orbit and explicit coloring of a separating-wing cover family."""
import argparse
from itertools import combinations, permutations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALL = frozenset(range(12))
OUTSIDE = frozenset(range(8, 12))
EDGE = frozenset(range(8))
PAIR = frozenset({6, 7})
SUPPORT = [frozenset(i for i in ALL if w & 1 << i) for w in range(4096)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("map_file", type=Path)
    parser.add_argument("k", type=int)
    args = parser.parse_args()
    rows = [json.loads(line) for line in args.map_file.open()]
    # The first endpoint of each wing is its one endpoint containing coordinate 6.
    wings = []
    for other in combinations(sorted(EDGE - PAIR), 3):
        part = frozenset(other) | {6}
        wings.append((OUTSIDE | part, OUTSIDE | (EDGE - part)))
    assert len(set(wings)) == 20
    by_wing = {frozenset(wing): i for i, wing in enumerate(wings)}
    moves = []
    for others in permutations(range(6)):
        for pair in ((6, 7), (7, 6)):
            values = (*others, *pair, 8, 9, 10, 11)
            moves.append(tuple(by_wing[frozenset(frozenset(values[j] for j in p) for p in wing)]
                               for wing in wings))
    assert len(set(moves)) == 1440
    universe = set(combinations(range(20), args.k))
    uncovered = universe.copy()
    domain = [i for i, S in enumerate(SUPPORT)
              if len(S) % 2 == 0 and len(S) <= 8 and len(S ^ EDGE) <= 8]
    variables = {x: j for j, x in enumerate(domain, 1)}
    clauses = [[variables[0]], [variables[255]]]
    for v, w in combinations(domain, 2):
        if len(SUPPORT[v] ^ SUPPORT[w]) > 8:
            clauses.append([-variables[v], -variables[w]])
    selectors = []
    sizes = []
    colored_variable_totals = 0
    for row in rows:
        rep = tuple(row["rep"])
        images = {tuple(sorted(move[i] for i in rep)) for move in moves}
        assert rep == min(images) and images <= uncovered and len(images) == row["orbit_size"]
        uncovered.difference_update(images)
        present = [v for i, wing in enumerate(wings) if i not in rep for v in wing]
        trim = {i for i in domain if all(len(SUPPORT[i] ^ v) <= 8 for v in present)}
        by_color = [[] for _ in range(13)]
        colors = dict(row["colors"])
        assert len(row["colors"]) == len(colors) and set(colors) == trim
        for word, c in colors.items():
            assert 0 <= c < 13, (rep, word, c)
            by_color[c].append(SUPPORT[word])
        assert all(len(u ^ v) != 8 for cls in by_color for u, v in combinations(cls, 2))
        selector = len(domain) + len(selectors) + 1
        selectors.append(selector)
        missing = [variables[i] for i in domain if i not in trim]
        clauses.extend([-selector, -j] for j in missing)
        clauses.append([-selector, *missing])
        sizes.append(len(trim))
        colored_variable_totals += len(trim) * len(images)
    assert not uncovered
    # Padding the omitted set to size k ensures that one representative applies.
    clauses.append(selectors)
    with (HERE / f"family-{args.k}.cnf").open("w") as out:
        print(f"p cnf {len(domain) + len(selectors)} {len(clauses)}", file=out)
        for clause in clauses:
            print(*clause, 0, file=out)
    with (HERE / f"family-{args.k}.rup").open("w") as out:
        for s in selectors:
            print(-s, 0, file=out)
        print(0, file=out)
    print("omissions", args.k, "orbits", len(rows), "labelled patterns", len(universe),
          "cover size", min(sizes), max(sizes), "labelled trim points", colored_variable_totals,
          "CNF vars", len(domain) + len(selectors), "clauses", len(clauses),
          "RUP additions", len(selectors) + 1)


if __name__ == "__main__":
    main()
