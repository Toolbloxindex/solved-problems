"""Replay the finite tableau computations and check the leading-term table."""

import argparse
from collections import Counter
import json
from pathlib import Path


TABLE = (
    "A:e+1 B:e C:e+1 D:e",
    "A:e+1 B:e-1 C B C:e D:e",
    "A:e C B:e-1 A B C:e D:e",
    "A:e C B:e A C:e D:e",
    "A:e C D:e-1 A D C:e B:e",
    "A:e C D:e A C:e B:e",
    "A:e-1 B C A B:e-2 A B C:e D:e",
    "A:e-1 B C A B:e-1 A C:e D:e",
    "C:e A B:e C A:e D:e",
    "C:e A B:e-1 C B A:e D:e",
    "C:e A D:e-1 C D A:e B:e",
    "C:e A D:e C A:e B:e",
    "C:e+1 D:e-1 A D A:e B:e",
    "C:e+1 D:e A:e+1 B:e",
    "C:e-1 D A C D:e-2 C D A:e B:e",
    "C:e-1 D A C D:e-1 C A:e B:e",
)
DEGREES = (0, -2, 0, -2, 0, -2, -2, -4, 0, -2, 2, 0, 0, -2, 0, -2)


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def setup(e):
    arm = tuple(range(e)) + (0,)
    leg = tuple(range(e - 1, -1, -1))
    residues = arm + leg + arm + leg
    m = 2 * e + 1
    chains = tuple(tuple(range(start, stop)) for start, stop in
                   ((0, e + 1), (e + 1, m), (m, m + e + 1), (m + e + 1, 2 * m)))
    return chains, residues


def tableaux(chains, residues, weight):
    def visit(word, remaining):
        if len(word) == len(weight):
            yield word
            return
        target = weight[len(word)]
        for c, chain in enumerate(remaining):
            corner_unplaced = c % 2 and remaining[c - 1] == chains[c - 1]
            if chain and not corner_unplaced and residues[chain[0]] == target:
                tail = remaining[:c] + (chain[1:],) + remaining[c + 1:]
                yield from visit(word + (chain[0],), tail)

    yield from visit((), chains)


def replace_by_swap(values, a, b):
    return values[:a] + (values[b],) + values[a + 1:b] + (values[a],) + values[b + 1:]


def degree_parts(e, residues, tableau):
    equal = adjacent = length = 0
    for i, x in enumerate(tableau):
        for y in tableau[i + 1:]:
            if x > y:
                distance = (residues[x] - residues[y]) % e
                length += 1
                equal += distance == 0
                adjacent += distance in (1, e - 1)
    return length, adjacent - 2 * equal


def expand(e, chains, text):
    positions = [0] * 4
    powers = {"": 1, ":e+1": e + 1, ":e": e, ":e-1": e - 1, ":e-2": e - 2}
    word = []
    for item in text.split():
        c = "ABCD".index(item[0])
        end = positions[c] + powers[item[1:]]
        word.extend(chains[c][positions[c]:end])
        positions[c] = end
    return tuple(word)


def generators(e):
    m = 2 * e + 1
    crossings = [i for start in (0, m) for i in
                 (*range(start, start + e), *range(start + e + 1, start + 2 * e))]
    garnirs = [tuple(range(start, start + e + 1)) for start in (0, m)]
    return crossings, garnirs


def apply_permutation(word, values):
    for i in reversed(word):
        values = replace_by_swap(values, i, i + 1)
    return values


def is_standard(chains, values):
    positions = {x: i for i, x in enumerate(values)}
    return (all(positions[x] < positions[y]
                for chain in chains for x, y in zip(chain, chain[1:]))
            and all(positions[chains[c][0]] < positions[chains[c + 1][0]] for c in (0, 2)))


def witness_table(e):
    # The entries are candidate, relation kind, index or output candidate.
    m = 2 * e + 1
    yield 7, ("y", 2 * e), 6
    yield 15, ("psi", e - 2), None
    yield 13, ("y", e), 11
    yield 5, ("y", 2 * e), 4
    yield 9, ("y", 2 * e), 8
    yield 3, ("y", 2 * e), 2
    yield 6, ("y", e - 1), 2
    yield 1, ("y", 2 * e), 0
    yield 11, ("y", 2 * e + 1), 10
    yield 12, ("y", e), 10
    yield 14, ("y", e - 1), 10
    yield 8, ("garnir", *range(m, m + e + 1)), None
    yield 4, ("psi", e - 1), None
    yield 2, ("psi", e - 1), None


def leading_rows(e, chains, residues, paths, lengths, matrix):
    remaining = set(range(len(paths)))
    for column, relation, output_index in witness_table(e):
        t = paths[column]
        other_columns = [j for j in remaining if DEGREES[j] == DEGREES[column]]
        length = lengths[column]
        require(length >= max(lengths[j] for j in other_columns), (e, column, "length order"))
        if relation[0] == "y":
            i = relation[1]
            out = paths[output_index]
            contributors = []
            for j in other_columns:
                if lengths[j] != length:
                    continue
                changed = [p for p, pair in enumerate(zip(paths[j], out)) if pair[0] != pair[1]]
                if len(changed) != 2 or i not in changed:
                    continue
                a, b = changed
                if residues[paths[j][a]] == residues[paths[j][b]] and                    replace_by_swap(paths[j], a, b) == out:
                    contributors.append(j)
            require(lengths[output_index] == length - 1 and contributors == [column],
                    (e, column, contributors, "dot cover"))
        else:
            word = relation[1:]
            out = apply_permutation(word, t)
            require(is_standard(chains, out) and
                    degree_parts(e, residues, out)[0] == length + len(word),
                    (e, column, "reduced standard output"))
            # A different column of equal length has a different top permutation.
        if matrix is not None:
            row = matrix[relation, out]
            require(abs(row[column]) == 1 and
                    all(j == column or row[j] == 0 for j in other_columns),
                    (e, column, row, "exact coefficient"))
        remaining.remove(column)
    require(remaining == {0, 10}, (e, remaining))


def contract(e, strip, chains, residues, weight, paths):
    a, b, c, d = strip
    projected_chains, projected_residues = setup(e - 1)
    projected_weight = tuple(r - (r > b) for r in weight if r != b)
    projected_labels = [i for i, r in enumerate(residues) if r != b]
    relabel = {old: new for new, old in enumerate(projected_labels)}
    compressed = set()
    for path in paths:
        path_strip = tuple(x for x in path if residues[x] in strip)
        colors = {x: color for color, chain in enumerate(chains) for x in chain}
        for j in range(1, 16, 4):
            pair = path_strip[j:j + 2]
            require(colors[pair[0]] == colors[pair[1]] and
                    abs(path.index(pair[0]) - path.index(pair[1])) == 1,
                    (e, strip, "paired middle"))
        shorter = tuple(relabel[x] for x in path if x in relabel)
        require(is_standard(projected_chains, shorter) and
                tuple(projected_residues[x] for x in shorter) == projected_weight and
                degree_parts(e - 1, projected_residues, shorter)[1] ==
                degree_parts(e, residues, path)[1],
                (e, strip, "contraction"))
        compressed.add(shorter)
    require(len(compressed) == len(paths), (e, strip, "injectivity"))
    return projected_weight


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", default=9, type=int)
    args = parser.parse_args()
    data = Path(__file__).resolve().parents[1] / "data"
    matrices = {}
    for filename in ("equal-hook-family.jsonl", "sample-e6.jsonl", "sample-e7.jsonl"):
        for record in map(json.loads, (data / filename).read_text().splitlines()):
            e = record["e"]
            if record["shape"] == [e + 1, e, e + 1, e]:
                matrices[e] = {(tuple(rel), tuple(t)): row
                               for rel, t, row in record["constraints"]}
    for e in range(3, args.through + 1):
        chains, residues = setup(e)
        reference = [expand(e, chains, row) for row in TABLE]
        paths = list(tableaux(chains, residues, residues))
        require(paths == reference, (e, "cyclic-weight tableaux"))
        lengths, degrees = zip(*(degree_parts(e, residues, t) for t in paths))
        big = (2 * e + 1) ** 2
        mid = 3 * e * e + 2 * e
        require(degrees == DEGREES and lengths ==
                (0, 1, 2 * e, 2 * e + 1, mid, mid + 1, 2 * e + 1, 2 * e + 2,
                 mid, mid + 1, big - 2, big - 1, big - 1, big, big - 1, big),
                (e, "lengths and degrees"))
        leading_rows(e, chains, residues, paths, lengths, matrices.get(e))
        crossings, garnirs = generators(e)
        targets = [(i, (i,)) for i in crossings] + [(None, word) for word in garnirs]
        maxima = []
        counts = []
        for i, word in targets:
            weight = apply_permutation(word, residues)
            target_paths = list(tableaux(chains, residues, weight))
            distribution = Counter(degree_parts(e, residues, t)[1] for t in target_paths)
            require(distribution[3] == 0, (e, word, "degree three"))
            maxima.append(max(distribution, default=None))
            counts.append(len(target_paths))
            if e >= 10:
                excluded = set(residues[i:i + 2]) if i is not None else {e - 1}
                strip = next(tuple(range(a, a + 4)) for a in range(1, e - 3)
                             if not excluded.intersection(range(a, a + 4)))
                smaller = contract(e, strip, chains, residues, weight, target_paths)
                _, seed = setup(e - 1)
                cross2, garnir2 = generators(e - 1)
                reduced_words = [(j,) for j in cross2] if i is not None else garnir2
                require(any(apply_permutation(w, seed) == smaller for w in reduced_words),
                        (e, i, "target form of contracted weight"))
        max_cross = max((x for x in maxima[:-2] if x is not None), default=None)
        print(f"e={e:2d}  seed={len(paths):2d}  crossing targets={len(crossings):2d}  "
              f"crossing tableaux={sum(counts[:-2]):2d}  max={max_cross}  "
              f"Garnir tableaux={counts[-2:]}  maxima={maxima[-2:]}  "
              f"exact leading rows={'yes' if e in matrices else 'not included'}")


if __name__ == "__main__":
    main()
