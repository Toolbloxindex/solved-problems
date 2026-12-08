#!/usr/bin/env python3
"""Independent bounded checks of the mesh ranks and asymmetric projection."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from random import Random


def word_data(matrix, word):
    positions = defaultdict(list)
    for position, color in enumerate(word):
        positions[color].append(position)
    following = {p: q for group in positions.values() for p, q in zip(group, group[1:])}
    before = {q: p for p, q in following.items()}
    roots = {}
    for p, q in following.items():
        terms = [(v, matrix[word[p]][word[v]]) for v in range(p + 1, q)]
        roots[p] = [(p, 1), (q, 1)] + [(v, m) for v, m in terms if m]
    return following, before, roots


def rank(rows):
    echelon = {}
    for row in rows:
        row = list(row)
        for pivot, earlier in sorted(echelon.items()):
            if row[pivot]:
                row = [(a - row[pivot] * b) % 3 for a, b in zip(row, earlier)]
        pivot = next((i for i, value in enumerate(row) if value), None)
        if pivot is not None:
            echelon[pivot] = tuple(value * row[pivot] % 3 for value in row)
    return len(echelon)


def mesh_probe(matrix, word, seed):
    following, before, _ = word_data(matrix, word)
    incoming = [[] for _ in word]
    outgoing = [[] for _ in word]
    relations = {}
    # Generate arrows directly from alternating two-color subwords.
    for i, j in product(range(len(matrix)), repeat=2):
        if i >= j or matrix[i][j] == 0:
            continue
        subword = [v for v, color in enumerate(word) if color in (i, j)]
        assert all(word[p] != word[q] for p, q in zip(subword, subword[1:]))
        for p, q in zip(subword, subword[1:]):
            for label in range(-matrix[i][j]):
                edge = (p, q, label)
                outgoing[p].append(edge)
                incoming[q].append(edge)

    for target, previous in before.items():
        relations[target] = tuple(((previous, middle, label), last)
                                  for last in incoming[target]
                                  for middle, _, label in [last])
        assert {pair[0] for pair in relations[target]} == set(outgoing[previous])

    @cache
    def paths(source, target):
        if source == target:
            return ((),)
        return tuple(prefix + (edge,) for edge in incoming[target]
                     for prefix in paths(source, edge[0]))

    def vector(terms, coordinates):
        counts = Counter(terms)
        return tuple(counts[path] % 3 for path in coordinates)

    counts = Counter()
    dimensions = []
    for target in range(len(word)):
        coordinates = paths(seed, target)
        inherited, endpoint = [], []
        for end, mesh in relations.items():
            if end > target:
                continue
            for prefix in paths(seed, before[end]):
                for suffix in paths(end, target):
                    row = vector([prefix + pair + suffix for pair in mesh], coordinates)
                    (inherited if suffix else endpoint).append(row)

        raw_dimension = len(coordinates)
        middle_dimension = sum(dimensions[p] for p, _, _ in incoming[target])
        assert raw_dimension - rank(inherited) == middle_dimension + (target == seed)
        dimension = raw_dimension - rank(inherited + endpoint)
        assert rank(inherited + endpoint) - rank(inherited) == (
            middle_dimension - dimension + (target == seed)
        )
        dimensions.append(dimension)
        counts["vertices"] += 1
        counts["max_path_space"] = max(counts["max_path_space"], raw_dimension)
        counts["independent_mesh_relations"] += rank(inherited + endpoint) - rank(inherited)
    return counts


def add_root(form, terms, sign):
    result = list(form)
    for position, value in terms:
        result[position] += sign * value
    return tuple(result)


def orbit(word, roots, seed, height, canonical):
    unit = tuple(int(p == seed) for p in range(len(word)))
    levels = [{unit}]
    for _ in range(height):
        following = set()
        for form in levels[-1]:
            if canonical:
                prefixes = Counter()
                maxima = Counter()
                acting = {}
                for p, (color, value) in enumerate(zip(word, form)):
                    prefixes[color] += value
                    if prefixes[color] > maxima[color]:
                        maxima[color] = prefixes[color]
                        acting[color] = p
                sites = acting.values()
            else:
                sites = [p for p, value in enumerate(form) if value > 0]
            for p in sites:
                assert p in roots, "word terminates before an active interval"
                following.add(add_root(form, roots[p], -1))
        levels.append(following)
    return levels


def folding_check():
    matrix = ((2, -3, 0, -1), (-2, 2, -1, 0),
              (0, -3, 2, -1), (-2, 0, -1, 2))
    sizes = (2, 3, 1, 1)
    blocks = [[(i, a) for a in range(size)] for i, size in enumerate(sizes)]
    colors = [v for block in blocks for v in block]
    index = {v: i for i, v in enumerate(colors)}
    rng = Random(417)
    totals = Counter()
    for trial in range(3):
        upstairs = [[2 * int(i == j) for j in colors] for i in colors]
        for i in range(len(matrix)):
            for j in range(i):
                left = blocks[i] * -matrix[i][j]
                right = blocks[j] * -matrix[j][i]
                assert len(left) == len(right)
                rng.shuffle(left)
                rng.shuffle(right)
                for a, b in zip(left, right, strict=True):
                    upstairs[index[a]][index[b]] -= 1
                    upstairs[index[b]][index[a]] -= 1

        # Swap commuting colors in successive layers. A late seed tests the
        # start-layer boundary independently of the first word position.
        patterns = [(0, 2, 1, 3), (2, 0, 3, 1), (0, 2, 3, 1)]
        down_word = sum((patterns[(layer + trial) % 3] for layer in range(12)), ())
        up_word, location = [], []
        for p, i in enumerate(down_word):
            block = blocks[i][::(-1 if trial == 1 else 1)]
            for a in block:
                up_word.append(index[a])
                location.append(p)
        fibres = [[a for a, v in enumerate(location) if v == p] for p in range(len(down_word))]
        _, down_previous, down_roots = word_data(matrix, down_word)
        _, up_previous, up_roots = word_data(upstairs, up_word)

        def project(form):
            return tuple(sum(form[a] for a in fibre) for fibre in fibres)

        zero = (0,) * len(up_word)
        for a, terms in up_roots.items():
            original = add_root((0,) * len(down_word), down_roots[location[a]], 1)
            assert project(add_root(zero, terms, 1)) == original
            totals["root_identities"] += 1

        for seed in range(12):
            down_levels = orbit(down_word, down_roots, seed, 7, canonical=True)
            assert down_levels == orbit(down_word, down_roots, seed, 7, canonical=False)
            for up_seed in fibres[seed]:
                up_levels = orbit(up_word, up_roots, up_seed, 7, canonical=False)
                for height, (down_level, up_level) in enumerate(zip(down_levels, up_levels)):
                    assert {project(form) for form in up_level} == down_level
                    totals["upstairs_form_visits"] += len(up_level)
                    for form in up_level:
                        image = project(form)
                        for site, value in enumerate(image):
                            signs = {form[a] > 0 for a in fibres[site] if form[a]}
                            totals["mixed_sign_sites"] += signs == {True, False}
                            if value >= 0:
                                continue
                            assert site >= seed // 4 * 4 + 4
                            p = down_previous[site]
                            target = add_root(image, down_roots[p], 1)
                            assert height > 0 and target in down_levels[height - 1]
                            for a in fibres[site]:
                                if form[a] < 0:
                                    lift = add_root(form, up_roots[up_previous[a]], 1)
                                    assert project(lift) == target and lift in up_levels[height - 1]
                            totals["negative_move_visits"] += 1
    assert totals["mixed_sign_sites"] > 0
    return totals


def main():
    triangle = ((2, -1, -1), (-1, 2, -1), (-1, -1, 2))
    parallel = ((2, -2, 0), (-2, 2, -1), (0, -1, 2))
    cases = (
        ("affine triangle", triangle, (0, 1, 2) * 4, (0, 1, 4)),
        ("parallel edges and changing commuting order", parallel,
         (0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1), (0, 2, 4)),
    )
    for name, matrix, word, seeds in cases:
        for seed in seeds:
            print(name, "seed", seed, dict(mesh_probe(matrix, word, seed)))
    print("asymmetric four-cycle", dict(folding_check()))


if __name__ == "__main__":
    main()
