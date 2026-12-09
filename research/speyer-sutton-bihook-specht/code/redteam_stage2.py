#!/usr/bin/env python3
"""Independent checks of finite degrees, contractions and leading constraints."""

from collections import Counter, defaultdict
from functools import cache


@cache
def boundary(rows):
    padded = rows + (0,)
    removable = tuple((r, width - 1) for r, width in enumerate(rows)
                      if width > padded[r + 1])
    addable = tuple((r, width) for r, width in enumerate(padded)
                    if r == 0 or padded[r - 1] > width)
    return removable, addable


def residue(cell, e):
    _, row, col = cell
    return (col - row) % e


def row_order(e):
    return tuple((component, row, col)
                 for component in range(2)
                 for row, width in enumerate((e + 1,) + (1,) * e)
                 for col in range(width))


def from_last_cell(e, weight):
    """Remove removable cells of the required residue and use KMR (2.10)."""
    @cache
    def descend(shapes):
        size = sum(map(sum, shapes))
        if size == 0:
            return (((), 0),)
        result = []
        edges = [boundary(rows) for rows in shapes]
        for component, (removable, _) in enumerate(edges):
            for row, col in removable:
                cell = (component, row, col)
                if residue(cell, e) != weight[size - 1]:
                    continue
                delta = 0
                for other in range(component, 2):
                    for sign, cells in zip((-1, 1), edges[other]):
                        delta += sign * sum(
                            (other > component or r > row)
                            and (c - r) % e == weight[size - 1] for r, c in cells
                        )
                smaller = list(shapes)
                shortened = list(smaller[component])
                shortened[row] -= 1
                if shortened[-1] == 0:
                    shortened.pop()
                smaller[component] = tuple(shortened)
                for order, degree in descend(tuple(smaller)):
                    result.append((order + (cell,), degree + delta))
        return tuple(result)

    return dict(descend(((e + 1,) + (1,) * e,) * 2))


def weight_of(order, e):
    return tuple(residue(cell, e) for cell in order)


def swap(order, i, j):
    return order[:i] + (order[j],) + order[i + 1:j] + (order[i],) + order[j + 1:]


def move(order, start, end):
    return order[:start] + (order[end],) + order[start:end] + order[end + 1:]


def relations(e):
    initial = row_order(e)
    for i, (left, right) in enumerate(zip(initial, initial[1:])):
        if left[0] == right[0] and (left[1] == right[1] or left[1] > 0):
            yield ('crossing', i, i + 1), swap(initial, i, i + 1), 1
    for start in (0, 2 * e + 1):
        yield ('corner', start, start + e + 1), move(initial, start, start + e + 1), e + 1


def inversion_data(order, e):
    length = 0
    degree = 0
    for i, left in enumerate(order):
        for right in order[i + 1:]:
            if left > right:
                length += 1
                gap = (residue(left, e) - residue(right, e)) % e
                degree += -2 if gap == 0 else int(gap in (1, e - 1))
    return length, degree


def contract(order, e, removed):
    # The removed arm cell is at column removed, the removed leg cell at row e-removed.
    return tuple((component, row - int(row > e - removed), col - int(col > removed))
                 for component, row, col in order if residue((component, row, col), e) != removed)


def survivor_counts(e, seed, lengths, relation_data):
    """Find singleton top coordinates by layer without selecting manuscript pivots."""
    remaining_by_degree = defaultdict(set)
    for order, degree in seed.items():
        remaining_by_degree[degree].add(order)
    for degree, live in remaining_by_degree.items():
        for current_length in sorted({lengths[order] for order in live}, reverse=True):
            layer = {order for order in live if lengths[order] == current_length}
            rows = defaultdict(set)
            for order in layer:
                residues = weight_of(order, e)
                for i, left in enumerate(order):
                    for j in range(i + 1, len(order)):
                        if left <= order[j] or residues[i] != residues[j]:
                            continue
                        output = swap(order, i, j)
                        if output in seed and lengths[output] == current_length - 1:
                            rows['dot', i, output].add(order)
                            rows['dot', j, output].add(order)
                for (kind, i, j), targets, crossing_count in relation_data:
                    output = swap(order, i, j) if kind == 'crossing' else move(order, i, j)
                    if output in targets and lengths[output] == current_length + crossing_count:
                        rows[kind, i, output].add(order)
            if not rows:
                # Surviving higher columns can affect lower coordinates.
                assert layer == live
                break
            while layer:
                pivots = {next(iter(row & layer)) for row in rows.values() if len(row & layer) == 1}
                assert pivots, (e, degree, current_length, len(layer))
                layer -= pivots
                live -= pivots
    assert remaining_by_degree[0] == {row_order(e)}
    return {degree: len(live) for degree, live in remaining_by_degree.items() if live}


def main():
    degree_tables = {}
    contractions = Counter()
    for e in range(3, 25):
        initial = row_order(e)
        seed_weight = weight_of(initial, e)
        lengths = {}
        all_targets = {}
        relation_data = []
        seed = from_last_cell(e, seed_weight)
        base_degree = seed[initial]
        for key, target, crossing_count in relations(e):
            target_weight = weight_of(target, e)
            tableaux = from_last_cell(e, target_weight)
            all_targets[key] = (target, tableaux)
            relation_data.append((key, tableaux, crossing_count))
        assert len({weight_of(target, e) for target, _ in all_targets.values()}) == len(all_targets)
        for order, degree in seed.items():
            lengths[order], other_degree = inversion_data(order, e)
            assert degree - base_degree == other_degree
        for target, tableaux in all_targets.values():
            for order, degree in tableaux.items():
                lengths[order], other_degree = inversion_data(order, e)
                assert degree - base_degree == other_degree <= 1
        relative = {order: degree - base_degree for order, degree in seed.items()}
        crossing_tables = [table for key, (_, table) in all_targets.items() if key[0] == 'crossing']
        corner_tables = [table for key, (_, table) in all_targets.items() if key[0] == 'corner']
        assert Counter(relative.values()) == {-4: 1, -2: 7, 0: 7, 2: 1}
        assert len(crossing_tables) == 4 * e - 2
        assert sum(map(len, crossing_tables)) == 52
        assert [len(table) for table in corner_tables] == [0, 24 if e == 3 else 18]
        assert max(d - base_degree for table in crossing_tables for d in table.values()) == 1
        assert max(corner_tables[1].values()) - base_degree == 1
        assert survivor_counts(e, relative, lengths, relation_data) == {0: 1, 2: 1}

        targets = {seed_weight: relative}
        for target, tableaux in all_targets.values():
            targets[weight_of(target, e)] = {order: d - base_degree for order, d in tableaux.items()}
        degree_tables[e] = targets
        if e == 3:
            continue
        for key, (target, tableaux) in {**all_targets, ('initial', 0, 0): (initial, seed)}.items():
            kind, i, j = key
            moving = (() if kind == 'initial' else (target[i],) if kind == 'corner'
                      else (target[i], target[j]))
            for first in range(1, e - 3):
                if any(residue(cell, e) in range(first, first + 4) for cell in moving):
                    continue
                small_target = weight_of(contract(target, e, first + 1), e - 1)
                small_table = degree_tables[e - 1][small_target]
                images = set()
                for order, degree in tableaux.items():
                    image = contract(order, e, first + 1)
                    assert image not in images
                    assert small_table[image] == degree - base_degree
                    images.add(image)
                contractions[kind] += len(images)
    print('e=3..24: all initial and relation-target degree tables agree with KMR degrees.')
    print('Each leading-term system leaves exactly one degree-zero and one degree-two column.')
    print('Degree-preserving tableau contractions, counting each admissible interval:',
          dict(sorted(contractions.items())))


if __name__ == '__main__':
    main()
