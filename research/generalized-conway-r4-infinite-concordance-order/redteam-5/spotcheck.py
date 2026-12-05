"""Check the Stage 5 rank data by tracking cycles and compare chain maps at its seams.

The diagram-to-matrix construction is the five-box Stage 5 implementation.
The elimination and comparison of actual matrix entries are independent of its
augmented-rank algorithm and the frozen verifier.
"""

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'code'))
from stage5_tangle import budget, family_complex


def add_scaled(vector, other, scale):
    for key, value in other.items():
        coefficient = (vector.get(key, 0) + scale * value) % 3
        if coefficient:
            vector[key] = coefficient
        else:
            vector.pop(key, None)


def eliminate(vector, pivots, companions=()):
    """Use the least nonzero coordinate and carry the same column operations."""
    while vector:
        coordinate = min(vector)
        coefficient = vector[coordinate]
        if coordinate not in pivots:
            pivots[coordinate] = (vector, companions)
            return True
        pivot, images = pivots[coordinate]
        scale = -coefficient * pivot[coordinate]  # 1 and 2 are self-inverse.
        add_scaled(vector, pivot, scale)
        for image, previous in zip(companions, images, strict=True):
            add_scaled(image, previous, scale)
    return False


def compose(vector, matrix):
    result = {}
    for index, coefficient in vector.items():
        add_scaled(result, matrix[index], coefficient)
    return result


def homology_paths(complexes, check):
    groups, differential, action = complexes
    boundaries = {}
    for h, q in groups:
        pivots = {}
        for column in differential.get((h - 1, q), ()):
            eliminate(dict(column), pivots)
        boundaries[h, q] = pivots

    paths = []
    for h, q in sorted(groups):
        check()
        powers = [(h - 2*j, q + 4*j) for j in range(1, 4)]
        image_spans = [dict(boundaries.get(target, {})) for target in powers]
        outgoing = {}
        cycle_count = 0
        for derivative, first_image in zip(differential[h, q], action[h, q], strict=True):
            second = compose(first_image, action.get(powers[0], ()))
            third = compose(second, action.get(powers[1], ()))
            images = (dict(first_image), second, third)
            if eliminate(dict(derivative), outgoing, images):
                continue
            cycle_count += 1
            for image, target, span in zip(images, powers, image_spans, strict=True):
                assert not compose(image, differential.get(target, ()))
                eliminate(image, span)
        dimension = cycle_count - len(boundaries[h, q])
        ranks = [len(span) - len(boundaries.get(target, {}))
                 for span, target in zip(image_spans, powers, strict=True)]
        assert 0 <= ranks[2] == 0 <= ranks[1] <= ranks[0] <= dimension
        if dimension:
            paths.append([h, q, dimension, *ranks[:2]])
    return paths


def move_basis(basis, shift):
    states, labels = basis
    return (*states[:-1], states[-1] + shift), labels


def move_grade(grade, shift):
    h, q = grade
    return h + shift, q - 2*shift


def window(old, new, lower=None, upper=None, shift=0, compare_action=False):
    def contains(grade):
        h = grade[0]
        return (lower is None or h >= lower) and (upper is None or h <= upper)

    bases, *maps = old
    new_bases, *new_maps = new
    grades = {grade for grade in bases if contains(move_grade(grade, shift))}
    assert {move_grade(grade, shift) for grade in grades} == {
        grade for grade in new_bases if contains(grade)}
    matrix_columns = [0, 0]
    for grade in grades:
        large_grade = move_grade(grade, shift)
        small_group, large_group = bases[grade], new_bases[large_grade]
        assert set(map(lambda basis: move_basis(basis, shift), small_group)) == set(large_group)
        h, q = grade
        for index, target in enumerate(((h+1, q), (h-2, q+4))):
            if index == 1 and not compare_action:
                continue
            large_target = move_grade(target, shift)
            if not contains(large_target):
                continue
            large_target_group = new_bases.get(large_target, {})
            target_remap = {i: large_target_group[move_basis(basis, shift)]
                            for basis, i in bases.get(target, {}).items()}
            for source, i in small_group.items():
                new_i = large_group[move_basis(source, shift)]
                assert {target_remap[j]: value for j, value in maps[index][grade][i].items()} == (
                    new_maps[index][large_grade][new_i]), (grade, source, index, shift)
                matrix_columns[index] += 1
    return matrix_columns


def singleton_check(paths):
    """Count short intervals with nonpositive centers on the zero diagonal."""
    rows = {h: (dimension, first, second, 0) for h, q, dimension, first, second in paths
            if q + 2*h == 0}
    ranks = lambda grade: rows.get(grade, (0, 0, 0, 0))
    for top, length in product(rows, (1, 2)):
        if top - length + 1 <= 0:
            current, above = ranks(top), ranks(top+2)
            assert current[length-1] + above[length+1] == above[length] + current[length]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--start-meter', required=True, type=float)
    parser.add_argument('--deadline', required=True, type=float)
    args = parser.parse_args()

    def check():
        budget(args.start_meter, args.deadline)

    with (ROOT / 'data/stage5-tangle.jsonl').open() as stream:
        archived = {record['n']: record['paths'] for record in map(json.loads, stream)}

    previous = None
    for k in range(2, 27, 2):
        check()
        n = -k // 2
        current = family_complex(4, n, check)
        paths = homology_paths(current, check)
        singleton_check(paths)
        if n in archived:
            assert paths == archived[n], n
        dimensions = Counter()
        for h, q, dimension, _, _ in paths:
            dimensions[q+2*h] += dimension
        assert dimensions == {-2: 56*k, 0: 56*k+1}
        record = dict(n=n, archived_match=n in archived, diagonal_dimensions=dimensions,
                      seam_dimensions=[row for row in paths if row[0] in (11, 12)],
                      low_ranks=[row for row in paths if row[0] <= 3 and row[1]+2*row[0] == 0])
        if k >= 16:
            record['action_window_columns'] = window(previous, current, upper=4, compare_action=True)
        if k >= 22:
            # Even one step before the support cutoff, check both proven subwindows.
            record['low_support_columns'] = window(previous, current, upper=k-12)
            record['shifted_support_columns'] = window(previous, current, lower=11, shift=2)
        print(json.dumps(record), flush=True)
        previous = current


if __name__ == '__main__':
    main()
