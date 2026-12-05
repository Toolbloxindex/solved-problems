"""Independent horizontal-closure and saved-action checks over F_3."""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
# Direct trace of Figure 2 left. Each port is (box, corner), where the
# corners are top left, top right, bottom left, bottom right in order.
WIRES = ((0, 16), (1, 4), (5, 18), (6, 3), (7, 10), (8, 19),
         (9, 12), (11, 14), (13, 17), (15, 2))
HORIZONTAL = ((0, 1), (2, 3))
THROUGH = ((0, 2), (1, 3))


def components(edges):
    groups = [{port} for port in range(20)]
    for first, last in edges:
        merged = groups[first] | groups[last]
        for port in merged:
            groups[port] = merged
    return tuple(sorted({tuple(sorted(group)) for group in groups}))


@cache
def circles(through):
    return components(WIRES + tuple(
        (4 * box + a, 4 * box + b)
        for box, vertical in enumerate(through + (False,))
        for a, b in (THROUGH if vertical else HORIZONTAL)))


def partitions(before, after):
    remaining = set(range(len(before)))
    while remaining:
        source = {min(remaining)}
        target = set()
        while True:
            new_target = {j for j, b in enumerate(after)
                          if any(set(before[i]).intersection(b) for i in source)}
            if new_target == target:
                break
            target = new_target
            source = {i for i, a in enumerate(before)
                      if any(set(after[j]).intersection(a) for j in target)}
        remaining.difference_update(source)
        yield sorted(source), sorted(target)


def saddle(before, after, labels):
    """Ordinary multiplication or comultiplication from circle overlap."""
    branches = [0]
    for source, target in partitions(before, after):
        dots = sum((labels >> i) & 1 for i in source)
        if len(target) == 1:
            if dots == 2:
                return []
            terms = [dots << target[0]]
        else:
            assert len(source) == 1 and len(target) == 2
            bits = [1 << j for j in target]
            terms = [sum(bits)] if dots else bits
        branches = [partial | term for partial in branches for term in terms]
    return branches


def accumulate(vector, row, coefficient):
    value = (vector.get(row, 0) + coefficient) % 3
    if value:
        vector[row] = value
    elif row in vector:
        del vector[row]


def rank(columns):
    pivots = {}
    for column in columns:
        work = column.copy()
        while work:
            row = max(work)
            if row not in pivots:
                pivots[row] = work
                break
            lead = work[row] * pivots[row][row]
            for i, value in pivots[row].items():
                accumulate(work, i, -lead * value)
    return len(pivots)


def local_terms(length, positive):
    """Unnormalized matching and quantum shift at each local degree."""
    if positive:
        # Stacking on the *bottom* gives b -> -b, with saddle I -> U.
        # Global sign changes of a whole local arrow are immaterial.
        return [(True, 0)] + [(False, 1 - 2 * i) for i in range(1, length + 1)]
    return [(False, length - 1 - 2 * i) for i in range(length)] + [(True, -length)]


@cache
def horizontal(r, mark):
    lengths = (r + 1, r, r + 1, r)
    positive = (True, False, False, True)
    terms = [local_terms(size, sign) for size, sign in zip(lengths, positive, strict=True)]
    groups = defaultdict(list)
    topology = {}
    for state in product(*(range(size + 1) for size in lengths)):
        through, shifts = zip(*(box[i] for box, i in zip(terms, state, strict=True)))
        loops = circles(through)
        marked = next(i for i, loop in enumerate(loops) if mark in loop)
        topology[state] = loops, marked
        h = sum(state) - (2 * r + 1)
        for labels in range(1 << len(loops)):
            if (labels >> marked) & 1:
                continue
            q = sum(shifts) + 2 * r + 1 - len(loops) + 2 * labels.bit_count()
            groups[h, q].append((state, labels))
    indices = {degree: {basis: i for i, basis in enumerate(group)}
               for degree, group in groups.items()}
    differential = {}
    for (h, q), group in groups.items():
        destination = indices.get((h + 1, q), {})
        columns = []
        for state, labels in group:
            column = {}
            loops, _ = topology[state]
            for box, i in enumerate(state):
                size = lengths[box]
                if i == size:
                    continue
                target = state[:box] + (i + 1,) + state[box + 1:]
                target_loops, marked = topology[target]
                sign = (-1) ** sum(state[:box])
                if terms[box][i][0] != terms[box][i + 1][0]:
                    outputs = [(bits, 1) for bits in saddle(loops, target_loops, labels)]
                else:
                    assert loops == target_loops
                    exponent = i if positive[box] else size - 1 - i
                    outputs = []
                    for port, coefficient in ((4 * box, 1), (4 * box + 2, (-1) ** exponent)):
                        loop = next(j for j, points in enumerate(loops) if port in points)
                        if not (labels >> loop) & 1:
                            outputs.append((labels | (1 << loop), coefficient))
                for result, coefficient in outputs:
                    if not (result >> marked) & 1:
                        accumulate(column, destination[target, result], sign * coefficient)
            columns.append(column)
        differential[h, q] = columns
    ranks = {degree: rank(columns) for degree, columns in differential.items()}
    support = []
    for h, q in sorted(groups):
        for boundary in differential[h, q]:
            square = {}
            for i, sign in boundary.items():
                for j, coefficient in differential[h + 1, q][i].items():
                    accumulate(square, j, sign * coefficient)
            assert not square
        dimension = len(groups[h, q]) - ranks[h, q] - ranks.get((h - 1, q), 0)
        if dimension:
            support.append([h, q, dimension])
    return support


def determinant(matrix):
    # Independent Leibniz expansion. Largest recorded minor is 7 by 7.
    from itertools import permutations

    result = 0
    for order in permutations(range(len(matrix))):
        term = (-1) ** sum(a > b for i, a in enumerate(order) for b in order[i+1:])
        for row, col in enumerate(order):
            term *= matrix[row][col]
        result += term
    return result % 3


def check_horizontal():
    mirror = lambda h, q: (-h, -q - 2)
    expected = next(row['support'] for row in map(json.loads,
                    (ROOT / 'data/stage6-columns.jsonl').read_text().splitlines()) if row['r'] == 5)
    reference = horizontal(5, 0)
    assert reference == expected
    # The box exchange sends A.TL to C.TL and the half-turn sends T.TL to T.BR. Run all exterior
    # arc marks, including marks on the two different upper turnbacks.
    def reflect(port):
        box, corner = divmod(port, 4)
        return 4 * ((box + 2) % 4) + corner if box < 4 else 19 - corner

    wire_sets = {frozenset(edge) for edge in WIRES}
    assert {frozenset(map(reflect, edge)) for edge in WIRES} == wire_sets
    split_checks = 0
    for a, d in product((False, True), repeat=2):
        source, target = circles((a, False, True, d)), circles((a, True, True, d))
        for mark in range(20):
            marked_source = next(i for i, points in enumerate(source) if mark in points)
            marked_target = next(i for i, points in enumerate(target) if mark in points)
            start = ((1 << len(source)) - 1) ^ (1 << marked_source)
            end = ((1 << len(target)) - 1) ^ (1 << marked_target)
            assert [v for v in saddle(source, target, start) if not (v >> marked_target) & 1] == [end]
            split_checks += 1
    for mark, _ in WIRES:
        actual = horizontal(5, mark)
        reflected = horizontal(5, reflect(mark))
        assert {(h, q): d for h, q, d in actual} == {mirror(h, q): d for h, q, d in reflected}
        assert {2 * h + q for h, q, _ in actual} == {-2, 0}
    for through in product((False, True), repeat=4):
        assert len(circles(through)) == (sum(through) or 2)
    diagonal = Counter()
    for h, q, d in reference:
        diagonal[2 * h + q] += d
    print('horizontal r=5 dimensions:', dict(sorted(diagonal.items())))
    print('minimum h on delta=0:', min(h for h, q, _ in reference if 2*h + q == 0))
    print('smoothing patterns: 16; marked split cases:', split_checks, '; mirror arc pairs: 10')


def check_minors():
    certificate = json.loads((ROOT / 'data/stage6-verification.json').read_text())
    for case in certificate['cases']:
        results = [determinant(m['minor_mod_3']) for m in case['surjectivity_minors']]
        assert all(results)
        print(f"n={case['n']}: determinants mod 3 {results}")


if __name__ == '__main__':
    check_horizontal()
    check_minors()
