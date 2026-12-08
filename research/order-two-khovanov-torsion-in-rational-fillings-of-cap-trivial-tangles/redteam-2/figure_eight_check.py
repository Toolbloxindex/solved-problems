"""Independent port-graph and low-degree even Khovanov checks, Python 3."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import re


# Within a crossing the four vertices are NW, NE, SE, SW.
HORIZONTAL = ((0, 1), (2, 3))
VERTICAL = ((0, 3), (1, 2))
STRAIGHT = ((0, 2), (1, 3))


def diagram(word, turns):
    edges = []
    west, east = 0, 1
    live = [west, east]
    vertices = 2
    crossings = []

    def allocate(size):
        nonlocal vertices
        block = tuple(range(vertices, vertices + size))
        vertices += size
        return block

    for token in word.split('.'):
        symbol, column = token[0], int(token[1:])
        if symbol in 'lr':
            cap = allocate(2)
            edges.append(cap)
            live[column:column] = cap
        elif symbol == 'u':
            edges.append(tuple(live[column:column + 2]))
            del live[column:column + 2]
        else:
            assert symbol in 'xy'
            nw, ne, se, sw = allocate(4)
            crossings.append(((nw, ne, se, sw), symbol == 'y'))
            edges.extend(((live[column], nw), (live[column + 1], ne)))
            live[column:column + 2] = [sw, se]

    assert len(live) == 2
    if turns is None:
        edges.extend(zip((west, east), live))
    else:
        top, bottom = east, live[1]
        for _ in range(abs(turns)):
            nw, ne, se, sw = allocate(4)
            edges.extend(((top, nw), (bottom, sw)))
            crossings.append(((nw, ne, se, sw), turns > 0))
            top, bottom = ne, se
        edges.extend(((top, west), (bottom, live[0])))
    return edges, crossings


def port_cycles(wires, crossings, state=None):
    neighbors = defaultdict(list)
    for a, b in wires:
        neighbors[a].append(b)
        neighbors[b].append(a)
    for index, (ports, right_over) in enumerate(crossings):
        if state is None:
            pairs = STRAIGHT
        else:
            # The 0-resolution is the A-smoothing of the overpass.
            horizontal = bool(state & (1 << index)) == right_over
            pairs = HORIZONTAL if horizontal else VERTICAL
        for i, j in pairs:
            a, b = ports[i], ports[j]
            neighbors[a].append(b)
            neighbors[b].append(a)
    assert all(len(adjacent) == 2 for adjacent in neighbors.values())
    cycles = []
    seen = set()
    for start in range(len(neighbors)):
        if start in seen:
            continue
        cycle = []
        previous, current = None, start
        while current not in seen:
            seen.add(current)
            cycle.append(current)
            a, b = neighbors[current]
            previous, current = current, b if a == previous else a
        assert current == start
        cycles.append(cycle)
    return cycles


def crossing_signs(cycle, crossings):
    outgoing = dict(zip(cycle, cycle[1:] + cycle[:1]))
    signs = []
    for (nw, ne, se, sw), right_over in crossings:
        parallel = (outgoing[nw] == se) == (outgoing[ne] == sw)
        signs.append(1 if parallel == right_over else -1)
    return signs


def enhanced_basis(states, n_positive, n_negative, reduced):
    bases, dimensions = {}, Counter()
    for state, circles in states.items():
        degree = state.bit_count() - n_negative
        mark = next(circle for circle in circles if 0 in circle)
        optional = [circle for circle in circles if not reduced or circle != mark]
        base_dots = {mark} if reduced else set()
        basis = {}
        for size in range(len(optional) + 1):
            for dots in combinations(optional, size):
                labels = frozenset(base_dots.union(dots))
                quantum = degree + n_positive - n_negative + len(circles)
                quantum += int(reduced) - 2 * len(labels)
                slot = dimensions[degree, quantum]
                dimensions[degree, quantum] += 1
                basis[labels] = (quantum, slot)
        bases[state] = basis
    return bases, dimensions


def insert(pivots, column, prime):
    while column:
        pivot = min(column)
        coefficient = column[pivot]
        if pivot not in pivots:
            inverse = pow(coefficient, -1, prime)
            pivots[pivot] = {row: value * inverse % prime for row, value in column.items()}
            return
        for row, value in pivots[pivot].items():
            updated = (column.get(row, 0) - coefficient * value) % prime
            if updated:
                column[row] = updated
            else:
                column.pop(row, None)


def differential_ranks(states, bases, n_crossings, prime, degrees, selected_quantum=None):
    pivots = defaultdict(dict)
    for state, old in states.items():
        degree = state.bit_count()  # The residual diagrams have no negative crossings.
        if degree not in degrees:
            continue
        actions = []
        for crossing in range(n_crossings):
            bit = 1 << crossing
            if state & bit:
                continue
            target = state | bit
            new = states[target]
            removed, added = old - new, new - old
            assert sorted((len(removed), len(added))) == [1, 2]
            sign = 1 if (state & (bit - 1)).bit_count() % 2 == 0 else prime - 1
            actions.append((target, removed, added, sign))
        for dots, (quantum, _) in bases[state].items():
            if selected_quantum is not None and quantum != selected_quantum:
                continue
            column = {}
            for target, removed, added, sign in actions:
                unchanged = dots - removed
                dot_count = len(dots & removed)
                if len(removed) == 2:
                    outputs = (unchanged | added,) if dot_count == 1 else (unchanged,)
                    if dot_count == 2:
                        outputs = ()
                elif dot_count:
                    outputs = (unchanged | added,)
                else:
                    outputs = tuple(unchanged | {circle} for circle in added)
                for labels in outputs:
                    q_target, row = bases[target][labels]
                    assert quantum == q_target and row not in column
                    column[row] = sign
            insert(pivots[degree, quantum], column, prime)
    return {degree: len(columns) for degree, columns in pivots.items()}


def check(word, turns):
    wires, crossings = diagram(word, turns)
    strands = port_cycles(wires, crossings)
    counts = Counter()
    states = {}
    for state in range(1 << len(crossings)):
        circles = port_cycles(wires, crossings, state)
        if len(circles) == 1:
            counts[state.bit_count() % 4] += 1
        if turns in (-3, -5) and state.bit_count() <= 4:
            states[state] = frozenset(frozenset(circle) for circle in circles)
    assert not (counts[0] + counts[2] and counts[1] + counts[3])
    determinant = abs(counts[0] - counts[2]) + abs(counts[1] - counts[3])
    result = {'m': turns, 'components': len(strands), 'determinant': determinant}
    if turns not in (-3, -5):
        return result

    signs = crossing_signs(strands[0], crossings)
    assert len(strands) == 1 and signs.count(1) == len(crossings)
    result['all_crossings_positive'] = True
    bases, dimensions = enhanced_basis(states, len(crossings), 0, reduced=True)
    ranks = differential_ranks(states, bases, len(crossings), 2, range(4))
    low_homology = []
    for (degree, quantum), dimension in sorted(dimensions.items()):
        if degree not in (1, 2, 3):
            continue
        homology = dimension - ranks.get((degree - 1, quantum), 0) - ranks.get((degree, quantum), 0)
        assert homology >= 0
        if homology:
            low_homology.append([degree, quantum, homology])
    result['reduced_mod2_degrees_1_to_3'] = low_homology

    # An odd-prime rank is a lower bound for rational rank. A strict excess
    # over the binary rank forces a 2-primary factor in the integral cokernel.
    bases, _ = enhanced_basis(states, len(crossings), 0, reduced=False)
    quantum = len(crossings) + 3
    key = (2, quantum)
    result['unreduced_d2_quantum'] = quantum
    result['unreduced_d2_ranks_mod_2_and_3'] = [
        differential_ranks(states, bases, len(crossings), prime, {2}, quantum)[key]
        for prime in (2, 3)
    ]
    assert result['unreduced_d2_ranks_mod_2_and_3'][0] < result['unreduced_d2_ranks_mod_2_and_3'][1]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source_html', type=Path, help='Thin links T_4_1 primary data page')
    args = parser.parse_args()
    match = re.search(r'% T_4_1<br>\s*([rluxy\d.]+)<br>', args.source_html.read_text())
    assert match, 'Published Morse word not found'
    cases = (None, 0, 1, -4, -3, -5)
    results = [check(match[1], turns) for turns in cases]
    assert [row['determinant'] for row in results] == [1, 4, 5, 0, 1, 1]
    assert [row['components'] for row in results] == [1, 2, 1, 2, 1, 1]
    assert results[-2]['reduced_mod2_degrees_1_to_3'] == [[2, 14, 1], [3, 16, 1]]
    assert results[-1]['reduced_mod2_degrees_1_to_3'] == [[2, 16, 1], [3, 18, 1]]
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
