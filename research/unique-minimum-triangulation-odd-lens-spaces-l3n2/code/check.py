#!/usr/bin/env python3
"""Replay the finite gluing check for the odd L(3n,2) uniqueness proof."""

import argparse
from itertools import combinations, permutations, product
from math import gcd


QUAD_COLOURS = (0, 0, 1, 1)
BRANCH_COLOURS = (0, 0, 1, 2)
FACE_MAPS = ((2, 3, 1, 0), (3, 2, 0, 1), (0, 1, 3, 2), (1, 0, 2, 3))
RAINBOW_MAPS = ((1, 0, 2, 3), (1, 2, 3, 0), (1, 3, 0, 2))
MATCHINGS = ((2, 1, 3, 5, 4, 0), (5, 1, 0, 2, 4, 3), (2, 1, 0, 5, 4, 3))
STATE_NAMES = 'ABC'
EDGES = tuple(combinations(range(4), 2))
EDGE_INDEX = {edge: i for i, edge in enumerate(EDGES)}
TEMPLATES = (
    ('interleaved bouquet', ((0, 1, 2, 3),), ((0, 2), (1, 3))),
    ('adjacent bouquet', ((0, 1, 2, 3),), ((0, 1), (2, 3))),
    ('theta same order', ((0, 1, 2), (3, 4, 5)), ((0, 3), (1, 4), (2, 5))),
    ('theta opposite order', ((0, 1, 2), (3, 4, 5)), ((0, 3), (1, 5), (2, 4))),
    ('joined loops', ((0, 1, 2), (3, 4, 5)), ((0, 1), (2, 3), (4, 5))),
)
EXPECTED = (
    {((1, 1, 1, 1), x) for x in ((0, 1), (1, 0), (1, 1))}
    | {((2, 2, 2, 2), x) for x in ((0, 0), (0, 1), (1, 0))},
    {((1, a, 1, b), (0, 0)) for a, b in ((0, 2), (1, 1), (2, 0))}
    | {((2, a, 2, b), (1, 1)) for a, b in ((0, 1), (1, 0), (2, 2))},
    set(), set(), set(),
)


class EdgeClasses:
    def __init__(self, size):
        self.parents = list(range(size))

    def root(self, index):
        while self.parents[index] != index:
            index = self.parents[index]
        return index

    def identify(self, a, b):
        self.parents[self.root(a)] = self.root(b)


def verify_face_maps():
    odd = tuple(p for p in permutations(range(4))
                if sum(p[i] > p[j] for i, j in EDGES) % 2)
    for face, target in enumerate((2, 2, 3, 3)):
        maps = [p for p in odd if p[face] == target and all(
            (QUAD_COLOURS[i] + QUAD_COLOURS[face] - 1) % 3 == BRANCH_COLOURS[p[i]]
            for i in range(4) if i != face)]
        assert maps == [FACE_MAPS[face]]
    for shift, expected in enumerate(RAINBOW_MAPS):
        for face in (0, 1):
            maps = [p for p in odd if p[0] == face and all(
                (BRANCH_COLOURS[i] + shift) % 3 == BRANCH_COLOURS[p[i]] for i in (1, 2, 3))]
            assert maps == ([expected] if face == 1 else [])


def compose(left, right, shift):
    """Glue the second port of left to the first port of right."""
    exposed = (0, 1, 2, 9, 10, 11)
    mapping = left + tuple(i + 6 for i in right)
    gluing = {3 * a + j: 3 * b + (j - shift) % 3
              for a, b in ((1, 2), (2, 1)) for j in range(3)}
    visited = set()
    result = []
    for i in exposed:
        while True:
            assert i not in visited
            visited.add(i)
            destination = mapping[i]
            if destination not in gluing:
                result.append(exposed.index(destination))
                break
            i = gluing[destination]
    circuits = 0
    for i in range(3, 9):
        if i not in visited:
            circuits += 1
            while i not in visited:
                visited.add(i)
                i = gluing[mapping[i]]
    return tuple(result), circuits


def verify_transitions():
    for state, shift, switch in product(range(3), (1, 2), (0, 1)):
        if state == 2:
            expected = (2, 2)
        elif state == switch and shift == switch + 1:
            expected = (state, 2)
        else:
            expected = (2, 1)
        matching, circuits = compose(MATCHINGS[state], MATCHINGS[switch], shift)
        assert (MATCHINGS.index(matching), circuits) == expected


def circuit_count(cycles, pairs, shifts, states):
    predecessor = {b: a for cycle in cycles for a, b in zip(cycle, cycle[1:] + cycle[:1])}
    permutation = {}
    for ports, state in zip(pairs, states, strict=True):
        for i, position in enumerate(MATCHINGS[state]):
            port, j = divmod(position, 3)
            previous = predecessor[ports[port]]
            permutation[ports[i // 3], i % 3] = previous, (j - shifts[previous]) % 3
    circuits = 0
    while permutation:
        start = next(iter(permutation))
        cursor = permutation.pop(start)
        while cursor != start:
            cursor = permutation.pop(cursor)
        circuits += 1
    return circuits


def expand(cycles, pairs, shifts, chain_switches):
    """Expand a core to tetrahedron face pairings and retain the mark on every edge."""
    cycles = list(cycles)
    shifts = list(shifts)
    attachments = []
    for (a, b), switches in zip(pairs, chain_switches, strict=True):
        for switch in switches[:-1]:
            port = len(shifts)
            cycles.append((port, port + 1))
            shifts.extend((switch + 1,) * 2)
            attachments.append((a, port, switch))
            a = port + 1
        attachments.append((a, b, switches[-1]))
    num_ports = len(shifts)
    gluings = [(a, 0, b, RAINBOW_MAPS[shifts[a]]) for cycle in cycles
               for a, b in zip(cycle, cycle[1:] + cycle[:1])]
    for quad, (a, b, switch) in enumerate(attachments, num_ports):
        for face, port in enumerate((a, b, (a, b)[switch], (b, a)[switch])):
            gluings.append((quad, face, port, FACE_MAPS[face]))
    colours = (BRANCH_COLOURS,) * num_ports + (QUAD_COLOURS,) * len(attachments)
    return gluings, colours


def edge_classes(gluings, num_tets):
    classes = EdgeClasses(6 * num_tets)
    for a, face, b, perm in gluings:
        for i, j in EDGES:
            if face in (i, j):
                continue
            target = tuple(sorted((perm[i], perm[j])))
            classes.identify(6 * a + EDGE_INDEX[i, j], 6 * b + EDGE_INDEX[target])
    return classes


def verify_block_matchings():
    for switch in (0, 1):
        ports = (0, 1, (0, 1)[switch], (1, 0)[switch])
        gluings = [(2, face, port, FACE_MAPS[face]) for face, port in enumerate(ports)]
        classes = edge_classes(gluings, 3)
        positions = [[], []]
        for port, face, colour in product((0, 1), (0, 1), range(3)):
            vertices = {BRANCH_COLOURS[i]: i for i in range(4) if i != face}
            edge = tuple(sorted((vertices[colour], vertices[(colour + 1) % 3])))
            positions[face].append(classes.root(6 * port + EDGE_INDEX[edge]))
        nonzero_roots = {
            classes.root(6 * tet + index)
            for tet, colours in enumerate((BRANCH_COLOURS, BRANCH_COLOURS, QUAD_COLOURS))
            for index, (i, j) in enumerate(EDGES) if colours[i] != colours[j]
        }
        assert set(positions[0]) == set(positions[1]) == nonzero_roots
        assert len(nonzero_roots) == 6
        assert tuple(positions[1].index(root) for root in positions[0]) == MATCHINGS[switch]


def direct_count(gluings, colours):
    classes = edge_classes(gluings, len(colours))
    zero = set()
    nonzero = set()
    for tet, values in enumerate(colours):
        for pos, (i, j) in enumerate(EDGES):
            roots = zero if values[i] == values[j] else nonzero
            roots.add(classes.root(6 * tet + pos))
    assert zero.isdisjoint(nonzero)
    assert len(zero) * 3 == len(colours)
    return len(nonzero)


def verify_core():
    print('Local face maps, two block matchings and 12 transitions verified')
    for index, (name, cycles, pairs) in enumerate(TEMPLATES):
        accepted = set()
        total = 0
        for shifts in product(range(3), repeat=2 * len(pairs)):
            if any(sum(shifts[i] for i in cycle) % 3 == 0 for cycle in cycles):
                continue
            for states in product(range(3), repeat=len(pairs)):
                outer = circuit_count(cycles, pairs, shifts, states)
                # State C is represented by switch 0 followed by switch 1 at shift 1.
                chains = tuple((0, 1) if s == 2 else (s,) for s in states)
                assert direct_count(*expand(cycles, pairs, shifts, chains)) == outer + states.count(2)
                total += 1
                if outer == 2 * len(pairs) + 1 + states.count(2):
                    accepted.add((shifts, states))
        assert accepted == EXPECTED[index]
        print(f'{name}: {len(accepted)} of {total}')
        for shifts, states in sorted(accepted):
            print(' ', ''.join(map(str, shifts)), ''.join(STATE_NAMES[s] for s in states))


def expected_homology(index, shifts, states, lengths):
    # Conjugate the shift-2 rows by exchanging u and v.
    if shifts[0] == 2:
        shifts = tuple(-s % 3 for s in shifts)
        states = tuple(1 - s for s in states)
    k, l = lengths
    if index == 1:
        if shifts[1] == 1:
            return 1, (3 * gcd(k, l),)
        return 0, (3 * gcd(k, l), 3 * k * l // gcd(k, l))
    if states == (1, 0):
        states = (0, 1)
        k, l = l, k
    a, b = (3 * k - 1, 2) if states == (0, 1) else (2, 3 * k - 1)
    c, d = 3 * l + 1, 1 - 3 * l
    determinant = abs(a * d - b * c)
    order = 3 * (3 * k * l - k + l + 1) if states == (0, 1) else 3 * (3 * k * l + k + l - 1)
    assert determinant == order and order != 3 * (2 * k + 2 * l + 1)
    first_factor = gcd(a, b, c, d)
    return 0, tuple(i for i in (first_factor, determinant // first_factor) if i > 1)


def regina_checks(census_path):
    import regina

    print('Regina', regina.versionString())
    cases = 0
    for index, (_, cycles, pairs) in enumerate(TEMPLATES[:2]):
        for shifts, states in sorted(EXPECTED[index]):
            for lengths in product(range(1, 6), repeat=2):
                chains = tuple((s,) * k for s, k in zip(states, lengths, strict=True))
                gluings, colours = expand(cycles, pairs, shifts, chains)
                tri = regina.Triangulation3()
                tets = tri.newTetrahedra(len(colours))
                for a, face, b, perm in gluings:
                    tets[a].join(face, tets[b], regina.Perm4(*perm))
                expected = expected_homology(index, shifts, states, lengths)
                assert tri.isValid() and tri.isOrientable()
                assert tri.countEdges() == 3 * sum(lengths) + 1
                is_closed = index == 0 or len(set(shifts)) > 1
                assert tri.isClosed() == is_closed
                if is_closed:
                    assert tri.countVertices() == 1
                    homology = tri.homology()
                    factors = tuple(int(str(homology.invariantFactor(i)))
                                    for i in range(homology.countInvariantFactors()))
                    assert (homology.rank(), factors) == expected
                    cases += 1
                else:
                    assert tri.countVertices() == 2 and expected[0] == 1
    print('Expanded models: 300 checked,', cases, 'closed one-vertex homology checks')
    if census_path:
        census = regina.open(census_path)
        assert census is not None
        for order, size in ((15, 6), (21, 9)):
            packet = census
            candidates = []
            while packet:
                if packet.label() == f'L({order},2)':
                    child = packet.firstChild()
                    while child:
                        if isinstance(child, regina.PacketOfTriangulation3):
                            candidates.append((child.size(), child.isoSig()))
                        child = child.nextSibling()
                packet = packet.nextTreePacket()
            assert len(candidates) == 1 and candidates[0][0] == size
            assert candidates[0][1] == regina.LensSpace(order, 2).construct().isoSig()
            print(f'Census L({order},2):', *candidates[0])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--regina', action='store_true', help='also construct the expanded models')
    parser.add_argument('--census', help='path to the optional complete closed orientable census')
    options = parser.parse_args()
    verify_face_maps()
    verify_block_matchings()
    verify_transitions()
    verify_core()
    if options.regina or options.census:
        regina_checks(options.census)
