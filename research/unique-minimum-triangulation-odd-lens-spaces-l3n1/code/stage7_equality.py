#!/usr/bin/env python3
"""Check local F3 link cases and the binding graph on layered controls."""
from collections import Counter
from itertools import product
import json

import regina

from folded import folded

WEIGHT = (0, 3, 5, 4, 6)
KIND = {2: 1, 3: 2, 6: 3, 1: 4}


def kind(colours):
    equal_pairs = sum(colours[i] == colours[j] for i in range(4) for j in range(i))
    return KIND[equal_pairs]


def cycle_key(word):
    return min(word[i:] + word[:i] for word in (word, word[::-1]) for i in range(len(word)))


def local_checks():
    zero = {}
    for degree in range(4, 7):
        rows = set()
        for link in product((1, 2), repeat=degree):
            word = tuple(kind((0, 0, link[i - 1], link[i])) for i in range(degree))
            if set(word) == {1} or sum(WEIGHT[k] for k in word) != 18:
                continue
            rows.add(cycle_key(word))
            assert degree == 4 and (link[0] != link[2] or link[1] != link[3])
        zero[degree] = sorted(rows)
    assert zero == {4: [(1, 1, 4, 4), (1, 4, 1, 4)], 5: [], 6: []}
    flippable = {word: 0 for word in ((1, 1, 2, 2), (1, 2, 3, 2), (2, 2, 3, 3), (2, 3, 2, 4))}
    for link in product(range(3), repeat=4):
        word = cycle_key(tuple(kind((0, 0, link[i - 1], link[i])) for i in range(4)))
        if word in flippable:
            flippable[word] += 1
            assert link[0] != link[2] or link[1] != link[3]
    assert all(flippable.values())
    print('Local link cases', json.dumps(zero, sort_keys=True))
    print('Flippable octahedron colourings', sorted(flippable.items()))


def colours(tet, phi):
    values = [0]
    for vertex in range(1, 4):
        edge = tet.edge(0, vertex)
        mapping = tet.faceMapping(1, regina.Edge3.edgeNumber[0][vertex])
        values.append(phi[edge.index()] * (1 if mapping[0] == 0 else -1) % 3)
    return values


def binding_cycles(tri, kinds, phi):
    potentials = {tet.index(): colours(tet, phi) for tet in tri.tetrahedra()}
    rainbow = {}
    for i, values in potentials.items():
        faces = [f for f in range(4) if len({values[v] for v in range(4) if v != f}) == 3]
        if kinds[i] == 4:
            assert len(faces) == 2
            rainbow[i] = faces
        else:
            assert not faces
    orbit = {}
    monodromies = []
    for start in rainbow:
        if start in orbit:
            continue
        i, exit_face = start, rainbow[start][0]
        shift = 0
        while i not in orbit:
            orbit[i] = len(monodromies)
            tet = tri.tetrahedron(i)
            target = tet.adjacentTetrahedron(exit_face).index()
            perm = tet.adjacentGluing(exit_face)
            differences = {(potentials[target][perm[v]] - potentials[i][v]) % 3
                           for v in range(4) if v != exit_face}
            assert len(differences) == 1
            shift += differences.pop()
            i = target
            exit_face, = set(rainbow[i]) - {perm[exit_face]}
        assert (i, exit_face) == (start, rainbow[start][0])
        monodromies.append(shift % 3)
    return orbit, monodromies


def layered_control(n, q):
    tri = regina.LensSpace(3 * n, q).construct()
    details = folded(tri, detail=True)
    kinds, phi = details['tet_types'], details['phi']
    m = (n - 1) if q == 1 else (n - 1) // 2
    assert details['types'] == [m, 0, 0, 2 * m]
    assert details['chi'] == 1 - m and details['quad_only'] == details['surplus6'] == 0
    orbit, monodromies = binding_cycles(tri, kinds, phi)
    assert len(monodromies) == m + 1 and all(monodromies)
    graph = Counter()
    for i, k in enumerate(kinds):
        if k != 1:
            continue
        tet = tri.tetrahedron(i)
        neighbours = Counter(tet.adjacentTetrahedron(f).index() for f in range(4))
        assert sorted(neighbours.values()) == [2, 2]
        ids = [orbit[j] for j in neighbours]
        assert len(set(ids)) == 2
        graph.update(ids)
    assert graph == Counter(orbit.values())
    assert Counter(graph.values()) == Counter([1, 1] + [2] * (m - 1))
    assert all(tri.with44(edge, axis) is None for edge in tri.edges() if edge.degree() == 4
               for axis in (0, 1))
    print(f'L({3*n},{q}) t={tri.size()} chi={details["chi"]} twisted={m+1} '
          f'binding_lengths=1^2,2^{m-1} sig={tri.isoSig()}')


if __name__ == '__main__':
    local_checks()
    for n in (2, 3, 5, 7, 9, 15, 21):
        layered_control(n, 1)
    for n in (5, 7, 9, 11, 15):
        layered_control(n, 2)
