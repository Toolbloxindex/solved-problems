"""Enumerate the Sylow subgroups relevant to a finite Sp4 character census.

This measures subgroup and linear character inputs. It does not evaluate an
Sp4 character or test Conjecture 1.1.
"""

from collections import Counter
from itertools import combinations, product
import json


def bracket(a, b, p):
    x, y, z, _ = a
    u, v, w, _ = b
    return (0, 0, (x*v-y*u) % p, 2*(x*w-z*u) % p)


def rref_bases(p):
    for dimension in range(5):
        for pivots in combinations(range(4), dimension):
            free = [(i, j) for i, pivot in enumerate(pivots)
                    for j in range(pivot+1, 4) if j not in pivots]
            for coefficients in product(range(p), repeat=len(free)):
                basis = [[int(j == pivot) for j in range(4)] for pivot in pivots]
                for (i, j), c in zip(free, coefficients):
                    basis[i][j] = c
                yield pivots, basis


def lies_in(vector, pivots, basis, p):
    return all((v - sum(vector[pivot] * row[j] for pivot, row in zip(pivots, basis))) % p == 0
               for j, v in enumerate(vector))


def lie_inventory(p):
    counts = Counter()
    for pivots, basis in rref_bases(p):
        brackets = [bracket(a, b, p) for a, b in combinations(basis, 2)]
        if not all(lies_in(v, pivots, basis, p) for v in brackets):
            continue
        nonzero = [(v[2], v[3]) for v in brackets if any(v)]
        derived_dimension = 0
        if nonzero:
            x, y = nonzero[0]
            derived_dimension = 1 + any((x*v-y*u) % p for u, v in nonzero)
        dimension = len(basis)
        counts[p**dimension, p**(dimension-derived_dimension)] += 1
    return counts


def group_three(with_characters=False):
    p = 3
    elements = list(product(range(p), repeat=4))
    positions = {a: i for i, a in enumerate(elements)}

    def multiply(left, right):
        x, y, z, w = left
        a, b, c, d = right
        return ((x+a) % p, (y+b) % p, (z+c+x*b) % p, (w+d+x*(c-a*b)-z*a) % p)

    mul = [[positions[multiply(a, b)] for b in elements] for a in elements]
    identity = 0
    inverse = [row.index(identity) for row in mul]
    conjugation = [[mul[mul[a][b]][inverse[a]] for b in range(len(elements))]
                   for a in range(len(elements))]
    assert all(mul[a][inverse[a]] == mul[inverse[a]][a] == identity
               for a in range(len(elements)))

    def subgroup(generators):
        known = {identity}
        queue = [identity]
        for x in queue:
            for a in generators:
                y = mul[x][a]
                if y not in known:
                    known.add(y)
                    queue.append(y)
        return known

    trivial = frozenset({identity})
    found = {trivial}
    queue = [trivial]
    characters = {trivial: [{identity: 0}]}
    for h in queue:
        covered = set(h)
        for a in range(len(elements)):
            if a in covered:
                continue
            square = mul[a][a]
            if mul[square][a] not in h or not all(conjugation[a][b] in h for b in h):
                continue
            extension = h | {mul[b][a] for b in h} | {mul[b][square] for b in h}
            assert len(extension) == p * len(h)
            if extension not in found:
                found.add(extension)
                queue.append(extension)
                if with_characters:
                    characters[extension] = [
                        {mul[b][factor]: (phase + i*value) % 9
                         for b, phase in character.items()
                         for i, factor in enumerate((identity, a, square))}
                        for character in characters[h]
                        if all(character[b] == character[conjugation[a][b]] for b in h)
                        for value in range(9)
                        if (3*value-character[mul[square][a]]) % 9 == 0
                    ]
            covered.update(extension)

    counts = Counter()
    for h in queue:
        commutators = {mul[conjugation[a][b]][inverse[b]] for a, b in combinations(h, 2)}
        derived = subgroup(sorted(commutators))
        assert derived <= h
        count = len(h)//len(derived)
        counts[len(h), count] += 1
        if with_characters:
            assert len(characters[h]) == count
            for character in characters[h]:
                assert all(character[mul[a][b]] == (character[a]+character[b]) % 9
                           for a, b in product(h, repeat=2))
    if with_characters:
        return counts, (([elements[a] for a in sorted(h)],
                         ([character[a] for a in sorted(h)] for character in characters[h]))
                        for h in queue)
    return counts


def report(p, counts):
    return {
        "prime": p,
        "subgroups": sum(counts.values()),
        "subgroup_character_pairs": sum(chars*n for (_, chars), n in counts.items()),
        "summands_per_character_row": sum(order*chars*n for (order, chars), n in counts.items()),
        "strata": [[order, chars, n] for (order, chars), n in sorted(counts.items())],
    }


if __name__ == "__main__":
    for p in (3, 5, 7):
        counts = group_three() if p == 3 else lie_inventory(p)
        print(json.dumps(report(p, counts)))
