#!/usr/bin/env python3
"""Exhaustive bipartition census using Tits matrices and weak-order intervals."""
import argparse
import csv
from dataclasses import dataclass, field
import sys


# Edge triples use zero-based generator indices. Zero denotes infinity.
SYSTEMS = {
    "A3": (3, ((0, 1, 3), (1, 2, 3))),
    "B3": (3, ((0, 1, 4), (1, 2, 3))),
    "H3": (3, ((0, 1, 5), (1, 2, 3))),
    "H4": (4, ((0, 1, 5), (1, 2, 3), (2, 3, 3))),
    "aA2": (3, ((0, 1, 3), (1, 2, 3), (0, 2, 3))),
    "aB2": (3, ((0, 1, 4), (1, 2, 4))),
    "aG2": (3, ((0, 1, 6), (1, 2, 3))),
    "T334": (3, ((0, 1, 3), (1, 2, 3), (0, 2, 4))),
    "T237": (3, ((0, 1, 3), (1, 2, 7))),
    "TriangleTail": (4, ((0, 1, 3), (0, 3, 3), (1, 3, 3), (2, 3, 3))),
    "Linf33": (4, ((0, 1, 0), (1, 2, 3), (2, 3, 3))),
    "RApath": (4, ((0, 1, 0), (1, 2, 0), (2, 3, 0))),
}
# a = 2 cos(pi/m). Each tuple gives the coefficients of a**degree.
POWER = {4: (2, 0), 5: (1, 1), 6: (3, 0), 7: (-1, 2, 1)}
INTEGER_WEIGHT = {0: 2, 3: 1}


class Representation:
    def __init__(self, rank, edges):
        exotic = {m for _, _, m in edges if m in POWER}
        if len(exotic) > 1:
            raise ValueError("this implementation needs at most one noninteger weight")
        self.power = POWER[next(iter(exotic))] if exotic else (0,)
        self.degree = len(self.power)
        self.edges = [[] for _ in range(rank)]
        for s, t, m in edges:
            weight = INTEGER_WEIGHT.get(m)
            self.edges[s].append((t, weight))
            self.edges[t].append((s, weight))
        self.identity = tuple(
            tuple(int(i == j and k == 0) for i in range(rank) for k in range(self.degree))
            for j in range(rank)
        )

    def times_parameter(self, vector):
        degree = self.degree
        result = []
        for offset in range(0, len(vector), degree):
            top = vector[offset + degree - 1]
            result.append(self.power[0] * top)
            for k in range(1, degree):
                result.append(vector[offset + k - 1] + self.power[k] * top)
        return tuple(result)

    def append(self, matrix, s):
        # Column t represents w(alpha_t). Right multiplication by s only
        # changes column s and the columns indexed by its noncommuting neighbors.
        result = list(matrix)
        root = matrix[s]
        result[s] = tuple(-x for x in root)
        for t, weight in self.edges[s]:
            increment = (
                self.times_parameter(root) if weight is None
                else root if weight == 1
                else tuple(2 * x for x in root)
            )
            result[t] = tuple(x + y for x, y in zip(matrix[t], increment))
        return tuple(result)


@dataclass(slots=True, eq=False)
class Element:
    matrix: tuple
    inversions: frozenset
    word: str
    predecessors: list = field(default_factory=list)


def weak_ideal(top):
    seen = {top}
    stack = [top]
    while stack:
        x = stack.pop()
        yield x
        for parent in x.predecessors:
            if parent not in seen:
                seen.add(parent)
                stack.append(parent)


def search(system, cutoff):
    rank, edges = SYSTEMS[system]
    rep = Representation(rank, edges)
    identity = Element(rep.identity, frozenset(), "")
    matrices = {identity.matrix: identity}
    inv_index = {identity.inversions: identity}
    frontier = [identity]

    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("length", "elements", "bip_elements", "pairs", "interval_visits", "violations"))
    for length in range(cutoff + 1):
        next_layer = []
        bip_elements = pairs = interval_visits = violations = 0
        for w in frontier:
            pair_count = 0
            for u in weak_ideal(w):
                interval_visits += 1
                if not 0 < len(u.word) <= length // 2:
                    continue
                v = inv_index.get(w.inversions - u.inversions)
                if v is None or (len(v.word) == len(u.word) and v.word <= u.word):
                    continue
                pair_count += 1
                counts = tuple(len(x.predecessors) for x in (w, u, v))
                if system == "A3" and w.word in {"12321", "32123"}:
                    print(f"Example 1.5: {w.word} = top, {u.word} | {v.word}, descents {counts}",
                          file=sys.stderr)
                if counts[0] != counts[1] + counts[2]:
                    violations += 1
                    print(f"Counterexample candidate: {system} {w.word} {u.word} {v.word} {counts}",
                          file=sys.stderr, flush=True)
            bip_elements += bool(pair_count)
            pairs += pair_count

            if length == cutoff:
                continue
            for s in range(rank):
                key = rep.append(w.matrix, s)
                target = matrices.get(key)
                if target is not None and len(target.word) < length:
                    assert len(target.word) == length - 1 and target in w.predecessors
                    assert w.inversions == target.inversions | {
                        tuple(-x for x in w.matrix[s])
                    }
                    continue
                inversions = w.inversions | {w.matrix[s]}
                assert len(inversions) == length + 1
                if target is None:
                    assert inversions not in inv_index
                    target = Element(key, inversions, w.word + str(s + 1))
                    next_layer.append(target)
                    matrices[key] = target
                    inv_index[inversions] = target
                else:
                    assert len(target.word) == length + 1
                    assert target.inversions == inversions
                target.predecessors.append(w)
        writer.writerow((length, len(frontier), bip_elements, pairs, interval_visits, violations))
        sys.stdout.flush()
        if not next_layer:
            if length < cutoff:
                print(f"{system}: closed at length {length}, {len(matrices)} elements", file=sys.stderr)
            break
        frontier = next_layer


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("system", choices=SYSTEMS)
    parser.add_argument("cutoff", type=int)
    args = parser.parse_args()
    if args.cutoff < 0:
        parser.error("cutoff must be nonnegative")
    search(args.system, args.cutoff)
