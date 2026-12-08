"""Exact sparse integer search for Kanakubo (12), (21), and (17)–(20)."""
import argparse
from collections import deque
from hashlib import sha256
from itertools import product
import json
from time import perf_counter


def cartan(rank, edges):
    rows = [[2 * (i == j) for j in range(rank)] for i in range(rank)]
    for i, j, a, b in edges:
        rows[i - 1][j - 1] = -a
        rows[j - 1][i - 1] = -b
    return tuple(map(tuple, rows))


def simple(edges):
    return [(*edge, 1, 1) for edge in edges]


E6 = simple([(1, 3), (3, 4), (2, 4), (4, 5), (5, 6)])
MATRICES = {
    "B2": cartan(2, [(1, 2, 1, 2)]),
    "F4": cartan(4, simple([(1, 2), (3, 4)]) + [(2, 3, 1, 2)]),
    "E6": cartan(6, E6),
    "E7": cartan(7, E6 + simple([(6, 7)])),
    "E8": cartan(8, E6 + simple([(6, 7), (7, 8)])),
    "G2aff": cartan(3, [(1, 2, 1, 1), (2, 3, 1, 3)]),
    "D4tw": cartan(3, [(1, 2, 1, 1), (2, 3, 3, 1)]),
    "H211": cartan(3, [(1, 2, 2, 2), (2, 3, 1, 1), (1, 3, 1, 1)]),
    "H222": cartan(3, [(1, 2, 2, 2), (2, 3, 2, 2), (1, 3, 2, 2)]),
    "Hstar": cartan(3, [(1, 2, 1, 2), (2, 3, 3, 1)]),
}


def orders(matrix):
    rank = len(matrix)
    edges = [(i, j) for i in range(rank) for j in range(i + 1, rank) if matrix[i][j]]
    for bits in product((0, 1), repeat=len(edges)):
        predecessors = [set() for _ in matrix]
        for (i, j), bit in zip(edges, bits):
            source, target = (j, i) if bit else (i, j)
            predecessors[target].add(source)
        todo = set(range(rank))
        order = []
        while todo:
            index = next((i for i in sorted(todo) if not predecessors[i] & todo), None)
            if index is None:
                break
            todo.remove(index)
            order.append(index)
        if not todo:
            yield tuple(order)


def moved(form, beta, sign):
    result = dict(form)
    for position, coefficient in beta:
        result[position] = result.get(position, 0) + sign * coefficient
        if result[position] == 0:
            del result[position]
    return tuple(sorted(result.items()))


class Model:
    # Position is zero-based (occurrence minus one) * rank + zero-based color.
    def __init__(self, matrix, order):
        self.rank = len(matrix)
        index = {color: step for step, color in enumerate(order)}
        self.steps = [
            [(0, 1), (self.rank, 1)] + [
                (self.rank * (index[j] < index[i]) + j - i, value)
                for j, value in enumerate(row) if value < 0
            ]
            for i, row in enumerate(matrix)
        ]
        self.betas = {}

    def beta(self, position):
        if position not in self.betas:
            self.betas[position] = tuple(
                (position + offset, value) for offset, value in self.steps[position % self.rank]
            )
        return self.betas[position]

    def positive(self, form):
        for position, coefficient in form:
            if coefficient > 0:
                yield position, moved(form, self.beta(position), -1)

    def negative(self, form):
        for position, coefficient in form:
            if coefficient < 0 and position >= self.rank:
                yield position, moved(form, self.beta(position - self.rank), 1)

    def lowering(self, form):
        prefix = [0] * self.rank
        maximum = [0] * self.rank
        first = [None] * self.rank
        for position, coefficient in form:
            color = position % self.rank
            prefix[color] += coefficient
            if prefix[color] > maximum[color]:
                maximum[color] = prefix[color]
                first[color] = position
        for position in first:
            if position is not None:
                yield position, moved(form, self.beta(position), -1)


def explore(model, seed, mode, limit, horizon=None):
    """Horizon restricts expansion by lowering height, with no coordinate truncation."""
    move = model.lowering if mode == "monomial" else model.positive
    start = ((seed, 1),)
    seen = {start: (None, None, 0)}
    queue = deque([start])
    complete = True
    missed = None
    while queue:
        form = queue.popleft()
        height = seen[form][2]
        for position, target in move(form):
            if target in seen:
                continue
            if (horizon is not None and height >= horizon) or len(seen) >= limit:
                complete = False
                missed = missed or (form, position, target)
                if len(seen) >= limit:
                    return seen, complete, missed
                continue
            seen[target] = (form, position, height + 1)
            queue.append(target)
    return seen, complete, missed


def path(seen, form):
    steps = []
    while seen[form][0] is not None:
        form, position, _ = seen[form]
        steps.append(position)
    return steps[::-1]


def control():
    model = Model(MATRICES["B2"], (0, 1))
    e1, e2, e3, e4, e5, e6 = range(6)
    expected = [
        {((e1, 1),), ((e2, 1), (e3, -1)), ((e3, 1), (e4, -1)), ((e5, -1),)},
        {((e2, 1),), ((e3, 2), (e4, -1)), ((e3, 1), (e5, -1)),
         ((e4, 1), (e5, -2)), ((e6, -1),)},
    ]
    for seed, forms in enumerate(expected):
        seen, complete, _ = explore(model, seed, "positive", 100)
        monomials, mon_complete, _ = explore(model, seed, "monomial", 100)
        assert complete and mon_complete and seen.keys() == monomials.keys() == forms
        assert all(t in seen for f in seen for _, t in model.negative(f))
    print(json.dumps({"control": "B2", "sizes": list(map(len, expected)),
                      "forms": [sorted(forms) for forms in expected], "condition_21": True}))


def run_case(name, matrix, order, seed, limit, height):
    model = Model(matrix, order)
    start = perf_counter()
    positive, complete, _ = explore(model, seed, "positive", limit, height)
    escape = None
    negative_checks = 0
    for form, (_, _, depth) in positive.items():
        for position, target in model.negative(form):
            negative_checks += 1
            if target not in positive:
                # A nontrivial negative action decreases beta height by one.
                escape = {"path": path(positive, form), "form": form,
                          "negative_position": position, "target": target,
                          "source_height": depth}
                break
        if escape:
            break
    monomial = explore(model, seed, "monomial", limit, height)
    crystal, crystal_complete, _ = monomial
    return {"case": name, "matrix": matrix, "order": order, "seed": seed,
            "positive_size": len(positive), "positive_complete": complete,
            "crystal_size": len(crystal), "crystal_complete": crystal_complete,
            "same_observed_sets": positive.keys() == crystal.keys(),
            "negative_checks": negative_checks, "escape": escape,
            "reached_height": max(item[2] for item in positive.values()),
            "max_position": max(p for form in positive for p, _ in form),
            "positive_sha256": sha256(repr(sorted(positive)).encode()).hexdigest(),
            "seconds": round(perf_counter() - start, 6)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", choices=tuple(MATRICES))
    parser.add_argument("--limit", type=int, default=30000)
    parser.add_argument("--height", type=int)
    parser.add_argument("--first-orientation", action="store_true")
    args = parser.parse_args()
    control()
    for name in args.cases:
        matrix = MATRICES[name]
        for order in orders(matrix):
            for seed in range(len(matrix)):
                print(json.dumps(run_case(name, matrix, order, seed, args.limit, args.height)), flush=True)
            if args.first_orientation:
                break


if __name__ == "__main__":
    main()
