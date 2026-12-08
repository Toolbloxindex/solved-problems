"""Independent boundary checks for the Stage 11 written and finite arguments."""

from itertools import combinations, product
from random import Random


def independent_rank(rows, prime=103):
    basis = {}
    for row in rows:
        work = [value % prime for value in row]
        for column in range(len(work)):
            value = work[column]
            if not value:
                continue
            if column not in basis:
                basis[column] = [x * pow(value, -1, prime) % prime for x in work]
                break
            work = [(x - value * y) % prime for x, y in zip(work, basis[column])]
    return len(basis)


def shore_rank(edges, ports, order):
    pairs = list(combinations(ports, 2))
    host_degrees = [sum(v in edge for edge in edges) + (v in ports)
                    for v in range(order)]
    assert min(host_degrees) >= 3 and sum(d % 2 for d in host_degrees) == 3
    target = [(d - 1) // 2 for d in host_degrees]
    seeds = Random(11)
    rows = []
    for _ in range(240):
        use = seeds.sample(edges, sum(target) - 2)
        row = dict.fromkeys(pairs, 0)
        for directions in product((0, 1), repeat=len(use)):
            deficit = target[:]
            for edge, side in zip(use, directions):
                tail = edge[side]
                deficit[tail] -= 1
                if deficit[tail] < 0:
                    break
            else:
                pair = tuple(v for v, value in enumerate(deficit) if value)
                if pair in row and all(deficit[v] == 1 for v in pair):
                    row[pair] += (-1) ** sum(directions)
        rows.append(list(row.values()))
        if independent_rank(rows) >= 6:
            return len(rows)
    raise AssertionError((edges, ports))


def check_forest(arcs, vertices):
    size = len(arcs)
    scores = [0] * (1 << size)
    for mask in range(1 << size):
        balance = [0] * vertices
        for bit, (tail, head) in enumerate(arcs):
            if mask & (1 << bit):
                balance[tail] += 1
                balance[head] -= 1
        if not any(balance):
            scores[mask] = (-1) ** mask.bit_count()
    for bit in range(size):
        for mask in range(1 << size):
            if mask & (1 << bit):
                scores[mask] += scores[mask ^ (1 << bit)]
    full = (1 << size) - 1
    minimum = min(full.bit_count() - mask.bit_count()
                  for mask, score in enumerate(scores) if score)
    needed = set(combinations(range(vertices), 2))
    for removed in range(full + 1):
        if removed.bit_count() != minimum or not scores[full ^ removed]:
            continue
        labels = list(range(vertices))
        for bit, (tail, head) in enumerate(arcs):
            if removed & (1 << bit):
                old, new = labels[head], labels[tail]
                if old == new:
                    break
                labels = [new if label == old else label for label in labels]
        else:
            needed = {(u, v) for u, v in needed if labels[u] == labels[v]}
    assert not needed, (arcs, needed)
    return minimum


def check_joining():
    assert independent_rank([[1, 1, 0]] * 2) == 1
    assert independent_rank([[1, 1, 1, 1, 1, 1]] * 6) == 1
    assert independent_rank([[1, 1, 0], [1, 0, 0]]) == 2
    print("Modular rank regressions pass for repeated rows and a pivot created by reduction.")
    rng = Random(21)
    pairs = list(combinations(range(5), 2))
    four_sets = list(combinations(range(5), 4))
    for _ in range(256):
        a = dict(zip(pairs, (rng.choice((-9, -4, -1, 1, 3, 5)) for _ in pairs)))
        rows = []
        for four in four_sets:
            row = []
            for pair in pairs:
                if set(pair) <= set(four):
                    complement = tuple(v for v in four if v not in pair)
                    row.append(a[complement])
                else:
                    row.append(0)
            rows.append(row)
        assert any(sum(x * a[pair] for x, pair in zip(row, pairs)) for row in rows)
        assert independent_rank(rows) == 5
    print("Noncancellation and rank five checked on 256 mixed-magnitude vectors.")


def main():
    check_joining()
    edges = list(combinations(range(4), 2))
    tally = {}
    for choices in product((0, 1, 2), repeat=len(edges)):
        arcs = [edge if choice == 1 else edge[::-1]
                for edge, choice in zip(edges, choices) if choice]
        minimum = check_forest(arcs, 4)
        tally[minimum] = tally.get(minimum, 0) + 1
    print("Two-root deletion sizes over all oriented four-vertex graphs:", tally)
    rng = Random(30)
    for _ in range(64):
        arcs = [edge if rng.randrange(2) else edge[::-1]
                for edge in combinations(range(5), 2)]
        check_forest(arcs, 5)
    print("Two-root deletion checked on 64 sampled five-vertex tournaments.")

    sparse_eight = {(0, 7), (0, 6), (2, 6), (1, 3), (5, 7)}
    sparse_eight.update((v, v + 1) for v in range(7))
    examples = [
        (5, {(0, 1)}),
        (7, {(0, 1), (4, 5), (4, 6), (5, 6)}),
        (8, set(combinations(range(8), 2)) - sparse_eight),
    ]
    for order, missing in examples:
        edges = [edge for edge in combinations(range(order), 2) if edge not in missing]
        tried = shore_rank(edges, tuple(range(5)), order)
        print(f"Order {order}: rank >= 6 by direct orientation counts mod 103 "
              f"after {tried} retained sets.")


if __name__ == "__main__":
    main()
