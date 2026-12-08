"""Replay the finite base of the all-orders one-hole diameter proof."""
from collections import deque
from itertools import permutations
from math import factorial


def arc(source, target):
    return target == source + 1 or target <= source - 2


def swap(state, i, j):
    child = list(state)
    child[i], child[j] = child[j], child[i]
    return tuple(child)


def canonical(n, hole):
    # Tuple indices and this argument use zero-based vertices.
    return tuple(range(1, hole + 1)) + (0,) + tuple(range(hole + 1, n))


def forward(n, hole):
    start = canonical(n, hole)
    distance = {start: 0}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        target = state.index(0)
        for source in range(n):
            if arc(source, target):
                child = swap(state, source, target)
                if child not in distance:
                    distance[child] = distance[state] + 1
                    queue.append(child)
    return distance


def backward(n, final_hole):
    # Build complete backward layers by scanning all source states. This
    # computes distance to a fixed target, rather than from a fixed source.
    states = set(permutations(range(n)))
    target = canonical(n, final_hole)
    layer = {target}
    remaining = states - layer
    distance = {target: 0}
    depth = 0
    while remaining and layer:
        depth += 1
        next_layer = set()
        for state in remaining:
            hole = state.index(0)
            if any(
                arc(source, hole) and swap(state, source, hole) in layer
                for source in range(n)
            ):
                next_layer.add(state)
        distance.update(dict.fromkeys(next_layer, depth))
        remaining -= next_layer
        layer = next_layer
    return distance


def hole_maximum(distance, hole):
    return max(value for state, value in distance.items() if state[hole] == 0)


if __name__ == "__main__":
    for n in range(3, 7):
        forward_tables = [forward(n, hole) for hole in range(n)]
        assert all(len(table) == factorial(n) for table in forward_tables)
        matrix = [
            [hole_maximum(table, final_hole) for final_hole in range(n)]
            for table in forward_tables
        ]
        for final_hole in range(n):
            backward_table = backward(n, final_hole)
            assert len(backward_table) == factorial(n)
            assert [hole_maximum(backward_table, hole) for hole in range(n)] == [
                row[final_hole] for row in matrix
            ]

        if n < 6:
            diameter = max(map(max, matrix))
            assert diameter == {3: 5, 4: 10, 5: 16}[n]
            print(f"n={n} one-hole diameter {diameter}")
        else:
            column = [row[-1] for row in matrix]
            assert column == [13, 14, 15, 16, 17, 18]
            print(f"n=6 maximum distances to final hole 6: {column}")
    print("Forward and backward maximum-distance matrices agree at n=3..6.")
