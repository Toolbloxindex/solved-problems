"""Exact small checks on the two link-state blocks and crossing witness."""
from collections import deque
import json
from pathlib import Path
import subprocess
import sys


def components(graph):
    unseen = set(range(len(graph)))
    while unseen:
        stack = [unseen.pop()]
        group = set(stack)
        while stack:
            for v in graph[stack.pop()]:
                if v in unseen:
                    unseen.remove(v)
                    stack.append(v)
                    group.add(v)
        yield group


def connect(graph, i, j):
    graph[i].append(j)
    graph[j].append(i)


def matching(word):
    if not word:
        return tuple((i, i + 4) for i in range(4)), 0
    graph = [[] for _ in range(4 * (len(word) + 1))]
    for level, g in enumerate(word):
        top = 4 * level
        for layer in (top, top + 4):
            connect(graph, layer + g, layer + g + 1)
        for i in range(4):
            if i not in (g, g + 1):
                connect(graph, top + i, top + i + 4)
    boundary = list(range(4)) + list(range(4 * len(word), len(graph)))
    pairs, loops = [], 0
    for group in components(graph):
        ends = tuple(i for i, v in enumerate(boundary) if v in group)
        if ends:
            assert len(ends) == 2
            pairs.append(ends)
        else:
            loops += 1
    return tuple(sorted(pairs)), loops


def basis_words():
    queue = deque([()])
    found = {}
    while queue:
        word = queue.popleft()
        pairs, loops = matching(word)
        if pairs in found:
            continue
        assert loops == 0
        found[pairs] = word
        queue.extend(word + (g,) for g in range(3))
    assert len(found) == 14
    return found


def closure_circles(diagram):
    graph = [[] for _ in range(8)]
    for i, j in diagram:
        connect(graph, i, j)
    for i in range(4):
        connect(graph, i, i + 4)
    return sum(1 for _ in components(graph))


def cup_action(word, cups, d, state):
    vector = [int(j == state) for j in range(4 - cups)]
    for g in reversed(word):
        if cups == 1:
            val = d * vector[g] + sum(vector[j] for j in range(3) if abs(j - g) == 1)
            vector = [val if j == g else 0 for j in range(3)]
        else:
            i = int(g == 1)
            val = d * vector[i] + vector[1 - i]
            vector = [val if j == i else 0 for j in range(2)]
    return tuple(vector)


def blocks(word, d):
    return tuple(tuple(cup_action(word, cups, d, state) for state in range(4 - cups))
                 for cups in (1, 2))


def verify_trace():
    basis = basis_words()
    assert max(map(len, basis.values())) <= 6
    for d in range(-5, 6):
        for pairs, word in basis.items():
            first, second = blocks(word, d)
            first_trace = sum(first[i][i] for i in range(3))
            second_trace = sum(second[i][i] for i in range(2))
            value = (d * d - 1) * first_trace + second_trace
            if not word:
                value += d**4 - 3 * d * d + 1
            assert value == d**closure_circles(pairs), (d, word)
        for i in range(3):
            assert blocks((i, i), d) == tuple(
                tuple(tuple(d * coefficient for coefficient in vector) for vector in matrix)
                for matrix in blocks((i,), d))
            for j in range(3):
                if abs(i - j) == 1:
                    assert blocks((i, j, i), d) == blocks((i,), d)
                if abs(i - j) == 2:
                    assert blocks((i, j), d) == blocks((j, i), d)
    print("Both cup-state blocks satisfy the TL relations and the weighted trace")
    print("matches closure on a 14-element spanning set by exact interpolation.")


def verify_witness(witness, programs):
    signed = witness["signed_word"]
    twisted = witness["positive_word"] + "abacba" * 4
    for program, a, p in programs:
        t = pow(a, -4, p)
        z = (pow(a, -2, p) - a * a) % p
        from_homfly = sum(
            c * pow(t, v, p) * pow(z, j, p) for v, j, c in witness["polynomial"]
        ) % p
        run = subprocess.run([program, "eval"], input=f"{signed}\n{twisted}\n",
                             text=True, capture_output=True, check=True)
        assert from_homfly != 1
        assert list(map(int, run.stdout.split())) == [from_homfly, from_homfly]
        print(f"{Path(program).name}, A={a}, p={p}: witness Jones value={from_homfly}")


if __name__ == "__main__":
    verify_trace()
    witness = json.loads(Path(sys.argv[1]).read_text())
    verify_witness(witness, [(sys.argv[2], 2, 1000000007),
                             (sys.argv[3], 3, 2147483647),
                             (sys.argv[4], 3, 2147483647)])
