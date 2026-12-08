"""Produce explicitly DAG-checked Mykkeltveit seeds for the tested orders."""

import math
import sys


def rotations(word, k):
    mask = (1 << k) - 1
    while True:
        yield word
        word = ((word << 1) & mask) | (word >> (k - 1))


def necklaces(k):
    remaining = set(range(1 << k))
    while remaining:
        first = min(remaining)
        orbit = []
        for word in rotations(first, k):
            if word not in remaining:
                break
            orbit.append(word)
            remaining.remove(word)
        yield orbit


def is_dag(k, selected):
    live = set(range(1 << k)) - set(selected)
    indegree = {u: 0 for u in live}

    def successors(u):
        base = (u << 1) & ((1 << k) - 1)
        return (v for v in (base, base + 1) if v in live)

    for u in live:
        for v in successors(u):
            indegree[v] += 1
    queue = [u for u in live if indegree[u] == 0]
    for u in queue:
        for v in successors(u):
            indegree[v] -= 1
            if indegree[v] == 0:
                queue.append(v)
    return len(queue) == len(live)


def order8_signs(word):
    # Coefficients a,b of a + b*sqrt(2) in twice the embedding.
    cosines = [(0, 1), (0, 0), (0, -1), (-2, 0),
               (0, -1), (0, 0), (0, 1), (2, 0)]
    sines = [(0, 1), (2, 0), (0, 1), (0, 0),
             (0, -1), (-2, 0), (0, -1), (0, 0)]
    bits = tuple(map(int, f"{word:08b}"))

    def sign(values):
        a = sum(bit * pair[0] for bit, pair in zip(bits, values))
        b = sum(bit * pair[1] for bit, pair in zip(bits, values))
        if a >= 0 and b >= 0:
            return int(bool(a or b))
        if a <= 0 and b <= 0:
            return -1
        return 1 if (a * a > 2 * b * b) == (a > 0) else -1

    return sign(cosines), sign(sines)


def mykkeltveit(k):
    def embedding(word):
        return sum(
            complex(math.cos(angle), math.sin(angle))
            for i, bit in enumerate(f"{word:0{k}b}", 1)
            if bit == "1"
            for angle in [2 * math.pi * i / k]
        )

    def approximate_sign(value):
        return int(value > 1e-8) - int(value < -1e-8)

    def approximate_signs(word):
        value = embedding(word)
        return approximate_sign(value.real), approximate_sign(value.imag)

    signs = [
        order8_signs(word) if k == 8 else approximate_signs(word)
        for word in range(1 << k)
    ]
    result = []
    for orbit in necklaces(k):
        first = orbit[0]
        if signs[first] == (0, 0):
            result.append(first)
            continue
        candidates = [
            orbit[i]
            for i, (real, imag) in enumerate(signs[word] for word in orbit)
            if (real < 0 and imag == 0)
            or (imag < 0 and signs[orbit[(i + 1) % len(orbit)]][1] > 0)
        ]
        assert len(candidates) == 1
        result.extend(candidates)
    assert is_dag(k, result)
    return sorted(result)


if __name__ == "__main__":
    print(*mykkeltveit(int(sys.argv[1])))
