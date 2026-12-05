#!/usr/bin/env python3
"""Check the distinguished-state construction with tuple BFS, independently of the search."""

from collections import Counter, deque
from math import comb, factorial
from pathlib import Path


def decode(number, n):
    return tuple(number // n**i % n for i in range(n))


def shortest(n, maps):
    start = tuple(range(n))
    queue = deque([start])
    previous = {start: None}
    while queue:
        source = queue.popleft()
        for number, action in maps.items():
            target = tuple(sorted({action[i] for i in source}))
            if target in previous:
                continue
            previous[target] = source, number
            if len(target) == 1:
                word = []
                while previous[target] is not None:
                    target, letter = previous[target]
                    word.append(letter)
                return tuple(reversed(word))
            queue.append(target)
    return None


def family(n, z):
    identity = tuple(range(n))
    output = {}
    for number in range(n**n):
        action = decode(number, n)
        rank = len(set(action))
        if rank == n and action != identity:
            output[number] = action
        elif rank == n - 1:
            repeated = next(value for value, count in Counter(action).items() if count == 2)
            if action[z] != repeated and z in (action[z], repeated):
                output[number] = action
    return output


def verify(n, z):
    full = family(n, z)
    count = factorial(n) - 1 + comb(n - 1, 2) * (n - 1) * 2 * factorial(n - 2)
    assert len(full) == count
    binary = {}
    ordinary = [i for i in range(n) if i != z]
    decrement = dict(zip(ordinary, ordinary[:1] + ordinary[:-1], strict=True))
    decrement[z] = z
    swap = dict(enumerate(range(n)))
    swap[z], swap[ordinary[1]] = ordinary[1], z
    for action in (decrement, swap):
        number = sum(action[i] * n**i for i in range(n))
        binary[number] = tuple(action[i] for i in range(n))
    assert binary.items() <= full.items()
    word, binary_word = shortest(n, full), shortest(n, binary)
    assert len(word) == len(binary_word) == n
    print(f"n={n} size={count} reset_threshold={n} alphabet_word={word} binary_word={binary_word}")
    return full


def main():
    for n in range(3, 6):
        verify(n, n - 1)
    six = verify(6, 2)
    path = Path(__file__).resolve().parents[1] / "data/stage5/n6-t6-k3119.ids"
    ids = list(map(int, path.read_text().split()))
    assert len(ids) == len(set(ids)) and set(ids) == six.keys()
    print(f"archived witness: {len(ids)} distinct maps; matches the z=2 construction")


if __name__ == "__main__":
    main()
