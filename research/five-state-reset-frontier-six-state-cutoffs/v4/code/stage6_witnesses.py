#!/usr/bin/env python3
"""Replay the pair-distance optima with direct tuple BFS (big-endian IDs)."""
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path


STATES = tuple(range(6))
DATA = Path(__file__).resolve().parents[1] / "data" / "stage6"


def decode(number):
    image = []
    for _ in STATES:
        number, digit = divmod(number, len(STATES))
        image.append(digit)
    assert number == 0
    return tuple(reversed(image))


def witness(name, size):
    ids = list(map(int, (DATA / f"pairs-exact-{name}.ids").read_text().split()))
    assert len(set(ids)) == len(ids) == size
    maps = {number: decode(number) for number in ids}
    assert STATES not in maps.values()
    return maps


def shortest_word(start, alphabet):
    visited = {start}
    queue = deque([(start, ())])
    while queue:
        subset, word = queue.popleft()
        if len(subset) == 1:
            return word
        for number, image in alphabet.items():
            child = tuple(sorted({image[x] for x in subset}))
            if child not in visited:
                visited.add(child)
                queue.append((child, (*word, number)))
    return None


def replay():
    sync = witness("sync", 2519)
    x = set(range(4))
    expected = set()
    for image in product(STATES, repeat=6):
        fixes_center = image[5] == 5 and image[0] in x and 5 not in image[:5]
        moves_center = image[5] in x and image[:4] == (5, 5, 5, 5) and image[4] != image[5]
        if image != STATES and (fixes_center or moves_center):
            expected.add(image)
    assert expected == set(sync.values())
    pairs = {pair: shortest_word(pair, sync) for pair in combinations(STATES, 2)}
    assert all(word is not None for word in pairs.values())
    assert max(map(len, pairs.values())) == 4
    assert len(pairs[(0, 5)]) == 4
    whole_word = shortest_word(STATES, sync)
    assert whole_word is not None
    print(f"sync size={len(sync)} pair distance histogram={dict(sorted(Counter(map(len, pairs.values())).items()))}")
    print(f"pair (0,5) shortest word {pairs[(0, 5)]}; full-state shortest word {whole_word}")

    nonsync = witness("all", 3129)
    star_center = next(
        center for center in STATES
        if all(all((image[center] == center) != (image[leaf] == center)
                   for leaf in STATES if leaf != center) for image in nonsync.values())
    )
    assert len(nonsync) == 5**5 + 5 - 1
    assert shortest_word(STATES, nonsync) is None
    print(f"nonsync size={len(nonsync)} complete star endomorphism alphabet, center={star_center}")


if __name__ == "__main__":
    replay()
