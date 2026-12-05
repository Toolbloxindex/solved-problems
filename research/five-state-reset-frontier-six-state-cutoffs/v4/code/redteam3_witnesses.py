"""Check map identifiers and reset words using backwards preimages."""
from collections import deque
from pathlib import Path
import re

DATA = Path(__file__).resolve().parents[1] / "data"


def decode(identifier, n):
    if not 0 <= identifier < n**n or identifier == sum(i * n**i for i in range(n)):
        raise ValueError(f"invalid basic letter {identifier}")
    return tuple(identifier // n**i % n for i in range(n))


def backward_threshold(n, maps):
    full = (1 << n) - 1
    preimages = set()
    for letter in maps:
        fibers = [0] * n
        for source, target in enumerate(letter):
            fibers[target] |= 1 << source
        preimages.add(tuple(fibers))

    initial = tuple(1 << i for i in range(n))
    seen = set(initial)
    queue = deque((target, 0) for target in initial)
    while queue:
        target, distance = queue.popleft()
        points = tuple(i for i in range(n) if target & (1 << i))
        for fibers in preimages:
            # Fibers of separate points are disjoint.
            prev = sum(fibers[i] for i in points)
            if prev == full:
                return distance + 1
            if prev and prev not in seen:
                seen.add(prev)
                queue.append((prev, distance + 1))
    return None


def author_witnesses():
    for path in sorted((DATA / "stage3").glob("*.ids")):
        n, threshold, size = map(int, re.fullmatch(r"n(\d)-t(\d)-k(\d+)", path.stem).groups())
        ids = tuple(map(int, path.read_text().split()))
        word = tuple(map(int, path.with_suffix(".word").read_text().split()))
        assert len(ids) == len(set(ids)) == size
        letters = {i: decode(i, n) for i in ids}
        support = set(word)
        points = set(range(n))
        for i in word:
            points = {letters[i][p] for p in points}
        assert len(points) == 1 and len(word) == threshold
        assert backward_threshold(n, letters.values()) == threshold
        assert backward_threshold(n, (letters[i] for i in support)) == threshold
        print(f"{path.stem}: backward threshold {threshold}, shortest-word support {len(support)}")


def independent_controls():
    n = 6
    constant = (0,) * n
    square_constant = (0, 0, 1, 1, 1, 1)
    permutation = (1, 2, 3, 4, 5, 0)
    assert backward_threshold(n, [constant, permutation]) == 1
    assert backward_threshold(n, [square_constant]) == 2
    assert backward_threshold(n, [permutation]) is None
    print("constant, constant square, and permutation-only controls passed")

    log = (DATA / "redteam-3" / "distances.txt").read_text()
    pending = None
    for line in log.splitlines():
        if line.startswith("survivor threshold="):
            threshold, ids = line.removeprefix("survivor threshold=").split(" ids ")
            pending = int(threshold), tuple(map(int, ids.split()))
        if line.startswith("SURVIVOR n="):
            assert pending is not None
            threshold, ids = pending
            n = int(line.split()[1].split("=")[1])
            cutoff = int(line.split()[3].split("=")[1])
            assert len(ids) >= cutoff and len(set(ids)) == len(ids)
            assert backward_threshold(n, (decode(i, n) for i in ids)) == threshold
            print(f"independent search witness n={n}, size={len(ids)}, threshold={threshold}")
            pending = None


if __name__ == "__main__":
    author_witnesses()
    independent_controls()
