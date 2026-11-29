"""Literal-move checker for the finite data in PROOF.md. Standard library only."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement


SEED = (1, 6, 8)
BOUND = (31, 79)
WIDTH = 8


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def options(position):
    counts = Counter(position)
    for a, b in combinations_with_replacement(sorted(counts), 2):
        if a == b and counts[a] < 2:
            continue
        child = counts.copy()
        child[b] -= 1
        if a < b:
            child[b - a] += 1
        yield tuple(sorted(child.elements()))


@cache
def loses(position):
    return all(not loses(child) for child in options(position))


def main():
    roots = [s for size in range(1, 4) for s in combinations(SEED, size)]
    descendants = set(roots)
    frontier = set(roots)
    while frontier:
        children = {t for s in frontier for t in options(s)}
        frontier = children - descendants
        descendants.update(frontier)
    require(len(descendants) == 49, "incorrect descendant count")
    require(max(max(s) for s in descendants) == WIDTH, "incorrect window width")
    require(all(loses(s) for s in roots), "seed contains a first-player win")

    def extend(s, x):
        return loses(tuple(sorted((*s, x))))

    left, right = BOUND
    for s in sorted(descendants):
        for j in range(WIDTH):
            require(extend(s, left - j) == extend(s, right - j),
                    f"unequal windows at {s}, offset {j}")
    for x in range(1, right + 1):
        if x not in SEED:
            require(any(not extend(s, x) for s in roots),
                    f"extension at {x}")

    pairs = [(1,), (6,), (8,), (6, 8)]
    remaining = [x for x in range(left + 1, right + 1)
                 if all(extend(s, x) for s in pairs)]
    require(remaining == [32, 48], "incorrect tail summary")
    print("49 closed states; 48-step repeat after row 31; no allowed extension")
    print("PASS")


if __name__ == "__main__":
    main()
