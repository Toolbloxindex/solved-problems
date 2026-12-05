"""Brute-force the abstract incident degree lists at a point in marked roots."""
from collections import Counter
from functools import cache
from itertools import product

from independent_roots import STAGE, POINTS, read_rosters


@cache
def possible_counts(a, y, f):
    # The a blocks of size five and the y marked quads are already fixed.
    other_marked = 8 - a - y - f
    assert min(a, y, f, other_marked) >= 0
    hits = 19 - 4 * a - 3 * y
    possible = set()
    for free in product(range(4), repeat=f):
        for marked in product(range(2), repeat=other_marked):
            if sum(free) + sum(marked) == hits:
                possible.add(free.count(3))
    return possible


def check(k, filename):
    counts = Counter()
    for anchors, roots in read_rosters(STAGE / filename, k).items():
        for root in roots:
            marked = {i for i, _, _ in root}
            for p in POINTS:
                a = sum(bool(b & p) for b in anchors)
                y = sum(bool(b & p) for _, x, z in root for b in (x, z))
                f = 8 - len(marked) - sum(bool(b & p) for i, b in enumerate(anchors)
                                         if i not in marked)
                counts[a, y, f] += 1
    for a, y, f in counts:
        low = max(0, 11 - 3 * a - 2 * y - f)
        high = min(f, (19 - 4 * a - 3 * y) // 3)
        assert possible_counts(a, y, f) == set(range(low, high + 1)), (a, y, f)
    print(f"k={k}: exhaustive incident-size check matched {len(counts)} types "
          f"across {sum(counts.values())} point occurrences")


if __name__ == "__main__":
    check(4, "four-strong.input")
    check(3, "three-packed.input")
