"""A lower bound on a sum of worst individual boundary influences."""
from fractions import Fraction
from functools import lru_cache


def check(n):
    steps = (1, -1, 100, -100)
    box = frozenset(a+100*b for a in range(n) for b in range(n))
    mid = (n-1)//2
    root = 101*mid
    boundary = {z+d for z in box for d in steps}-box
    neighbors = {}
    for z in boundary:
        interior = {z+d for d in steps} & box
        assert len(interior) == 1
        neighbors[z] = next(iter(interior))

    @lru_cache(None)
    def partition(vertices):
        if not vertices:
            return 1
        x = min(vertices)
        rest = vertices-{x}
        deleted = rest & {x+d for d in steps}
        return 4*partition(rest)+11*4**len(deleted)*partition(rest-deleted)

    @lru_cache(None)
    def probability(deleted):
        vertices = box-deleted
        return 1-Fraction(4*partition(vertices-{root}), partition(vertices))

    worst = dict.fromkeys(boundary, Fraction(0))
    ordered = sorted(boundary)
    for z in ordered:
        # The flipped site starts vacant. Its neighbors must stay vacant.
        candidates = boundary-{z}-{z+d for d in steps}
        masks = {frozenset()}
        for u in sorted(candidates):
            masks.update([mask | {u} for mask in masks
                          if all(u+d not in mask for d in steps)])
        for mask in masks:
            deleted = frozenset(neighbors[u] for u in mask)
            change = abs(probability(deleted)-probability(deleted | {neighbors[z]}))
            worst[z] = max(worst[z], change)
    total = sum(worst.values())
    probability.cache_clear()
    print("Side", n, "sum in thousandths, rounded down", 1000*total//1)
    assert total > 2
    partition.cache_clear()


if __name__ == "__main__":
    check(4)
    check(5)
