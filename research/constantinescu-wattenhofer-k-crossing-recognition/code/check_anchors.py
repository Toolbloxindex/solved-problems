"""Independently verify the endpoint gadget using position bit masks."""

from itertools import combinations, permutations
from math import comb, factorial


def inspect(r):
    n = 2 * r + 5
    support_masks = [sum(1 << position for position in subset)
                     for subset in combinations(range(n - 2), r)]
    high_padding_mask = (1 << (n - 1)) - 1
    accepted = 0
    for order in permutations(range(n)):
        anchor_masks = [1 << i for i, row in enumerate(order) if row >= n - 2]
        pool_positions = [1 << i for i, row in enumerate(order) if row < n - 2]
        placed_masks = [
            sum(position_mask for j, position_mask in enumerate(pool_positions) if support >> j & 1)
            for support in support_masks
        ]
        for anchor in anchor_masks:
            for placed in placed_masks:
                word = placed | anchor
                switch_mask = (word ^ (word >> 1)) & high_padding_mask
                if switch_mask.bit_count() > 2 * r + 1:
                    break
            else:
                continue
            break
        else:
            assert {order[0], order[-1]} == {n - 2, n - 1}
            accepted += 1
    assert accepted == 2 * factorial(n - 2)
    print(f"r={r} n={n} guards={2 * comb(n - 2, r)} "
          f"orders={factorial(n)} accepted={accepted} false_accepts=0 false_rejects=0")


if __name__ == "__main__":
    for r in (1, 2):
        inspect(r)
