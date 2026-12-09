"""Audit the D4 characteristic-three dimensions and the Lie-type order bounds."""
from itertools import permutations, product
from json import dumps
from math import prod
from pathlib import Path
import re
import sys


def d4_dimensions(html):
    rows = re.findall(r"<tr><td>(\d+)</td><td>\[\s*([0-2]),\s*([0-2]),\s*([0-2]),\s*([0-2])\s*\]"
                      r"</td><td>3</td></tr>", html)
    assert len(rows) == 30
    dimensions = {}
    for degree, a, b, c, d in rows:
        degree, a, b, c, d = map(int, (degree, a, b, c, d))
        # The outer nodes in Lübeck's diagram are 1, 2 and 4.
        for x, y, z in set(permutations((a, b, d))):
            weight = (x, y, c, z)
            assert weight not in dimensions
            dimensions[weight] = degree
    assert set(dimensions) == set(product(range(3), repeat=4))
    return dimensions


def check_bounds():
    checks = 0
    for q in (3, 5, 7, 9, 11, 25, 27, 49):
        for rank in range(3, 21):
            nroots = rank**2
            bc_order = prod(q**(2*i)-1 for i in range(1, rank+1))
            for d in (2**rank, 2*rank):
                assert d**2 <= q**(nroots-rank) and bc_order < q**(nroots+rank)
                checks += 1
            if rank >= 4:
                nroots = rank*(rank-1)
                for sign in (-1, 1):
                    orth_order = (q**rank+sign)*prod(q**(2*i)-1 for i in range(1, rank))
                    assert 4**(rank-1) <= q**(nroots-rank) and orth_order < q**(nroots+rank)
                    checks += 1
        for sign in (-1, 1):
            order_a4 = prod(q**i-sign**i for i in range(2, 6))
            assert 100 <= q**6 and order_a4 < q**14
            checks += 1
    return checks


def main():
    dimensions = d4_dimensions(Path(sys.argv[1]).read_text())
    # Choose the diagram involution switching nodes 1 and 2. At the unique
    # nonidentity fixed central point, weights 1 and 2 are -1 and weight 4 is +1.
    faithful = sorted((weight, deg) for weight, deg in dimensions.items()
                      if (weight[0]+weight[1]) % 2)
    assert len(faithful) == 36
    target = (3**4+1)*prod(3**(2*i)-1 for i in range(1, 4))//2
    witness = dimensions[1, 2, 2, 2]
    assert witness == 196344
    assert witness*8 >= 3**12
    assert witness**2 > target
    print(dumps(dict(
        group="Spin8^-(3)", faithful_characters=len(faithful), target=target,
        faithful_square_sum=sum(d*d for _, d in faithful),
        witness_weight=[1, 2, 2, 2], witness_degree=witness,
        order_bound_grid_checks=check_bounds(), faithful_weights_and_degrees=faithful,
    ), indent=2))


if __name__ == "__main__":
    main()
