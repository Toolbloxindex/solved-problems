"""Finite certificate for the Borodin-Kostochka inequality from degree 279, using exact integer and rational arithmetic."""

import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import D, q, Q, fac, occupancy
from large import check_large
from local import check_small
from leftovers import check_leftovers, insertion_comparison

if sys.argv[1:] == ["boundary"]:
    from leftovers import match
    from local import mix
    from lll import rate, price

    assert D == 278
    bottom, d = min((match(i, i <= 275) * price(0, 0, i), i) for i in range(9, 278))
    assert bottom > rate
    pointed = mix(occupancy(), True)
    assert Q(pointed, 10**6) * price(183, 2) > rate
    print(
        "Fixed estimates below 279, minimum sparse load floor through 277",
        int(10**6 * bottom),
        "at",
        d,
        "pointed ceiling at 278",
        pointed,
    )
    raise SystemExit(0)

assert not sys.argv[1:] and D == 279 and 2 * 147 - D - 1 >= 10 and 2 * 146 - q >= 10
assert D**2 - 26 * D + 25 > 0 and 26**2 - 26 * 26 + 25 > 0
eta = Q(D**4 * 146 * fac[q], fac[q - 145] * q**145)
C = occupancy()
insertion_comparison()
check_leftovers()
check_small(C, eta)
check_large(C, eta)
print("PASS at D", D)
