"""Independent integer two-strand bracket computation from Figure 2 left."""

from collections import Counter
from itertools import product
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from boundary import HORIZONTAL, THROUGH, WIRES, components

ONE = {0: 1}
LOOP = {2: -1, -2: -1}


def add(*polynomials):
    out = Counter()
    for p in polynomials:
        out.update(p)
    return {i: x for i, x in out.items() if x}


def mul(*polynomials):
    terms = ONE
    for p in polynomials:
        product_terms = Counter()
        for i, x in terms.items():
            for j, y in p.items():
                product_terms[i+j] += x*y
        terms = {j: c for j, c in product_terms.items() if c}
    return terms


def twist(signed_length):
    sign = 1 if signed_length > 0 else -1
    a, b = {sign: 1}, {-sign: 1}
    through, turnback = ONE, {}
    for _ in range(abs(signed_length)):
        turnback = add(mul(through, b), mul(turnback, a), mul(turnback, b, LOOP))
        through = mul(through, a)
    return through, turnback


def bracket(s):
    local = [twist(size) for size in (6, -5, -6, 5, -2*s)]
    out = {}
    for pattern in product((0, 1), repeat=5):
        joins = tuple((4 * box + p, 4 * box + q) for box, turnback in enumerate(pattern)
                      for p, q in (HORIZONTAL if turnback else THROUGH))
        circles = len(components(WIRES + joins))
        out = add(out, mul(*(local[box][term] for box, term in enumerate(pattern)), *([LOOP] * circles)))
    return out


def interval(poly):
    return (min(poly), max(poly))


def main():
    first, second = bracket(1), bracket(2)
    through_num = add(second, mul({6: -1}, first))
    turnback_num = add(mul({-2: 1}, first), mul({0: -1}, second))
    assert interval(through_num) == (-46, 46)
    assert interval(turnback_num) == (-38, 54)
    print('two bracket numerator intervals:', interval(through_num), interval(turnback_num))
    for s in range(1, 7):
        direct = bracket(s)
        two_channel = add(mul({-2 * (s-1): 1}, through_num), mul({6 * (s-1): 1}, turnback_num))
        assert two_channel == mul({-2: 1, 6: -1}, direct)
        low, high = interval(direct)
        assert high - low == 4*(2*s + 20) + 4
        print(f's={s}: bracket endpoints {low}, {high}; Jones breadth {(high-low-4)//4}')


if __name__ == '__main__':
    main()
