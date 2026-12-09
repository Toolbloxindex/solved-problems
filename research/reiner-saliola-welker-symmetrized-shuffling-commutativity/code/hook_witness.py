"""Replay the two local witnesses for the hook-operand theorem."""

from fractions import Fraction
from itertools import combinations
import json
from math import factorial, prod
from pathlib import Path

from reproduce import build
from shuffle import (
    alternating_block, apply, dot, factorial_multiplicity, matrix, pairs,
    partitions, project_scaled, wedge_project_scaled,
)


def falling(n, k):
    return prod(range(n-k+1, n+1))


def formula(shape):
    n = sum(shape)
    value = Fraction(0)
    for a, b in combinations((k for k in shape if k >= 2), 2):
        x, y = a-2, b-2
        sign_factor = x*y*(x+y)+2*(x*x+y*y+x*y+x+y)
        value -= Fraction(falling(a, 2)*falling(b, 2)*2*a*b*sign_factor, falling(a+b, 4))
    return value * Fraction(
        factorial(n)*factorial(n-5), prod(factorial(k) for k in shape)**2*factorial_multiplicity(shape)
    )


def main():
    records = []
    for n in range(4, 12):
        edge_list = pairs(n)
        d = project_scaled(n, [j-i for i, j in edge_list])
        p = wedge_project_scaled(n, [1]*len(edge_list))
        h = [int(e in ((0, 3), (1, 2)))-int(e in ((0, 2), (1, 3))) for e in edge_list]
        wedge_h = [
            (1 if i == 0 else -1)*(1 if j == 4 else -1) if i < 2 and j in (3, 4) else 0
            for i, j in edge_list
        ]
        for shape in partitions(n):
            if len(shape) < 2 or shape[1] < 2:
                continue
            symmetric = dot(h, apply(matrix(shape, build=build), d))
            assert symmetric > 0
            item = dict(n=n, shape=shape, symmetric_scaled_witness=symmetric)
            if shape[0] >= 3:
                wedge = dot(wedge_h, apply(alternating_block(n, matrix(shape, True, build)), p))
                assert Fraction(wedge, n) == formula(shape) < 0
                item['alternating_scaled_witness'] = wedge
            records.append(item)
    Path('data/hook-witnesses.json').write_text(json.dumps(records, indent=2)+'\n')
    print(len(records), sum('alternating_scaled_witness' in r for r in records))


if __name__ == '__main__':
    main()
