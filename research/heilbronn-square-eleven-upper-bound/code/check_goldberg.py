#!/usr/bin/env python3
"""Appendix B, Table 14 of arXiv:2603.11107v3; 0-based triples."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

p = [tuple(map(F, line.split(','))) for line in
     (Path(__file__).resolve().parents[1] / 'data/goldberg11.csv').read_text().splitlines()]
if len(p) != 11 or len(set(p)) != 11 or not all(0 <= t <= 1 for q in p for t in q):
    raise ValueError('not eleven distinct points in the square')
print('i,j,k,signed_double_area,area')
bins = Counter()
for i, j, k in combinations(range(11), 3):
    (x, y), (u, v), (s, t) = p[i], p[j], p[k]
    d = (u-x)*(t-y) - (s-x)*(v-y)
    a = abs(d)/2
    bins[a] += 1
    print(f'{i},{j},{k},{d},{a}')
if sum(bins.values()) != 165 or min(bins) != F(1, 27) or bins[min(bins)] != 28:
    raise ValueError('incorrect spectrum')
