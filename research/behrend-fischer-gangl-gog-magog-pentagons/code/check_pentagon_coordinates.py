#!/usr/bin/env python3
"""Replay the reflected Gog corner and the Magog lattice path count."""

import csv
from collections import defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
rows = run_path(str(HERE / 'row_dp.py'))
next_rows = rows['next_rows']
cutoff = run_path(str(HERE / 'check_pentagon_residues.py'))['cutoff']
determinant = run_path(str(HERE / 'check_pentagon_residues.py'))['determinant']
gangl = run_path(str(HERE / 'check_formulas.py'))['gangl']


def terminal_gog(n, k, cut):
    states = {tuple(range(1, k + 1)): 1}
    for i in range(2, n + 1):
        width = min(k, n - i + 1)
        last_cap = min(n, i + width - 1)
        if i + width == n + 1 and width <= cut:
            last_cap = n - cut + width - 1
        current = defaultdict(int)
        for previous, multiplicity in states.items():
            ceilings = previous[1:width + 1]
            if len(ceilings) == width:
                ceilings = (*ceilings[:-1], min(ceilings[-1], last_cap))
            else:
                ceilings = (*ceilings, last_cap)
            for row in next_rows(previous[:width], ceilings, 1):
                current[row] += multiplicity
        states = current
    return sum(states.values())


def binomial(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def path_magog(n, k, cut):
    heights = tuple(range(n, 1 - k, -1))
    sources = tuple((i + f, 2 - i) for i, f in enumerate(cutoff(k, cut), 1))
    single_paths = [
        [binomial(n + height - u - v, height - v)
         - binomial(n + height - u - v, height - u - 1)
         for height in heights]
        for u, v in sources
    ]
    return sum(
        determinant([[row[j] for j in indices] for row in single_paths])
        for indices in combinations(range(len(heights)), k)
    )


def main():
    with (HERE.parent / 'data' / 'row-dp.tsv').open() as source:
        next(source)
        next(source)
        census = list(csv.DictReader(source, delimiter='\t'))
    print('n\tk\tl\tpath_magog\treflected_gog\treference')
    for entry in census:
        n, r, cut = (int(entry[key]) for key in ('n', 'r', 'l'))
        k = r + 2 - n
        expected = int(entry['magog'])
        magog = path_magog(n, k, cut)
        gog = terminal_gog(n, k, cut)
        if magog != expected or gog != int(entry['gog']):
            raise ArithmeticError((n, k, cut, magog, gog, expected))
        print(n, k, cut, magog, gog, 'row transfer', sep='\t')
    for n, k, cut in ((3, 1, 1), (10, 5, 4), (13, 6, 6), (15, 7, 7)):
        expected = gangl(n, cut, n + k - 2, 1)
        magog = path_magog(n, k, cut)
        gog = terminal_gog(n, k, cut)
        if magog != expected or gog != expected:
            raise ArithmeticError((n, k, cut, magog, gog, expected))
        print(n, k, cut, magog, gog, 'Gangl Pfaffian', sep='\t')


if __name__ == '__main__':
    main()
