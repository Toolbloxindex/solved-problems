#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent image-span and meet-in-the-middle replay of the four-chart placements."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
TARGET = (10, 10, 10, 10, 10, 1, 2, 2)


def modv(xs):
    return tuple(x % 5 for x in xs)


def span(matrix):
    seen = {(0,) * 10}
    for row in matrix:
        if row not in seen:
            seen = {modv(a + c*b for a,b in zip(x,row)) for x,c in product(seen,range(5))}
    return seen


@cache
def options(mult, word):
    seen = set()
    for offsets in combinations_with_replacement(range(5), mult):
        endpoints = Counter((offset + x) % 5 for x,offset in product(word,offsets))
        abs_bins = Counter(min((b-a) % 5, (a-b) % 5) for a,b in combinations(offsets,2))
        state = tuple(endpoints[i] for i in range(5)) + tuple(abs_bins[i] for i in range(3))
        if all(a <= b for a,b in zip(state,TARGET)):
            seen.add(state)
    return tuple(sorted(seen))


def add_choices(domains):
    have = {(0,) * 8}
    for choices in domains:
        cand = {tuple(x + y for x,y in zip(a,b)) for a,b in product(have,choices)}
        have = {c for c in cand if all(x <= y for x,y in zip(c,TARGET))}
    return have


@cache
def local(sig):
    domains = sorted((options(n,w) for n,w in sig),key=len,reverse=True)
    left = add_choices(domains[::2])
    right = add_choices(domains[1::2])
    return any(tuple(t - x for t,x in zip(TARGET,a)) in right for a in left)


def row_cover(mixed, index, coefficients, slope):
    words = []
    for n, a, b in zip(mixed, coefficients, slope):
        if n:
            word = tuple(sorted(((index - b)*r - a*r**3) % 5 for r in range(5)))
            words.append((n,word))
    return local(tuple(sorted(words)))


def run():
    output = set()
    matrix_path = ROOT / 'data/stage13/all-0.txt'
    for number,line in enumerate(matrix_path.read_text().splitlines(),1):
        matching, key, *flat = line.split()
        assert matching == '0'
        mixed = tuple(tuple(map(int,key[i:i+10])) for i in range(0,40,10))
        b = tuple(modv(int(x)-2*(i==j) for j,x in enumerate(flat[10*i:10*i+10]))
                  for i in range(10))
        image = span(b)
        assert len(image) <= 5**4
        zeros = (0,) * 10
        for support in combinations(range(10),4):
            others = tuple(j for j in range(10) if j not in support)
            for values in permutations(range(1,5)):
                coeff = list(zeros)
                for j,v in zip(support,values):
                    coeff[j] = v
                if any(sum(row[j]*v for j,v in zip(support,values)) % 5 for row in b):
                    continue
                support_order = tuple(coeff.index(a) for a in range(1,5))
                vm = modv(sum(row[j]*v for j,v in zip(support,values)) for row in mixed)
                for indices in ((1,2,4,3),(1,3,4,2)):
                    for d in range(5):
                        rd = indices.index(d) if d else None
                        if any(v and i != d for i,v in zip(indices,vm)):
                            continue
                        if modv(coeff[j] - sum(mixed[u][j]*(i-d) for u,i in enumerate(indices))
                                for j in range(10)) not in image:
                            continue
                        for pair in combinations(others,2):
                            x,y = pair
                            if any((row[x]+row[y]+(mixed[rd][j] if d else 0)) % 5
                                   for j,row in enumerate(b)):
                                continue
                            own = mixed[rd][x]+mixed[rd][y] if d else 0
                            if own % 5:
                                continue
                            for p in permutations(j for j in others if j not in pair):
                                slope = [d] * 10
                                for j,k in zip(p,(x for x in range(5) if x != d)):
                                    slope[j] = k
                                if all(row_cover(row,i,coeff,slope) for row,i in zip(mixed,indices)):
                                    output.add((number, indices, d, support_order, pair, p, own))
    return output


def main():
    entries = [tuple(tuple(x) if isinstance(x,list) else x for x in json.loads(line))
               for line in (ROOT / 'data/stage15/cases.jsonl').read_text().splitlines()]
    actual = run()
    assert len(entries) == len(set(entries)) and set(entries) == actual
    print(f'{len(actual)} indexed assignments, {len({x[0] for x in actual})} matrices; exact set equality')
    print('doubled slope and columns:', dict(Counter((a[2],a[4]) for a in actual)))


if __name__ == '__main__':
    main()
