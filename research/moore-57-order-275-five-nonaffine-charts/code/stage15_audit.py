#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Join leaf modes to the indexed placements and check the doubled columns."""
from collections import Counter
from itertools import product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data/stage15'
SQUARES = {1, 3, 4, 5, 9}


def load_jsonl(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def square_rule():
    for e,sgn,u in product((2,3,4),(1,-1),range(11)):
        endpoints = [(q*u+sgn*pow(q,1-e,11)) % 11 for q in SQUARES]
        if 0 not in endpoints:
            count = sum(x in SQUARES for x in endpoints)
            assert count == ((5 if sgn == 1 else 0) if u == 0 else (2 if sgn == 1 else 3))


def load_matrices():
    matrices = {}
    path = ROOT / 'data/stage13/all-0.txt'
    for n,line in enumerate(path.read_text().splitlines(),1):
        matching, key, *flat = line.split()
        assert matching == '0'
        mixed = [list(map(int,key[i:i+10])) for i in range(0,40,10)]
        moving = [list(map(int,flat[i:i+10])) for i in range(0,100,10)]
        matrices[n] = mixed,moving
    return matrices


def mark_check(number, pair, mixed, moving):
    for j in pair:
        assert all(row[j] == 0 for row in mixed)
        assert moving[j][j] == 2 and moving[j][1-j] == 10
        assert all(x == 5 for k,x in enumerate(moving[j]) if k not in pair)
    eligible = [{j for j in range(10) if moving[j][j] == 2 and mixed[i][j] == mixed[i+2][j] == 0}
                for i in (0,1)]
    assert all(set(pair) <= e for e in eligible)
    pairs = [(a,b) for a,b in product(*eligible) if a != b]
    assert pairs and all(a in pair or b in pair for a,b in pairs)
    return any((a in pair) != (b in pair) for a,b in pairs)


def leaf_data():
    seen = {}
    for entry in load_jsonl(DATA / 'leaf-replay.jsonl'):
        mu = entry['mu']
        cubic = tuple(tuple(a) for a in entry['cubic'])
        singles = [[tuple(x) for x,n in opts] for opts in entry['singletons']]
        anchor = tuple(min({x[0] for x in opts}) for opts in singles)
        assert all(x[0] == k and x[1] == 0 and sum(b != 0 for b in x[2:]) == 1
                   for k,opts in zip(anchor,singles) for x in opts)
        if len(set(cubic)) == 1:
            e = cubic[0][0]
            assert e in (2,3,4) and cubic[0] == (e,1,0) and not any(anchor)
            key = mu, e
        else:
            assert cubic == ((2,1,0),(2,10,10),(2,10,10),(2,1,0))
            assert anchor == (0,10,10,0)
            key = mu, 'asymmetric'
        assert key not in seen
        seen[key] = tuple(x[2] for x in cubic), anchor
    assert len(seen) == 16
    return seen


def main():
    square_rule()
    matrices = load_matrices()
    placements = load_jsonl(DATA / 'cases.jsonl')
    data = leaf_data()
    matrix_presence = set()
    marker_survivors = set()
    asym = {mu:Counter() for mu in (3,4,5,9)}
    sign_pass = 0
    for n,indices,d,cubic,pair,single,own_count in placements:
        assert d == own_count == 0 and pair == [0,1]
        mixed,moving = matrices[n]
        if n not in matrix_presence and mark_check(n,pair,mixed,moving):
            marker_survivors.add(n)
        matrix_presence.add(n)
        for plus in product((0,1),repeat=4):
            columns = cubic + [j for j,sign in zip(single,plus) if sign]
            if all(sum(row[j] for j in columns) % 3 == 2 for row in mixed):
                sign_pass += 1
        for mu in (3,4,5,9):
            k_cubic,k_slope = data[mu,'asymmetric']
            harmonic = 1 + pow(mu,2,11) + pow(mu,-2,11)
            anchored = [k_slope[i-1] for i in indices]
            for shift in range(11):
                beta = [0]*10
                for j,k in zip(cubic+single,k_cubic+k_slope):
                    beta[j] = (k+shift) % 11
                if any(sum(x*y for x,y in zip(moving[j],beta)) % 11 for j in pair):
                    continue
                assert shift == 6
                asym[mu]['doubled'] += 1
                k = [(a+shift) % 11 for a in anchored]
                if any(((2+harmonic)*k[i]+5*sum(x*y for x,y in zip(mixed[i],beta))) % 11
                       for i in range(4)):
                    continue
                asym[mu]['stabilized'] += 1
                if any((harmonic*beta[j] + sum(mixed[i][j]*k[i] for i in range(4))
                        + sum(x*y for x,y in zip(moving[j],beta))) % 11 for j in range(10)):
                    continue
                asym[mu]['moving'] += 1
    assert len(placements) == 2936 and len(matrix_presence) == 28 and len(marker_survivors) == 13
    assert not sign_pass
    print('symmetric profiles: 16 relaxed singleton sign assignments tested per indexed placement; 0 survive')
    for mu,counts in asym.items():
        assert tuple(counts[s] for s in ('doubled','stabilized','moving')) == (
            len(placements), 64 if mu in (5,9) else 0, 0)
        print(mu, *(counts[x] for x in ('doubled','stabilized','moving')))
    print('marker-compatible matrix lines:', *sorted(marker_survivors))
    print('both markers forced into doubled columns:', *sorted(matrix_presence - marker_survivors))


if __name__ == '__main__':
    main()
