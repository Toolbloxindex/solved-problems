#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the two local witnesses by explicitly constructing their induced models."""
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path


for line in (Path(__file__).resolve().parents[1] / 'data/stage15/local.jsonl').read_text().splitlines():
    row = json.loads(line)
    mu, loops, charts, result = (row[k] for k in ('mu','loops','charts','result'))
    attempt, cross = result
    c = loops[0][1]
    assert loops[0] == [0,c,0] and loops[1][1] == c and c != 0
    assert len(cross) == len({tuple(label) for label in cross}) == 10
    assert Counter(w for r,w,u in cross) == {w: 2 if w in (c,-c%5) else 3 for w in range(1,5)}
    adjacency = defaultdict(set)

    def connect(a,b):
        assert a != b
        adjacency[a].add(b)
        adjacency[b].add(a)

    for s,v,x in product(range(5),range(5),range(11)):
        q = pow(mu,s,11)
        for orbit,(r,w,u) in enumerate(loops):
            connect((orbit,x,v,s),(orbit,(x+q*u)%11,(v+w)%5,(s+r)%5))
        for r,w,u in cross:
            connect((0,x,v,s),(1,(x+q*u)%11,(v+w)%5,(s+r)%5))
        for orbit,(exponent,amplitude) in enumerate(charts):
            for leaf_phase in range(5):
                k = (x + amplitude*pow(mu,s+exponent*(leaf_phase-s),11)) % 11
                connect((orbit,x,v,s),(2,k,v,leaf_phase))
        connect((2,x,v,s),(2,x,v,(s+2)%5))
    assert len(adjacency) == 825
    for vertex, neighbors in adjacency.items():
        assert len(neighbors) == (12 if vertex[0] == 2 else 17)
        endpoints = set(neighbors)
        for other in neighbors:
            walks = adjacency[other] - {vertex}
            assert not (endpoints & walks)
            endpoints |= walks
        if vertex[0] == 2:
            for phase in ((vertex[3]+1)%5,(vertex[3]+2)%5):
                assert sum(t == 2 and v == vertex[2] and s == phase for t,x,v,s in endpoints) == 11
    print(f'mu={mu}, internal phase {loops[1][0]}, trial {attempt}: 825 vertices, exact leaf differences, girth at least five')
