#!/usr/bin/env python3
"""Replay 28 strict supporting functionals for the twelve-vertex witness.

Default replay uses only exact dot products, not either edge-counting method.
Use --make to regenerate the receipt from facet normals and the stored edge set.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1] / 'data'


def dot(x,y):
    return sum(u*v for u,v in zip(x,y,strict=True))


def negate(i):
    return (i+6)%12


def antipodal(edge):
    return tuple(sorted(map(negate,edge)))


def make(points, path):
    from verify import normal
    facets = {}
    for i,j,k,l in combinations(range(12),4):
        a = normal(*(tuple(x-y for x,y in zip(points[z],points[i],strict=True)) for z in (j,k,l)))
        if not any(a):
            continue
        h = dot(a,points[i])
        if h < 0:
            a,h = tuple(-x for x in a),-h
        if h and all(dot(a,p)<=h for p in points):
            facets[tuple(F(x,h) for x in a)] = {z for z,p in enumerate(points) if dot(a,p)==h}
    data = []
    edges = [tuple(e) for e in json.loads((ROOT/'witness12-verified.json').read_text())['edges']]
    for edge in edges:
        if edge >= antipodal(edge):
            continue
        normals = [a for a,f in facets.items() if set(edge) <= f]
        c = [str(sum(coords)/len(normals)) for coords in zip(*normals,strict=True)]
        data.append({'endpoints': edge, 'c': c})
    path.write_text(json.dumps(data,indent=1)+'\n')


def check(points,path):
    assert len(points)==len(set(points))==12
    assert all(len(row)==4 for row in points)
    assert points[6:]==[tuple(-x for x in row) for row in points[:6]]
    assert points[:4]==[tuple(17*int(i==j) for j in range(4)) for i in range(4)]
    certified = set()
    for w in json.loads(path.read_text()):
        edge = tuple(w['endpoints'])
        i,j = edge
        assert 0 <= i < j < 12 and j != negate(i)
        assert edge not in certified and antipodal(edge) not in certified
        c = tuple(map(F,w['c']))
        for k,p in enumerate(points):
            s = dot(c,p)
            assert s==1 if k in edge else s<1
        certified |= {edge,antipodal(edge)}
    assert len(certified)==56 and {i for e in certified for i in e}==set(range(12))
    print('56 distinct exposed edges (28 antipodal orbits); all 12 points extreme and rank 4')


if __name__=='__main__':
    points = list(map(tuple,json.loads((ROOT/'witness12.json').read_text())['points']))
    path = ROOT/'witness12-supports.json'
    if sys.argv[1:]==['--make']:
        make(points,path)
    else:
        assert not sys.argv[1:]
    check(points,path)
