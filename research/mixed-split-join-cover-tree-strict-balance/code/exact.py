#!/usr/bin/env python3
"""Exact independent checker: re-count down-sets after each imposed relation.
A tiny third implementation enumerates permutations for published examples.
"""
from functools import cache
from fractions import Fraction
from itertools import permutations
import csv
import json
import sys


def count(n, edges):
    req = [0]*n
    for i,j in edges:
        req[j] |= 1 << i
    @cache
    def ways(S):
        if S == (1<<n)-1:
            return 1
        return sum(ways(S | (1<<i)) for i in range(n)
                   if not S & (1<<i) and not req[i] & ~S)
    value = ways(0)
    ways.cache_clear()
    return value


def all_counts(n, edges):
    e = count(n, edges)
    assert e > 0
    a = {(x,y): count(n, tuple(edges)+((x,y),))
         for x in range(n) for y in range(n) if x != y}
    assert all(k+a[y,x] == e for (x,y),k in a.items())
    return e, a


def brute(n, edges):
    a = {(x,y):0 for x in range(n) for y in range(n) if x != y}
    e = 0
    for p in permutations(range(n)):
        r = {x:i for i,x in enumerate(p)}
        if all(r[x] < r[y] for x,y in edges):
            e += 1
            for x,y in a:
                a[x,y] += r[x] < r[y]
    return e,a


def equality_repro():
    # All compositions by blocks of sizes 1 and 3. Size 3 is 0<1 with 2 isolated;
    # this is Gupta Prop. 3 and Sah §1's example, not a search of other posets.
    @cache
    def comp(n):
        if n < 0:
            return ()
        if n == 0:
            return ((),)
        return tuple((i,)+w for i in (1,3) for w in comp(n-i))
    print('n,examples,all_pair_recounts')
    for n in range(3,15):
        k = 0
        for w in comp(n):
            if 3 not in w:
                continue
            edges = []
            i = 0
            for s in w:
                if s == 3:
                    edges.append((i,i+1))
                edges.extend((x,y) for x in range(i) for y in range(i,i+s))
                i += s
            e,a = all_counts(n,tuple(edges))
            assert e == 3**w.count(3)
            assert Fraction(max(min(k,e-k) for k in a.values()),e) == Fraction(1,3)
            if n <= 6:
                assert (e,a) == brute(n,edges)
            k += 1
        assert k == (1,2,3,5,8,12,18,27,40,59,87,128)[n-3]
        print(f'{n},{k},{k*n*(n-1)}')


def cases(stream):
    for line in stream:
        n, *edges = map(int,line.split())
        assert len(edges) % 2 == 0
        yield n, tuple(zip(edges[::2],edges[1::2]))


def crosscheck(path):
    k = 0
    for row in csv.reader(open(path)):
        n, mask, total, *counts = map(int,row)
        edges = tuple((i+1,i) if mask>>i&1 else (i,i+1) for i in range(n-1))
        e,a = all_counts(n,edges)
        assert total == e
        assert counts == [a[i,j] for i in range(n) for j in range(i+1,n)]
        k += 1
    print(f'independent imposed-relation DP agreed on {k} path orientations, all pairs')


if __name__ == '__main__':
    if sys.argv[1:] == ['repro']:
        equality_repro()
    elif sys.argv[1] == 'crosscheck':
        crosscheck(sys.argv[2])
    else:
        for n,edges in cases(sys.stdin):
            e,a = all_counts(n,edges)
            print(json.dumps({'n':n,'e':e,'delta':str(Fraction(max((min(k,e-k) for k in a.values()),default=0),e))}))
