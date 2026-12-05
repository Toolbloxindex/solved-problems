#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Produce small girth-five witnesses for the two doubled columns and the leaves."""
from collections import Counter
from itertools import product
import json
from random import Random


LABELS = tuple(product(range(5), range(5), range(11)))  # phase, central, K
IDENTITY = (0, 0, 0)


def multiply(g, h, mu):
    r, v, u = g
    s, w, k = h
    return (r + s) % 5, (v + w) % 5, (u + pow(mu, r, 11) * k) % 11


def inverse(g, mu):
    r, v, u = g
    return -r % 5, -v % 5, -pow(mu, -r, 11) * u % 11


def leaf(g, s, chart, mu):
    r, v, u = g
    exponent, coefficient = chart
    return s, v, (u + coefficient * pow(mu, exponent * (s-r) + r, 11)) % 11


def difference_cover(charts, mu):
    for r in (1, 2):
        endpoints = [0]
        for chart in charts:
            for s in range(5):
                b0 = leaf(IDENTITY, s, chart, mu)[2]
                b1 = leaf(IDENTITY, (s+r) % 5, chart, mu)[2]
                endpoints.append(pow(mu, -s, 11) * (b1-b0) % 11)
        assert sorted(endpoints) == list(range(11))


def seed(root, pairs, charts, mu):
    targets = [Counter() for _ in range(3)]
    for t in (0, 1):
        for r, v, _ in LABELS[::11]:
            if v:
                continue
            for s in range(5):
                u = (leaf(IDENTITY, s, charts[root], mu)[2]
                     - leaf((r, v, 0), s, charts[t], mu)[2]) % 11
                if t != root or (r, v, u) != IDENTITY:
                    targets[t][r, v, u] += 1
    for s in range(5):
        for shift in (0, -2, 2):
            _, v, u = leaf(IDENTITY, (s + shift) % 5, charts[root], mu)
            targets[2][s, v, u] += 1
    for g in pairs[root]:
        for x in (g, multiply(g, g, mu)):
            targets[root][x] += 1
        for s in range(5):
            targets[2][leaf(g, s, charts[root], mu)] += 1
    assert all(max(t.values()) == 1 for t in targets)
    return [set(t) for t in targets]


def extend(root, choice, prior, occupied, pairs, charts, mu):
    other = 1-root
    new = [[], [], []]
    new[other] = [choice, *(multiply(g, choice, mu) for g in pairs[root]),
                  *(multiply(choice, g, mu) for g in pairs[other])]
    for b in prior:
        diff = multiply(choice, inverse(b, mu), mu)
        new[root].extend((diff, inverse(diff, mu)))
    new[2] = [leaf(choice, s, charts[other], mu) for s in range(5)]
    sets = [set(t) for t in new]
    if any(len(s) != len(t) or s & o for s,t,o in zip(sets,new,occupied)):
        return None
    if IDENTITY in sets[root]:
        return None
    return [o | s for o,s in zip(occupied,sets)]


def witness(mu, loops, charts, restart_limit=2000):
    difference_cover(charts, mu)
    pairs = tuple((g,inverse(g,mu)) for g in loops)
    seeds = [seed(i,pairs,charts,mu) for i in range(2)]
    central = loops[0][1]
    colors = [v for v in range(1,5) for _ in range(2 if v in (central,-central%5) else 3)]
    rng = Random(15)
    domains = {v: [g for g in LABELS if g[1] == v] for v in range(1,5)}
    for attempt in range(1, restart_limit + 1):
        occupied = seeds
        prior = [[], []]
        rng.shuffle(colors)
        for v in colors:
            opts = domains[v][:]
            rng.shuffle(opts)
            for g in opts:
                h = inverse(g, mu)
                a = extend(0,g,prior[0],occupied[0],pairs,charts,mu)
                if a is None:
                    continue
                b = extend(1,h,prior[1],occupied[1],pairs,charts,mu)
                if b is None:
                    continue
                occupied = [a,b]
                prior[0].append(g)
                prior[1].append(h)
                break
            else:
                break
        if len(prior[0]) == 10:
            return attempt, prior[0]
    return None


if __name__ == '__main__':
    for mu, loops, charts in (
        (3, ((0,1,0),(0,1,1)), ((2,1),(2,-1))),
        (3, ((0,1,0),(1,1,0)), ((2,1),(2,-1))),
    ):
        result = witness(mu,loops,charts)
        print(json.dumps(dict(mu=mu, loops=loops, charts=charts, result=result), separators=(',',':')))
