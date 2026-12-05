#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the leaf classification using first differences and packed endpoint sets."""
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MODULUS = 11
MASK = (1 << MODULUS) - 1


def moments(values, q):
    return tuple(sum(values[s] * q[-e*s % 5] for s in range(5))*9 % 11
                 for e in range(1,5))  # 9 = 1/5 in F11


def singleton_domains(q):
    answers = defaultdict(Counter)
    for first in product(range(11),repeat=4):
        last = -sum(a*b for a,b in zip(first,q)) * q[1] % 11
        d = (*first,last)
        two = tuple((d[s] + q[1]*d[(s+1)%5]) % 11 for s in range(5))
        if 0 in d or 0 in two or len(set(d)) != 5 or len(set(two)) != 5:
            continue
        values = [0]
        for s in range(4):
            values.append((values[-1] + q[s]*d[s]) % 11)
        relative = moments(values,q)
        for k in range(11):
            missing = tuple(set(range(1,11)) - set(row) for row in (d,two))
            key = tuple(sum(1 << ((u+(q[h]-1)*k)%11) for u in w)
                        for h,w in enumerate(missing,1))
            answers[key][(k, *relative)] += 1
    return answers


def geometry(q, a, e, b, k):
    chart = [(k*q[s] + b*q[e*s % 5]) % 11 for s in range(5)]
    mask = 0
    for step in (1,2):
        for r in range(5):
            # Index by the phase r of the regular H-row, not by the leaf phase.
            l0, l1 = -r % 5, (step-r) % 5
            center = a*(l1**3-l0**3)*pow(step,-1,5) % 5
            assert center
            u = q[r]*(chart[l1]-chart[l0]) % 11
            mask |= 1 << (11*(4*(step-1) + center-1) + u)
    assert mask.bit_count() == 10
    return mask


def classify(mu):
    q = tuple(pow(mu,s,11) for s in range(5))
    affine = singleton_domains(q)
    domain = {a: [(e,b,k,geometry(q,a,e,b,k))
                  for e,b,k in product(range(2,5),(1,) if a == 1 else range(1,11),
                                       (0,) if a == 1 else range(11))] for a in range(1,5)}
    # Pair a=1 with a=4 first, so this traverse differs from the C++ ledger.
    for e1,b1,k1,w1 in domain[1]:
        for e4,b4,k4,w4 in domain[4]:
            if w1 & w4:
                continue
            pair = w1 | w4
            for e2,b2,k2,w2 in domain[2]:
                if pair & w2:
                    continue
                triple = pair | w2
                for e3,b3,k3,w3 in domain[3]:
                    if triple & w3:
                        continue
                    w = triple | w3
                    keys = [((w >> (11*j)) & MASK, (w >> (11*(j+4))) & MASK)
                            for j in range(4)]
                    if all(key in affine for key in keys):
                        cubic = ((e1,b1,k1),(e2,b2,k2),(e3,b3,k3),(e4,b4,k4))
                        yield cubic, [affine[key] for key in keys]


def main():
    observed = {}
    for line in (ROOT / 'data/stage15/leaf.txt').read_text().splitlines():
        tag,*fields = line.split()
        if tag != 'solution':
            continue
        mu,*vals = map(int,fields)
        cubic = tuple(tuple(vals[3*j:3*j+3]) for j in range(4))
        observed[mu,cubic] = vals[12:]
    seen = {}
    for mu in (3,4,5,9):
        for cubic, singles in sorted(classify(mu)):
            masks = []
            for opts in singles:
                ks = {k for k,*_ in opts}
                masks.append(sum(1<<k for k in ks))
                assert len(ks) == 1
                assert all(a == 0 and sum(x != 0 for x in bc) == 1 for k,a,*bc in opts)
            seen[mu,cubic] = masks
            print(json.dumps(dict(mu=mu,cubic=cubic,singletons=[sorted(s.items()) for s in singles]),
                             separators=(',',':')))
    assert observed == seen and len(seen) == 16


if __name__ == '__main__':
    main()
