#!/usr/bin/env python3
"""Independent certificate checker. No producer code or SAT library imported.
Coordinates are enumerated as tuples, distances are sums of mismatches.
"""
import itertools
import json
import sys
from collections import Counter
from pathlib import Path


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def pairwise(seq):
    return itertools.combinations(seq, 2)


def dist(a,b):
    return sum(x != y for x,y in zip(a,b,strict=True))


def check_colors(vertices, witness, n, k, q):
    expected = {sum(2**j for j,b in enumerate(x) if b): x for x in vertices}
    require(isinstance(witness,list) and all(isinstance(row,list) and len(row) == 2 and
            all(type(val) is int for val in row) for row in witness), 'witness format')
    actual = dict(witness)
    require(len(witness) == len(actual) and actual.keys() == expected.keys(), 'wrong vertex set')
    require(all(0 <= c < q for c in actual.values()), 'color out of range')
    buckets = [[expected[x] for x,c in actual.items() if c == col] for col in range(q)]
    require(all(dist(x,y) != k for bucket in buckets for x,y in pairwise(bucket)), 'monochromatic edge')
    return len(set(actual.values()))


def up_conflict(clauses, assumptions):
    # Reset for each RUP addition, including the final empty clause.
    known = set(assumptions)
    if any(-l in known for l in known):
        return True
    active = clauses
    while True:
        changed = False
        remain = []
        for clause in active:
            if any(l in known for l in clause):
                continue
            residue = tuple(l for l in clause if -l not in known)
            if not residue:
                return True
            if len(residue) == 1:
                known.add(residue[0]); changed = True
            else:
                remain.append(residue)
        if not changed:
            return False
        active = remain


def parse_clause(line, nv):
    tokens = list(map(int, line.split()))
    require(tokens and tokens[-1] == 0 and all(0 < abs(x) <= nv for x in tokens[:-1]), 'invalid clause')
    require(len(set(tokens)) == len(tokens), 'duplicate literal')
    return tuple(tokens[:-1])


def check_cnf(directory, mode, expected, nv):
    header, *body = (directory/(mode+'.cnf')).read_text().splitlines()
    require(header.split() == ['p','cnf',str(nv),str(len(body))], 'wrong DIMACS header')
    cnf = [parse_clause(line,nv) for line in body]
    require(Counter(tuple(sorted(c)) for c in cnf) == Counter(tuple(sorted(c)) for c in expected),
            'DIMACS not the claimed semantic encoding')
    proof = [parse_clause(line,nv) for line in (directory/(mode+'.rup')).read_text().splitlines()]
    require(proof and proof[-1] == (), 'missing final contradiction')
    for i,clause in enumerate(proof,1):
        require(up_conflict(cnf,[-l for l in clause]), f'RUP failed at {mode}:{i}')
        cnf.append(clause)
    print(f'{mode} CNF {nv} variables / {len(body)} clauses / {len(proof)} valid RUP additions')


def points(n, parity):
    return [tuple(reversed(z)) for z in itertools.product((0,1),repeat=n) if sum(z)%2 == parity]


def check_k4(n):
    folder = Path(f'data/n{n}-k4')
    z = (0,)*n
    a = (1,1,1,1)+(0,)*(n-4)
    b = (1,1,0,0,1,1)+(0,)*(n-6)
    U = [x for x in points(n,0) if dist(x,z)<=4 and dist(x,a)<=4]
    idx = {x:i for i,x in enumerate(U,1)}
    tri = [x for x in U if dist(x,b)<=4]
    # Star representative contains zero-based coordinates 1, 2, 3; other images omit a different anchor coordinate.
    stars = [[x for x in U if sum(x)<4 or all(x[i] for i in range(4) if i!=j)] for j in range(4)]
    tops = [[x for x in U if sum(x)<4 or not any(x[i] for i in range(4,n) if i!=j)] for j in range(4,n)]
    colors = json.loads((folder/'colors.json').read_text())
    require(set(colors) == {'triangle','star','top'}, 'wrong witnesses')
    for label,cover in zip(('triangle','star','top'),(tri,stars[0],tops[0]),strict=True):
        used = check_colors(cover,colors[label],n,4,12)
        print(f'n={n} k=4 {label} verified {len(cover)} vertices with {used} colors')
    far = [(-idx[x],-idx[y]) for x,y in pairwise(U) if dist(x,y)>4]
    at_zero = [(-idx[x],-idx[y]) for x,y in pairwise(U) if sum(x)==4 and sum(y)==4 and dist(x,y)==4]
    def misses(c):
        return tuple(idx[x] for x in U if x not in c)
    check_cnf(folder,'triangle',[(idx[x],) for x in [z,a,b]]+far+[misses(tri)],len(U))
    check_cnf(folder,'no-triangle',[(idx[x],) for x in [z,a]]+far+at_zero+list(map(misses,stars+tops)),len(U))


if __name__ == '__main__':
    check_k4(int(sys.argv[1]))
