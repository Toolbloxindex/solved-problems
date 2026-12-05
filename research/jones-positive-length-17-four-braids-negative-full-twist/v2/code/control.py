#!/usr/bin/env python3
"""Subcensus replay: exact independent Jones state sum + explicit Markov reductions."""
from collections import Counter, deque
from itertools import product
from math import comb
from pathlib import Path
import json
import subprocess
import sys


def n_components(n, w):
    # Count orbits without any braid algebra.
    levels = list(range(n))
    for g in w:
        i = abs(g) - 1
        levels[i:i+2] = levels[i:i+2][::-1]
    visited = set()
    count = 0
    for i in range(n):
        if i in visited:
            continue
        count += 1
        while i not in visited:
            visited.add(i)
            i = levels[i]
    return count


def jones(n, w):
    """Return the integer Laurent polynomial of the normalized bracket in A."""
    value = Counter()
    writhe = sum(1 if g > 0 else -1 for g in w)
    for horizontal in product((False, True), repeat=len(w)):
        edges = [[] for _ in range(n * (1 + len(w)))]
        def connect(i, j):
            edges[i].append(j)
            edges[j].append(i)
        for i in range(n):
            connect(i, i + n * len(w))
        shift = -3 * writhe
        for k, (g, h) in enumerate(zip(w, horizontal)):
            i = abs(g) - 1
            shift += -1 if (g > 0) == h else 1
            if h:
                for k2 in (k, k + 1):
                    connect(n * k2 + i, n * k2 + i + 1)
            for j in range(n):
                if not (h and j in (i, i+1)):
                    connect(n * k + j, n * (k + 1) + j)
        unseen = set(range(len(edges)))
        c = 0
        while unseen:
            c += 1
            stack = [unseen.pop()]
            while stack:
                for j in edges[stack.pop()]:
                    if j in unseen:
                        unseen.remove(j)
                        stack.append(j)
        d = c - 1
        for r in range(d + 1):
            value[shift + 4*r - 2*d] += (-1 if (writhe+d)%2 else 1) * comb(d, r)
    return {k: int(v) for k, v in sorted(value.items()) if v}


def moves(n, w):
    if len(w) > 1:
        yield ('cycle', 0), n, w[1:]+w[:1]
    if w and abs(w[-1]) == n-1 and all(abs(g) < n-1 for g in w[:-1]):
        yield ('destabilize', len(w)-1), n-1, w[:-1]
    for i, (g, h) in enumerate(zip(w, w[1:])):
        if g == -h:
            yield ('cancel', i), n, w[:i]+w[i+2:]
        if abs(abs(g) - abs(h)) > 1:
            yield ('commute', i), n, w[:i]+(h,g)+w[i+2:]
        if i+2 < len(w) and w[i+2] == g and abs(g-h) == 1 and g*h > 0:
            yield ('braid', i), n, w[:i]+(h,g,h)+w[i+3:]
        if i+2 < len(w) and w[i+2] == -g and abs(abs(g)-abs(h)) == 1:
            b, mid = (h,g) if g*h > 0 else (-h,-g)
            yield ('mixed', i), n, w[:i]+(-b,mid,b)+w[i+3:]


def find_path(n, w):
    start = (n,w)
    seen = {start: None}
    queue = deque([start])
    while queue:
        s = queue.popleft()
        if s == (1, ()):
            path = []
            while seen[s] is not None:
                move, s = seen[s]
                path.append(move)
            return path[::-1]
        for m, nr, wr in moves(*s):
            z = nr, wr
            if z not in seen:
                seen[z] = m, s
                queue.append(z)
    raise ValueError(('uncertified unknot', n, w))


def command_word(g):
    return '123'[g-1] if g > 0 else 'abc'[-g-1]


def main():
    cert = []
    totals = []
    comparisons = []
    for n in range(1,5):
        alphabet = tuple(g for k in range(1,n) for g in (k,-k))
        words = knots = unit = 0
        for length in range(6):
            for w in product(alphabet, repeat=length):
                words += 1
                if n_components(n,w) != 1:
                    continue
                knots += 1
                v = jones(n,w)
                if v == {0:1}:
                    unit += 1
                    cert.append({'n':n, 'word':w, 'moves':find_path(n,w)})
                # Positive Markov stabilization to a 4-strand representative.
                comparisons.append((''.join(map(command_word,w+tuple(range(n,4)))),v))
        totals.append({'strands':n, 'words':words, 'knots':knots, 'unit':unit})
    for cmd, a, p in [(sys.argv[1],2,1000000007), (sys.argv[2],3,2147483647)]:
        payload = '\n'.join(w for w,_ in comparisons) + '\n'
        output = subprocess.run([cmd,'eval'],input=payload,text=True,check=True,capture_output=True)
        results = list(map(int, output.stdout.split()))
        assert len(results) == len(comparisons)
        for (w,v), got in zip(comparisons,results):
            assert sum(c*pow(a,k,p) for k,c in v.items()) % p == got, (w,v,got)
    assert jones(2,(-1,1,1)) == {0:1}
    assert jones(2,(1,1,1)) == {-16:-1,-12:1,-4:1}
    # Tuzun–Sikora (22-crossing paper, §8) list 10_124 as a determinant-one knot.
    t35 = jones(3,(1,2)*5)
    assert t35 != {0:1} and all(e%4 == 0 for e in t35)
    assert sum(c * (-1 if (e//4)%2 else 1) for e,c in t35.items()) == 1
    print(json.dumps({'totals':totals,'point_evaluation_crosschecks_per_engine':len(comparisons),
                      'preprint_test_case_unknot_V_A':jones(2,(-1,1,1)),
                      'preprint_test_case_trefoil_V_A':jones(2,(1,1,1)),
                      '10_124_T35_V_A':t35,'10_124_V_t_minus_1':1},sort_keys=True))
    Path(sys.argv[3]).write_text(''.join(json.dumps(c,separators=(',',':'))+'\n' for c in cert))


if __name__ == '__main__':
    main()
