#!/usr/bin/env python3
"""Finite audit for RESULT-forest-finite-cores.md, not the asymptotic proof.

Run from the campaign with --max-order 10 or 11 and a compiled run_exact binary.
Enumerate free trees by leaf addition modulo rooted signatures. Orient every edge,
canonicalize again, then enumerate unordered multisets of cover-tree components.
Independently compare total extensions with a rank-interleaving recurrence.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, factorial, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryFile
import argparse

from exact import all_counts, brute


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append((b, 1))
        adj[b].append((a, -1))
    return adj


def sig(adj, directed=True):
    def rooted(x, p):
        return '(' + ''.join(sorted((('+' if s > 0 else '-') if directed else '') + rooted(y, x)
                                    for y, s in adj[x] if y != p)) + ')'
    return min(rooted(x, -1) for x in range(len(adj)))


def trees(cap):
    undirected = [(), [()]]
    oriented = [[], [(1, (), '()')]]
    reference_free = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235]
    for n in range(2, cap + 1):
        unique = {}
        for e in undirected[-1]:
            for x in range(n - 1):
                f = (*e, (x, n - 1))
                unique.setdefault(sig(adjacency(n, f), False), f)
        undirected.append(list(unique.values()))
        assert len(unique) == reference_free[n - 1]
        outputs = {}
        for e in unique.values():
            for mask in range(1 << (n - 1)):
                f = tuple((b, a) if mask >> i & 1 else (a, b) for i, (a, b) in enumerate(e))
                key = sig(adjacency(n, f))
                outputs.setdefault(key, (n, f, key))
        oriented.append(list(outputs.values()))
    return undirected, oriented


def forests(n, choices):
    def go(rem, lower_index, edges, sizes, keys):
        if not rem:
            yield edges, sizes, tuple(sorted(keys))
        off = n - rem
        for j in range(lower_index, len(choices)):
            k, es, key = choices[j]
            if k > rem:
                break
            yield from go(rem - k, j, edges + tuple((a + off, b + off) for a, b in es),
                          sizes + (k,), keys + (key,))
    yield from go(n, 0, (), (), ())


def rank_vector(adj, x, parent):
    # Coefficients indexed by number of vertices before x.
    partial = [1]
    for y, s in adj[x]:
        if y == parent:
            continue
        r = rank_vector(adj, y, x)
        m = len(r)
        cum = [0]
        for a in r:
            cum.append(a + cum[-1])
        # t elements of this branch are put before x; y<x iff rank(y)<=t.
        eligible = cum if s == -1 else [cum[-1] - a for a in cum]
        k = len(partial) - 1
        out = [0] * (k + m + 1)
        for i, b in enumerate(partial):
            if b:
                for t, a in enumerate(eligible):
                    if a:
                        out[i + t] += a * b * comb(i + t, t) * comb(k - i + m - t, m - t)
        partial = out
    return partial


def comps(adj):
    seen = set()
    for x in range(len(adj)):
        if x in seen:
            continue
        stack = [x]
        seen.add(x)
        out = []
        while stack:
            y = stack.pop()
            out.append(y)
            for z, _ in adj[y]:
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
        yield tuple(sorted(out))


def total(adj, cc):
    return factorial(len(adj)) * prod(sum(rank_vector(adj, c[0], -1)) for c in cc) // prod(factorial(len(c)) for c in cc)


def induced(adj, inds):
    iso = {u: i for i, u in enumerate(inds)}
    return [[(iso[y], s) for y, s in adj[x] if y in iso] for x in inds]


def closure(n, es):
    U = [0] * n
    for x, y in es:
        U[x] |= 1 << y
    for z in range(n):
        for x in range(n):
            if U[x] & (1 << z):
                U[x] |= U[z]
    A = [u | (1 << x) for x, u in enumerate(U)]
    for x, y in combinations(range(n), 2):
        if U[x] & (1 << y):
            A[y] |= 1 << x
        if U[y] & (1 << x):
            A[x] |= 1 << y
    return U, A


def assert_ends(adj, P, positive, cc):
    # Verify actual incidence and normal form, rather than build labels by inference
    # from a first or last element of one linear extension.
    n, es = len(adj), P
    U, A = closure(n, es)
    full = (1 << n) - 1
    inc = [[(y, 0) for y in range(n) if not A[x] >> y & 1] for x in range(n)]
    factors = sorted(comps(inc), key=lambda c: -(U[c[0]] & ~sum(1 << x for x in c)).bit_count())
    universal = tuple(x for x in range(n) if A[x] == full)
    if not universal:
        assert any(not A[x] & A[y] for x, y in combinations(range(n), 2))
        assert max(n - a.bit_count() for a in A) >= ceil(n / 2)
    for i, c in enumerate(factors):
        for d in factors[i + 1:]:
            assert all(U[x] >> y & 1 for x in c for y in d)
    if len(factors) == 1:
        assert not universal or n == 1
        return False, (n == 3 and len(cc) == 2 and sorted(map(len,cc)) == [1,2])
    assert len(cc) == 1 and universal
    predicted = positive
    for i, f in enumerate(factors):
        if len(f) == 1:
            continue
        assert i in (0, len(factors) - 1)
        fadj = induced(adj, f)
        D = list(comps(fadj))
        assert len(D) >= 2
        end_s = 1 if i == 0 else -1
        for c in D:
            assert sum(not any(s == end_s for _,s in fadj[x]) for x in c) == 1
        predicted = predicted and sorted(map(len, D)) == [1, 2]
    return True, predicted


def audit(cap, exe):
    undirected, oriented = trees(cap)
    choices = [q for row in oriented for q in row]
    exact_samples = 0
    brute_samples = 0
    print('n,undirected_trees,oriented_trees,forests,ordinally_decomposable,eq_decomp,eq_indecomp,rank_E_matches,distinct_balances',flush=True)
    for n in range(1, cap + 1):
        seen = set()
        B = set()
        decomp = eq1 = eq0 = 0
        with TemporaryFile(mode='w+t', dir='data') as inp, TemporaryFile(mode='w+t', dir='data') as out:
            for es, _, _ in forests(n, choices):
                inp.write(' '.join(map(str, [n, *(x for e in es for x in e)]))+'\n')
            inp.seek(0)
            run([str(exe), 'batch'], stdin=inp, stdout=out, check=True)
            out.seek(0)
            for j, ((es, sizes, key), row) in enumerate(zip(forests(n, choices), out, strict=True)):
                assert key not in seen
                seen.add(key)
                e, m, x, y, _ = map(int, row.split(','))
                B.add(Fraction(m,e))
                adj = adjacency(n, es)
                cc = list(comps(adj))
                assert tuple(map(len, cc)) == sizes
                assert total(adj, cc) == e
                d, endpoint = assert_ends(adj, es, m > 0, cc)
                decomp += d
                assert m == 0 or 3*m >= e
                assert (3*m == e) == endpoint
                if endpoint:
                    if d:
                        eq1 += 1
                    else:
                        eq0 += 1
                if n<=6 or j%601==0:
                    E, counts = all_counts(n, es)
                    assert e == E
                    assert m == max((min(z, E-z) for z in counts.values()), default=0)
                    if m:
                        assert min(counts[x,y], E-counts[x,y]) == m
                    exact_samples += 1
                    if n<=6:
                        assert (E, counts) == brute(n, es)
                        brute_samples += 1
        print(n,len(undirected[n]),len(oriented[n]),len(seen),decomp,eq1,eq0,len(seen),len(B),sep=',',flush=True)
    print(f'imposed-relation checks (all pairs)={exact_samples}; permutation checks (all pairs)={brute_samples}')


def parity_examples():
    count = 0
    for w in range(2, 7):
        for j in range(w - 1, w + 6):
            lengths = [*(1 << i for i in range(w - 1)), 1 << j]
            n = sum(lengths)
            e = factorial(n) // prod(factorial(k) for k in lengths)
            assert e%2 and (n-1)%2 == 0
            count += 1
    print(f'fixed-width odd-multinomial examples={count} (widths 2..6)')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-order',type=int,choices=range(1,12),default=10)
    p.add_argument('--counter',type=Path,default=Path('code/run_exact'))
    args = p.parse_args()
    assert args.counter.is_file(), 'Compile the C++ counter as shown in STAGE-2.md'
    audit(args.max_order, args.counter.resolve())
    parity_examples()
