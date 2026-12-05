#!/usr/bin/env python3
"""Finite exact regressions for RESULT-single-corridor.md (standard library)."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, count as counter, product
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import argparse

from exact import all_counts, count
from stage2_audit import trees


def rooted_forests(cap):
    # Multisets of smaller non-plane rooted trees, encoded as nested tuples.
    result = [[()]]
    known = [(1, ())]
    for n in range(1, cap + 1):
        def go(rem, j0):
            if not rem:
                yield ()
            for j in range(j0, len(known)):
                size, tree = known[j]
                if size > rem:
                    break
                for suffix in go(rem - size, j):
                    yield (tree, *suffix)
        result.append(list(go(n, 0)))
        known.extend((n + 1, f) for f in result[-1])
    return result


def diagram(B, outer, inner):
    s, t = 0, B
    nxt = counter(B + 1)
    es = [(i, i + 1) for i in range(B)]
    groups = []
    for root, graft, dual in ((s, outer, False), (t, inner, True)):
        ids = []
        def emit(parent, branch):
            for c in branch:
                x = next(nxt)
                es.append((x, parent) if dual else (parent, x))
                ids.append(x)
                emit(x, c)
        emit(root, graft)
        groups.append(ids)
    return next(nxt), tuple(es), *groups


def comb_groups(q):
    # root forest of size q; pre-order of C_k+T lists chain then b,c,a
    def chain(j):
        return () if j == 0 else (chain(j - 1),)
    yield chain(q), False
    if q >= 3:
        tr = (((),), ())
        for _ in range(q - 3):
            tr = (tr,)
        yield tr, True


def exact_cases():
    # Independent per-event recount: add relations and count remaining extensions.
    test_counts = Counter()
    for u, l in product(range(1, 13), repeat=2):
        for (U, has_u), (L, has_l) in product(comb_groups(u), comb_groups(l)):
            n, es, us, ls = diagram(1, U, L)
            a, b, N = u + 1, l + 1, u + l + 2
            H = comb(N, a)
            e = count(n, es)
            py = F(count(n, es + ((0, ls[-2] if has_l else ls[-1]),)), e)
            px = F(count(n, es + ((us[-2] if has_u else us[-1], 1),)), e)
            z = F(a * b, 3 * N * (N - 1))
            assert py == F(H, H - 1) * (F(a, N) + has_l * z)
            assert px == F(H, H - 1) * (F(b, N) + has_u * z)
            assert py + px < F(4, 3)
            test_counts['B1 two events'] += 1
    U = list(comb_groups(4))[-1][0]
    for l in range(1, 19):
        for L, _ in comb_groups(l):
            n, es, us, _ = diagram(2, U, L)
            e, d = count(n, es), l + 1
            H = comb(d + 6, d)
            w = [H - comb(d + r - 1, d) for r in range(2, 7)]
            assert F(count(n, es + ((1, us[0]),)), e) == F(w[0], sum(w))
            p = F(count(n, es + ((1, us[1]),)), e)
            assert p == F(3 * w[0] + 3 * w[1] + w[2], 3 * sum(w)) < F(2, 3)
            test_counts['B2 slot weights'] += 1
    for B in range(3, 12):
        for l in range(1, 9):
            n, es, us, _ = diagram(B, U, list(comb_groups(l))[0][0])
            p = F(count(n, es + ((1, us[0]),)), count(n, es))
            assert p > F(B - 1, B + 3) >= F(1, 3)
            test_counts['B>=3 order-statistic bound'] += 1
    for B in range(2, 31):
        n, es, us, _ = diagram(B, ((),), ((),))
        assert count(n, es) == B * (B + 2) + B + 1
        assert all(count(n, es + ((us[0], j),)) == j * (B + 2) for j in range(1, B + 1))
        test_counts['two singleton grafts'] += 1
    print('formula checks (each recount uses exact.py):', dict(test_counts), flush=True)


def cross_graph_counts(check_n, expected):
    _, ts = trees(check_n)
    tested = 0
    for n in range(2, len(ts)):
        got = 0
        for _, es, _ in ts[n]:
            indeg, outdeg, reach = [0]*n, [0]*n, [0]*n
            for a, b in es:
                indeg[b] += 1
                outdeg[a] += 1
                reach[a] |= 1 << b
            for k in range(n):
                for j in range(n):
                    if reach[j] >> k & 1:
                        reach[j] |= reach[k]
            pairs = [(s, t) for s in range(n) for t in range(n) if outdeg[s] >= 2 and indeg[t] >= 2 and reach[s] >> t & 1]
            if len(pairs) == 1:
                s, t = pairs[0]
                got += indeg[s] == 0 and outdeg[t] == 0
            # Induced N iff an induced quartet has directed in/out degrees
            # (0,1),(0,2),(1,0),(2,0) in the comparability digraph.
            has_n = False
            for I in combinations(range(n), 4):
                mask = sum(1 << a for a in I)
                deg = [((reach[a] & mask).bit_count(), sum(reach[b] >> a & 1 for b in I)) for a in I]
                if sorted(deg) == [(0,1),(0,2),(1,0),(2,0)]:
                    has_n = True
                    break
            assert bool(pairs) == has_n
            tested += 1
        assert got == expected[n]
    print(f'graph recognition matched independent enumeration through {check_n}: {tested} oriented trees, also checked induced N', flush=True)


def audit(cap, bin_path):
    ff = rooted_forests(cap - 3)
    expected = Counter()
    recounted, tot = 0, 0
    print('n,types,strict,minimum_delta,all_pair_independent_recounts', flush=True)
    with TemporaryDirectory() as tmp:
        pin, pout = Path(tmp)/'in', Path(tmp)/'out'
        for n in range(4, cap + 1):
            def diagrams():
                for u in range(1, n - 2):
                    for l in range(1, n - u - 1):
                        B = n - 1 - u - l
                        for U, L in product(ff[u], ff[l]):
                            yield diagram(B, U, L)
            with pin.open('w') as f:
                for m, es, _, _ in diagrams():
                    print(m, ' '.join(f'{x} {y}' for x, y in es), file=f)
            with pin.open() as fin, pout.open('w') as fout:
                run([str(bin_path), 'batch'], stdin=fin, stdout=fout, check=True)
            k, strict, smallest, independent = 0, 0, F(1, 2), 0
            with pout.open() as f:
                for i, ((m, es, _, _), row) in enumerate(zip(diagrams(), f, strict=True)):
                    e, best, x, y, _ = map(int, row.split(','))
                    k += 1
                    strict += 3 * best > e
                    smallest = min(smallest, F(best, e))
                    if n <= 8 or i % 251 == 0:
                        e0, pairs = all_counts(m, es)
                        assert e == e0
                        assert best == max(min(k0, e - k0) for k0 in pairs.values())
                        assert min(pairs[x, y], pairs[y, x]) == best
                        independent += 1
            assert k == strict
            expected[n] = k
            recounted += independent
            tot += k
            print(f'{n},{k},{strict},{smallest},{independent}', flush=True)
    print(f'total={tot}, independent={recounted}', flush=True)
    cross_graph_counts(min(cap, 8), expected)
    exact_cases()


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--cap', type=int, default=12, choices=range(4, 16))
    p.add_argument('--binary', type=Path, default=Path(__file__).with_name('run_exact'))
    ns = p.parse_args()
    audit(ns.cap, ns.binary.resolve())
