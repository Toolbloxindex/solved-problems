"""Standard-library replay, independent of the C++ orientation/coefficient search."""

import argparse
import itertools
from collections import Counter, defaultdict
from pathlib import Path


def instances(path):
    with path.open() as stream:
        for header in stream:
            name, n, m, quota = header.split()
            edges = tuple(tuple(map(int, next(stream).split())) for _ in range(int(m)))
            assert edges == tuple(sorted(set(edges)))
            assert all(0 <= u < v < int(n) for u, v in edges)
            yield name, int(n), int(quota), edges


def direct(edges, directions):
    assert len(edges) == len(directions) and set(directions) <= {'0', '1'}
    return tuple((v, u) if b == '1' else (u, v) for (u, v), b in zip(edges, directions))


def scores(n, arcs):
    tails = Counter(u for u, _ in arcs)
    return tuple(tails[v] for v in range(n))


def signed_eulerian(n, arcs):
    # DP selects an Eulerian subset of arcs. Check vertex balance when the last
    # incident arc is processed. This does not use a graph-polynomial coefficient.
    edges = sorted(arcs, key=lambda arc: (min(arc), max(arc)))
    last = {v: i for i, arc in enumerate(edges) for v in arc}
    zero = (0,) * n
    values = {zero: 1}
    for i, (tail, head) in enumerate(edges):
        updated = defaultdict(int)
        for balance, count in values.items():
            if last[tail] != i or balance[tail] == 0:
                if last[head] != i or balance[head] == 0:
                    updated[balance] += count
            chosen = list(balance)
            chosen[tail] += 1
            chosen[head] -= 1
            if last[tail] != i or chosen[tail] == 0:
                if last[head] != i or chosen[head] == 0:
                    updated[tuple(chosen)] -= count
        values = {balance: count for balance, count in updated.items() if count}
    return values.get(zero, 0)


def check_search(data):
    graphs = {name: (n, quota, edges) for name, n, quota, edges in instances(data / 'graphs.txt')}
    n, _, edges = graphs['5reg-22-no-perfect-matching']
    assert n == 22 and all(sum(v in e for e in edges) == 5 for v in range(n))
    components = []
    unseen = set(range(n - 1))
    while unseen:
        component = {min(unseen)}
        while True:
            expanded = component | {v for u, v in edges if u in component and v != n - 1}
            expanded |= {u for u, v in edges if v in component}
            if expanded == component:
                break
            component = expanded
        unseen -= component
        components.append(len(component))
    assert components == [7, 7, 7]
    print(f'No-perfect-matching control cut_vertex={n - 1} component_orders={components}')
    covers = defaultdict(list)
    certificates = set()
    covered = set()
    negatives = 0
    for line in (data / 'probe.log').read_text().splitlines():
        kind, name, *fields = line.split()
        n, quota, edges = graphs[name]
        if kind == 'AT':
            chosen, directions, coeff = fields
            assert len(chosen) == len(edges) and set(chosen) <= {'0', '1'}
            arcs = direct(tuple(e for e, b in zip(edges, chosen) if b == '1'), directions)
            assert scores(n, arcs) == (quota,) * n
            expected = (-1) ** directions.count('1') * int(coeff)
            assert expected and signed_eulerian(n, arcs) == expected, name
            assert name not in certificates
            certificates.add(name)
            print(f'AT {name} subgraph_edges={len(arcs)} signed_eulerian={expected}')
        elif kind == 'COVER':
            covers[name].append(scores(n, direct(edges, fields[0])))
        elif kind == 'ADVERSARY' and fields[0] == 'covered':
            degree = Counter(v for e in edges for v in e)
            options = [list(itertools.combinations(range(degree[v] + 1), quota)) for v in range(n)]
            assert len(covers[name]) == int(fields[1])
            tested = 0
            for forbidden in itertools.product(*options):
                assert any(all(d not in f for d, f in zip(score, forbidden)) for score in covers[name])
                tested += 1
            covered.add(name)
            print(f'Cover {name} orientations={len(covers[name])} assignments={tested}')
        elif kind == 'COUNTEREXAMPLE':
            masks = tuple(map(int, fields))
            assert len(masks) == n and all(m.bit_count() == quota for m in masks)
            for orientations in itertools.product('01', repeat=len(edges)):
                score = scores(n, direct(edges, orientations))
                assert any(m & (1 << d) for m, d in zip(masks, score))
            assert name == 'C5-oversize-negative-control'
            negatives += 1
            print(f'Negative control {name} orientations={2 ** len(edges)} masks={masks}')
    assert certificates == set(graphs) - {'C5-oversize-negative-control'}
    assert covered == set(covers) == {'K4', 'K5'}
    assert negatives == 1


def replay_deng():
    n = 5
    edges = tuple(itertools.combinations(range(n), 2))
    balanced = tuple((u, v) if (v - u) % n in (1, 2) else (v, u) for u, v in edges)
    assert scores(n, balanced) == (2,) * n
    # Find a minimum AT-obstruction set of the fixed orientation.
    for k in range(len(edges) + 1):
        candidates = [s for s in itertools.combinations(range(len(edges)), k)
                      if signed_eulerian(n, tuple(a for i, a in enumerate(balanced) if i not in s))]
        if candidates:
            break
    for removed in candidates:
        # The control only needs one minimum forest and one suitable direction assignment.
        for bits in itertools.product('01', repeat=len(edges)):
            full = direct(edges, bits)
            deleted = tuple(full[i] for i in removed)
            residual = tuple(arc for i, arc in enumerate(full) if i not in removed)
            if scores(n, full) != (2,) * n or max(scores(n, deleted)) > 1:
                continue
            diff = signed_eulerian(n, residual)
            if diff:
                original_residual = tuple(a for i, a in enumerate(balanced) if i not in removed)
                assert abs(diff) == abs(signed_eulerian(n, original_residual))
                break
        else:
            continue
        break
    else:
        raise AssertionError('no Deng–Zhu control')
    # This K5 witness deletes two edges, which necessarily form a forest.
    assert len(removed) == 2
    forbidden = (0, 1, 2, 3, 4)
    for flips in itertools.product((False, True), repeat=len(residual)):
        changed = tuple((v, u) if flip else (u, v) for (u, v), flip in zip(residual, flips))
        score = scores(n, deleted + changed)
        if all(d != f for d, f in zip(score, forbidden)):
            break
    else:
        raise AssertionError('no avoiding orientation')
    # Check via edge incidence and first endpoints, separately from the search predicate.
    final = deleted + changed
    assert sorted(tuple(sorted(arc)) for arc in final) == list(edges)
    recomputed = tuple(sum(arc[0] == v for arc in final) for v in range(n))
    assert recomputed == score and set(zip(range(n), recomputed)).isdisjoint(enumerate(forbidden))
    print(f'Deng–Zhu K5 initial={balanced} balanced_extension={full} deleted={deleted}')
    print(f'Deng–Zhu K5 minimum_deletions={len(removed)} residual_scores={scores(n, residual)} diff={diff}')
    print(f'Deng–Zhu K5 forbidden={forbidden} final_arcs={final} independently_counted_scores={recomputed}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('data', type=Path)
    arguments = parser.parse_args()
    replay_deng()
    check_search(arguments.data)
