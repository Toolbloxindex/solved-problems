"""Find and match published positive controls and small labeled counts."""

import argparse
import itertools
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'code'))
from verify import adjacency, block, graph6, isomorphic, metric  # noqa: E402


def witnesses(binary, n, diameter, low, high, mode):
    command = [binary, str(n), str(diameter), str(low), str(high), '0', '0', '1', mode]
    result = subprocess.check_output(command, text=True)
    found = [row.split('\t')[2] for row in result.splitlines()
             if row.startswith(f'graph\t{diameter}\t')]
    unique = []
    for code in found:
        graph = graph6(code)
        assert len(graph) == n and metric(graph) == (diameter, diameter) and block(graph)
        assert low <= min(map(len, graph)) <= max(map(len, graph)) <= high
        if not any(isomorphic(graph, graph6(previous)) for previous in unique):
            unique.append(code)
    return unique, len(found)


def check_same(a, b):
    assert len(a) == len(b)
    assert all(any(isomorphic(graph6(code), graph6(other)) for other in b) for code in a)


def cycle(n):
    return adjacency(n, ((v, (v + 1) % n) for v in range(n)))


def petersen():
    edges = [(v, (v + 1) % 5) for v in range(5)]
    edges += [(v, v + 5) for v in range(5)]
    edges += [(v + 5, (v + 2) % 5 + 5) for v in range(5)]
    return adjacency(10, edges)


def fano_flag():
    flags = [(p, line) for p in range(7) for line in range(7) if (p - line) % 7 in {0, 1, 3}]
    edges = [(p, 7 + i) for i, (p, _) in enumerate(flags)]
    edges += [(7 + i, 7 + j) for (i, (_, a)), (j, (_, b)) in
              itertools.combinations(enumerate(flags), 2) if a == b]
    return adjacency(28, edges)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--primary', default='.scratch/search')
    parser.add_argument('--independent', default='.scratch/partition')
    args = parser.parse_args()

    for n in range(4, 15):
        primary, _ = witnesses(args.primary, n, 3, 2, n - 1, 'centered-fast-list')
        independent, _ = witnesses(args.independent, n, 3, 2, n - 1, 'list')
        check_same(primary, independent)
        expected = {7: 1, 10: 2, 13: 2, 14: 1}.get(n, 0)
        assert len(primary) == expected
        print(f'diameter 3, minimum degree ≥ 2, n={n}: {expected} class(es) {" ".join(primary)}'.rstrip())
        if n == 7:
            assert isomorphic(graph6(primary[0]), cycle(7))
        if n == 14:
            stage1 = [row.split('\t')[2] for row in Path('data/centered-n14.tsv').read_text().splitlines()
                      if row.startswith('graph\t3\t')]
            check_same(primary, stage1)

    for n in range(4, 8):
        for diameter in (2, 3):
            brute, labeled = witnesses(args.independent, n, diameter, 2, n - 1, 'brute')
            primary, _ = witnesses(args.primary, n, diameter, 2, n - 1, 'centered-fast-list')
            independent, _ = witnesses(args.independent, n, diameter, 2, n - 1, 'list')
            check_same(primary, brute)
            check_same(independent, brute)
            expected_labeled = {(5, 2): 12, (7, 2): 840, (7, 3): 360}.get((n, diameter), 0)
            assert labeled == expected_labeled
            print(f'labeled brute n={n}, diameter {diameter}: {labeled} labeled, {len(brute)} class(es)')

    for n, diameter, degree, name, reference in (
        (5, 2, 2, 'C5', cycle(5)), (10, 2, 3, 'Petersen', petersen()),
        (13, 6, 2, 'C13', cycle(13)),
    ):
        primary, _ = witnesses(args.primary, n, diameter, degree, degree, 'centered-fast-list')
        assert len(primary) == 1 and isomorphic(graph6(primary[0]), reference)
        if diameter == 2:
            independent, _ = witnesses(args.independent, n, diameter, degree, degree, 'list')
            check_same(primary, independent)
        print(f'{name}, n={n}, diameter {diameter}, degree {degree}: {primary[0]}', flush=True)

    flag = fano_flag()
    assert len(flag) == 28 and set(map(len, flag)) == {3} and block(flag)
    assert metric(flag) == (4, 4)
    print('Fano flag graph: checked the explicit order-28 cubic construction, diameter 4')


if __name__ == '__main__':
    main()
