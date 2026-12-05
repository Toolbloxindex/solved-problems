#!/usr/bin/env python3
"""Independent Stage 18 checks from the integer quotient and actual path endpoints."""

from ast import literal_eval
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
N = 10


def absolute(c):
    return min(c % 5, -c % 5)


def endpoint(first, second):
    return ((first[0] - second[0]) % 11, (first[1] - second[1]) % 5)


def check_mixed_paths():
    labels = list(product(range(11), range(5)))
    checked_blocks = 0
    triple_control = False
    for mu in (3, 4, 5, 9):
        phases = [pow(mu, r, 11) for r in range(5)]
        assert len(set(phases)) == 5 and pow(mu, 5, 11) == 1
        for i, j in permutations(range(1, 5), 2):
            if absolute(i) == absolute(j):
                continue
            path_sets = {}
            for left, right in combinations(labels, 2):
                paths = {
                    endpoint((a * u % 11, (v + i * r) % 5),
                             (a * w % 11, (x + i * r) % 5))
                    for r, a in enumerate(phases)
                    for (u, v), (w, x) in ((left, right), (right, left))
                }
                if left[0] == right[0]:
                    # The target is already reached by a one- or two-edge pentagon path.
                    assert paths <= {(0, i % 5), (0, -i % 5), (0, 2*i % 5), (0, -2*i % 5)}
                    continue
                assert len(paths) == 10
                path_sets[left, right] = frozenset(paths)

            # The additive origin in the partner's central coordinate cancels.
            for u in range(1, 11):
                partner = [(a * u % 11, r * (i-j) % 5) for r, a in enumerate(phases)]
                occupied = {endpoint(left, right) for left, right in permutations(partner, 2)}
                assert Counter(c for _, c in occupied) == {c: 5 for c in range(1, 5)}
                free_paths = defaultdict(set)
                for (left, right), targets in path_sets.items():
                    if occupied.isdisjoint(targets):
                        free_paths[absolute(left[1] - right[1])].add(targets)
                assert {d: len(choices) for d, choices in free_paths.items()} == {0: 1, 1: 1, 2: 1}
                remaining = set().union(*(choices.pop() for choices in free_paths.values()))
                assert len(remaining) == 30
                checked_blocks += 1

            for a, b, c in combinations(labels, 3):
                pairs = ((a, b), (a, c), (b, c))
                if all(pair in path_sets for pair in pairs):
                    assert len({absolute(left[1]-right[1]) for left, right in pairs}) < 3
                    targets = set().union(*(path_sets[pair] for pair in pairs))
                    triple_control |= len(targets) == 30

    assert checked_blocks == 320 and triple_control
    print("Mixed paths: 320 oriented partner configurations; three disjoint available bins;")
    print("all distinct-K triples checked, with a collision-free triple control without a partner.")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def verify_quotient(matching, mixed, moving):
    assert all(value >= 0 for row in mixed + moving for value in row)
    assert list(zip(*moving)) == moving
    diagonal = [moving[j][j] for j in range(N)]
    assert sum(diagonal) == 30 and sum(x > 0 for x in diagonal) >= 7
    assert all(x % 2 == 0 and x <= 10 for x in diagonal)
    markers = [
        [j for j in range(N) if diagonal[j] == 2 and not (mixed[i][j] or mixed[i+2][j])]
        for i in range(2)
    ]
    assert any(a != b for a, b in product(*markers))
    for i, row in enumerate(mixed):
        matched = i < 2*matching
        assert sum(row) == 10 - matched
        for k, other in enumerate(mixed):
            expected = (20 - 5*matched) if i == k else (10 - 5*(matched and k == (i ^ 1)))
            assert dot(row, other) == expected
        for j, column in enumerate(moving):
            assert dot(row, column) + 3*row[j] + 5*matched*mixed[i ^ 1][j] == 50
    for i, row in enumerate(moving):
        assert sum(row) == 52 - sum(col[i] for col in mixed)
        for j, other in enumerate(moving):
            cross = sum(col[i]*col[j] for col in mixed)
            assert dot(row, other) + row[j] + 5*cross == 250 + 56*(i == j)


def reduction(matrix):
    """Return RREF pivot indices and the row operations acting on a target vector."""
    rows = [list(row) + [int(i == j) for j in range(N)] for i, row in enumerate(matrix)]
    pivots = []
    for col in range(N):
        top = len(pivots)
        pivot = next((i for i in range(top, N) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[top], rows[pivot] = rows[pivot], rows[top]
        inverse = pow(rows[top][col], -1, 5)
        rows[top] = [inverse*x % 5 for x in rows[top]]
        for i, row in enumerate(rows):
            if i != top and row[col]:
                rows[i] = [(x-row[col]*y) % 5 for x, y in zip(row, rows[top])]
        pivots.append(col)
    transform = [row[N:] for row in rows]
    for i in range(N):
        for j, column in enumerate(zip(*matrix)):
            assert dot(transform[i], column) % 5 == rows[i][j]
    return pivots, transform


def sparse_vectors():
    """Enumerate one representative per nonzero scalar orbit at weights one to five."""
    for weight in range(1, 6):
        tails = [
            (1, *tail) for tail in product(range(1, 5), repeat=weight-1)
            if (1 + dot(tail, tail)) % 5 == 0
        ]
        for support in combinations(range(N), weight):
            yield weight, support, tails


def lean_certificates():
    source = (ROOT / "code/Stage18Matched.lean").read_text()
    literal_lists = re.findall(r"^def matching([12]) : List Certificate := (\[.*?^\])",
                               source, flags=re.MULTILINE | re.DOTALL)
    assert len(literal_lists) == 2
    certificates = {}
    for matching, entries in literal_lists:
        for index, positions, columns in literal_eval(entries):
            key = int(matching), index
            assert key not in certificates
            certificates[key] = positions, columns
    return certificates


def check_quartics():
    expected = {}
    receipt = ROOT / "data/stage18/span-replay.txt"
    for line in receipt.read_text().splitlines():
        m, index, rank, cap, *counts = map(int, line.split())
        expected[m, index] = rank, cap, counts[:5]

    totals = defaultdict(Counter)
    accepted = defaultdict(list)
    checked = 0
    raw = Counter()
    without_inverse = Counter()
    certificates = lean_certificates()
    for matching in range(3):
        data = ROOT / f"data/stage13/all-{matching}.txt"
        for index, line in enumerate(data.read_text().splitlines(), 1):
            m, key, *entries = line.split()
            assert int(m) == matching and len(key) == 4*N and len(entries) == N*N
            mixed = [tuple(map(int, key[i:i+N])) for i in range(0, 4*N, N)]
            moving = [tuple(map(int, entries[i:i+N])) for i in range(0, N*N, N)]
            verify_quotient(matching, mixed, moving)
            b = [tuple((value-2*(i == j)) % 5 for j, value in enumerate(row))
                 for i, row in enumerate(moving)]
            pivots, transform = reduction(b)
            rank = len(pivots)
            raw[matching, rank] += 1
            if rank > 4:
                assert (matching, index) not in expected
                continue
            assert rank in (3, 4)
            assert all(dot(row, col) % 5 == 0 for row in mixed for col in zip(*b))
            cap = all(max(row) <= 2 for row in mixed[:2*matching])
            for row in mixed[:2*matching]:
                if max(row) <= 2:
                    assert Counter(row) == {0: 4, 1: 3, 2: 3}
            if cap and matching:
                positions, columns = certificates.pop((matching, index))
                assert len(positions) == len(columns) == rank
                assert columns == [[row[j] for row in b] for j in positions]
                padded = [row + [0]*(N-rank) for row in map(list, zip(*columns))]
                assert len(reduction(padded)[0]) == rank

            counts = [0]*5
            for weight, support, coefficients in sparse_vectors():
                if not coefficients:
                    continue
                restrictions = [tuple(row[i] for i in support) for row in transform]
                for values in coefficients:
                    if any(dot(row, values) % 5 for row in restrictions[rank:]):
                        continue
                    q = dict(zip(support, values))
                    if rank == 4:
                        form = sum(q.get(i, 0)*dot(row, values)
                                   for i, row in zip(pivots, restrictions)) % 5
                        if form:
                            if cap:
                                without_inverse[matching, weight] += 4
                            continue
                    # Multiplying the normalized vector by 1,2,3,4 preserves every test.
                    counts[weight-1] += 4

            assert expected.pop((matching, index)) == (rank, int(cap), counts)
            checked += 1
            if cap:
                accepted[matching, rank].append(index)
                totals[matching, rank].update(dict(enumerate(counts, 1)))

    assert not certificates and not expected and checked == 91 and sum(raw.values()) == 134
    expected_counts = {
        (1, 3): (7, [0, 0, 0, 12, 0]),
        (1, 4): (3, [0, 0, 0, 0, 8]),
        (2, 3): (4, [0, 0, 0, 0, 0]),
        (2, 4): (5, [0, 0, 0, 0, 0]),
    }
    for key, (num_matrices, histogram) in expected_counts.items():
        assert len(accepted[key]) == num_matrices
        assert [totals[key][w] for w in range(1, 6)] == histogram
        print(f"matching {key[0]}, rank {key[1]}: lines {accepted[key]}, weights 1-5 {histogram}")
    assert without_inverse[2, 4] or without_inverse[2, 5]
    print(f"All 134 integer matrices satisfy the identities; all {checked} eligible rows agree.")
    print("Independently checked each of the 19 Lean literal bases against the integer matrices.")
    print("Extra vectors if inverse form is omitted after the cap:", sorted(without_inverse.items()))


if __name__ == "__main__":
    check_mixed_paths()
    check_quartics()
