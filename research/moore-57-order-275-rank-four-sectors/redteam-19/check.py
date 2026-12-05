#!/usr/bin/env python3
"""Independent rank-four audit using a principal-coordinate inverse form."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path

F = range(5)
N = range(10)
ROOTS = {value: tuple(x for x in F if x*x % 5 == value) for value in (0, 1, 4)}


def dot(left, right):
    return sum(x*y for x, y in zip(left, right))


def apply(matrix, vector):
    return tuple(dot(row, vector) % 5 for row in matrix)


def eliminate(matrix, width):
    rows = [list(row) for row in matrix]
    pivots = []
    for col in range(width):
        head = len(pivots)
        pivot = next((i for i in range(head, len(rows)) if rows[i][col] % 5), None)
        if pivot is None:
            continue
        rows[head], rows[pivot] = rows[pivot], rows[head]
        norm = pow(rows[head][col] % 5, -1, 5)
        rows[head] = [x*norm % 5 for x in rows[head]]
        for i, row in enumerate(rows):
            if i != head and row[col] % 5:
                rows[i] = [(x-row[col]*y) % 5 for x, y in zip(row, rows[head])]
        pivots.append(col)
    return rows, pivots


def cut(vector, axes):
    return tuple(vector[i] for i in axes)


def principal_coordinates(block):
    for axes in combinations(N, 4):
        small = [cut(block[i], axes) for i in axes]
        augmented = [row + tuple(int(i == j) for j in range(4)) for i, row in enumerate(small)]
        reduced, pivots = eliminate(augmented, 4)
        if len(pivots) == 4:
            inverse = [row[4:] for row in reduced]
            break
    else:
        raise AssertionError("no invertible principal block")
    columns = [cut(row, axes) for row in block]
    image = {apply(columns, apply(inverse, key)) for key in product(F, repeat=4)}
    assert len(image) == 625
    assert all(tuple(row) in image for row in block)
    return axes, inverse, image


def charts_by_moment():
    # Evaluate all 125 polynomial functions with fixed c(0)=0. Translation
    # permutes each difference histogram and preserves the square sum.
    table = {}
    for a, p, ell in product(F, repeat=3):
        values = [(a*s**3+p*s*s+ell*s) % 5 for s in F]
        m = -dot(values, values) % 5
        counts = []
        for step in (1, 2):
            hist = Counter()
            if a or p:
                for s in F:
                    difference = values[(s+step) % 5] - values[s]
                    hist[difference*pow(step, -1, 5) % 5] += 1
            counts.extend(hist[r] for r in F)
        pair = tuple(counts)
        assert table.setdefault((a, m), pair) == pair
    assert sorted(table) == [(a, m) for a, m in product(F, repeat=2) if a or m in ROOTS]
    return table


def ledger():
    for edges, expected in enumerate((45, 50, 39)):
        lines = Path(f"data/stage13/all-{edges}.txt").read_text().splitlines()
        assert len(lines) == expected
        for line_num, line in enumerate(lines, 1):
            _, mixed, *entries = line.split()
            assert len(mixed) == 40 and len(entries) == 100
            v = [tuple(map(int, mixed[i:i+10])) for i in range(0, 40, 10)]
            c = [tuple(map(int, entries[i:i+10])) for i in range(0, 100, 10)]
            b = [tuple((c[i][j]-2*(i == j)) % 5 for j in N) for i in N]
            _, pivots = eliminate(b, 10)
            assert all(c[i][j] == c[j][i] for i in N for j in N)
            assert all(dot(b[i], b[j]) % 5 == 0 for i in N for j in N)
            assert all(apply(b, row) == (0,)*10 for row in v)
            if len(pivots) == 4 and all(max(row) <= 2 for row in v[:2*edges]):
                yield edges, line_num, v, b, max(c[i][i] for i in N)


def check():
    table = charts_by_moment()
    mixed_results = ["edges matrix row1_label mixed_pass all_rows_in_image"]
    scans = ["edges matrix row1_label cubics quadratics profile_125 profile_85 chart_pairs"]
    survivors = set()
    rejected = []
    for edges, line, v, b, diagonal in ledger():
        axes, inverse, vectors = principal_coordinates(b)
        for label in (2, 3):
            indices = (1, label, 4, 5-label)
            weighted = {d: tuple(d*x % 5 for x in row) for d, row in zip(indices, v)}
            passes = all(tuple((x-y) % 5 for x, y in zip(weighted[1], w)) in vectors
                         for w in weighted.values())
            rows_in = all(row in vectors for row in v)
            mixed_results.append(f"{edges} {line} {label} {int(passes)} {int(rows_in)}")
            if not passes:
                rejected.append((edges, line, label))
                target = tuple((x-4*y) % 5 for x, y in zip(v[0], v[2]))
                functional = (1, 0, 0, 0, 0, 0, 1, 4, 0, 0)
                assert apply(b, functional) == (0,)*10 and dot(functional, target) % 5 == 2
                continue
            assert rows_in

            def norm(vector):
                short = cut(vector, axes)
                return dot(short, apply(inverse, short)) % 5

            counts = Counter()
            quadratics = 0
            rows = dict(zip(indices, v))
            for a in vectors:
                active = [i for i in N if a[i]]
                inactive = [i for i in N if not a[i]]
                for m in vectors:
                    if any(m[i] not in ROOTS for i in inactive):
                        continue
                    q = sum(m[i] != 0 for i in inactive)
                    if len(active) + q < 5:
                        continue
                    bins = tuple(map(sum, zip(*(table[key] for key in zip(a, m)))))
                    if bins[:5] != bins[5:] or set(bins) - {0, 5, 10}:
                        continue
                    if not active and not any(
                        apply(b, root) == (0,)*10 for root in product(*(ROOTS[x] for x in m))
                    ):
                        continue
                    d125 = int(diagonal <= 8 and norm(m) == 4)
                    d85 = {d for d in range(1, 5) if norm(tuple(
                        (m[i]-2*d*a[i]-2*d*d*rows[d][i]) % 5 for i in N
                    )) == 0}
                    if not active:
                        quadratics += 1
                        assert q == 5 and len(set(m)-{0}) == 1
                        assert d125 == (edges == 2)
                        if edges == 2:
                            assert d85 in (set(indices[:2]), set(indices[2:]))
                    if d125 or d85:
                        survivors.add((len(active), q))
                    counts[len(active), q, d125, len(d85)] += 1
            assert quadratics == 2
            scans.extend(" ".join(map(str, (edges, line, label, *key, count)))
                         for key, count in sorted(counts.items()))
    assert rejected == [(1, 31, 2), (1, 31, 3)]
    assert survivors == {(0, 5), (6, 3), (7, 3), (8, 0), (8, 1), (8, 2),
                         (9, 0), (9, 1), (10, 0)}
    transcript = mixed_results + scans
    assert transcript == Path("data/stage19/degree-three.txt").read_text().splitlines()
    print(f"Matched {len(transcript)} transcript lines from 134 ledger matrices.")
    print("Both labelings reject only one matrix:", rejected)
    print("Surviving (cubic, quadratic) counts:", sorted(survivors))
    print("Every retained matrix-labeling has two all-quadratic moment vectors.")
    print("The 125 norm test accepts both moments only at two edges.")
    print("At two edges each moment has exactly one matching edge as its 85 indices.")


if __name__ == "__main__":
    check()
