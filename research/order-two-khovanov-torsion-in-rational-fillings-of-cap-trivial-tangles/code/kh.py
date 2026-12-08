"""Small exact even Khovanov calculator using the signed Frobenius cube."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from heapq import heapify, heappop, heappush


class Partition:
    def __init__(self, size=0):
        self.parents = list(range(size))

    def root(self, i):
        while self.parents[i] != i:
            self.parents[i] = self.parents[self.parents[i]]
            i = self.parents[i]
        return i

    def join(self, i, j):
        self.parents[self.root(j)] = self.root(i)


@dataclass(frozen=True)
class Diagram:
    # PD tuples start at an underpass and run counterclockwise, labels are zero-based.
    pd: tuple
    signs: tuple
    circles: int = 0


def atlas_diagram(pd):
    """Knot Atlas edge labels follow the given orientation around a single knot."""
    pd = tuple(tuple(a - 1 for a in c) for c in pd)
    size = 2 * len(pd)
    assert all((a + 1) % size == c for a, _, c, _ in pd)
    assert all((b + 1) % size == d or (d + 1) % size == b for _, b, _, d in pd)
    signs = tuple(1 if (d + 1) % size == b else -1 for _, b, _, d in pd)
    return Diagram(pd, signs)


def labels(diagram, state):
    pd = diagram.pd
    edges = 2 * len(pd) + diagram.circles
    parts = Partition(edges)
    for k, (a, b, c, d) in enumerate(pd):
        if state >> k & 1:
            parts.join(a, d)
            parts.join(b, c)
        else:
            parts.join(a, b)
            parts.join(c, d)
    ids = {}
    return tuple(ids.setdefault(parts.root(a), len(ids)) for a in range(edges)), len(ids)


def edge_action(old, new):
    # Old and new numbers may differ even on circles disjoint from the saddle.
    forward = defaultdict(set)
    backward = defaultdict(set)
    for a, b in zip(old, new):
        forward[a].add(b)
        backward[b].add(a)
    common = tuple((a, next(iter(bs))) for a, bs in forward.items()
                   if len(bs) == 1 and len(backward[next(iter(bs))]) == 1)
    splits = [(a, tuple(sorted(bs))) for a, bs in forward.items() if len(bs) == 2]
    merges = [(b, tuple(sorted(aa))) for b, aa in backward.items() if len(aa) == 2]
    assert len(merges) + len(splits) == 1
    if splits:
        a, (b, c) = splits[0]
        return common, a, b, c, True
    b, (a, c) = merges[0]
    return common, a, b, c, False


def cube(diagram, reduced):
    n = len(diagram.pd)
    pos = diagram.signs.count(1)
    neg = n - pos
    resolutions = [labels(diagram, state) for state in range(1 << n)]
    chain = defaultdict(int)
    bases = []
    for state, (_, count) in enumerate(resolutions):
        i = state.bit_count() - neg
        shift = i + pos - neg + count + reduced
        basis = [None] * (1 << count)
        # Bit set denotes X. The marked arc 0 always lies on circle 0.
        for mask in range(int(reduced), 1 << count, 1 + reduced):
            j = shift - 2 * mask.bit_count()
            basis[mask] = (j, chain[i, j])
            chain[i, j] += 1
        bases.append(basis)

    matrices = defaultdict(dict)
    for state, (old, _) in enumerate(resolutions):
        i = state.bit_count() - neg
        for k in range(n):
            bit = 1 << k
            if state & bit:
                continue
            target = state | bit
            common, a, b, c, split = edge_action(old, resolutions[target][0])
            sign = (-1) ** (state & (bit - 1)).bit_count()
            for mask, item in enumerate(bases[state]):
                if item is None:
                    continue
                j, column = item
                mapped = sum(((mask >> u) & 1) << v for u, v in common)
                if split:
                    outputs = ((mapped | 1 << b | 1 << c,) if mask >> a & 1
                               else (mapped | 1 << b, mapped | 1 << c))
                else:
                    value = ((mask >> a) & 1) + ((mask >> c) & 1)
                    if value == 2:
                        continue
                    outputs = (mapped | value << b,)
                entries = matrices[i, j].setdefault(column, {})
                for out in outputs:
                    j_out, row = bases[target][out]
                    assert j_out == j
                    entries[row] = sign
    return dict(chain), dict(matrices)


def check_chain(matrices):
    for (i, j), matrix in matrices.items():
        next_matrix = matrices.get((i + 1, j), {})
        for column in matrix.values():
            product = Counter()
            for middle, a in column.items():
                for row, b in next_matrix.get(middle, {}).items():
                    product[row] += a * b
            assert not any(product.values()), (i, j)


def rank_mod_two(matrix):
    pivots = {}
    for column in matrix.values():
        vector = sum(1 << row for row, value in column.items() if value % 2)
        while vector:
            pivot = vector.bit_length()
            if pivot not in pivots:
                pivots[pivot] = vector
                break
            vector ^= pivots[pivot]
    return len(pivots)


def smith(matrix, cancelled_rows=None):
    """Smith diagonal via sparse unit pivots and Euclidean row/column steps."""
    cols = {c: dict(entries) for c, entries in matrix.items() if entries}
    rows = defaultdict(dict)
    for c, entries in cols.items():
        for r, value in entries.items():
            rows[r][c] = value

    col_heap = [(len(entries), c, 0) for c, entries in cols.items()]
    row_heap = [(len(entries), r, 0) for r, entries in rows.items()]
    heapify(col_heap)
    heapify(row_heap)
    col_version = dict.fromkeys(cols, 0)
    row_version = dict.fromkeys(rows, 0)
    dirty_cols = set()
    dirty_rows = set()

    def set_entry(c, r, value):
        dirty_cols.add(c)
        dirty_rows.add(r)
        if value:
            cols.setdefault(c, {})[r] = value
            rows[r][c] = value
        else:
            cols[c].pop(r)
            rows[r].pop(c)
            if not cols[c]:
                del cols[c]
            if not rows[r]:
                del rows[r]

    def add_col(to, source, times):
        if times:
            for r, value in cols[source].items():
                set_entry(to, r, cols.get(to, {}).get(r, 0) + times * value)

    def add_row(to, source, times):
        if times:
            for c, value in rows[source].items():
                set_entry(c, to, rows.get(to, {}).get(c, 0) + times * value)

    def sample(heap, versions, axes):
        chosen = []
        while heap and len(chosen) < 3:
            degree, index, version = heappop(heap)
            if versions.get(index) == version and index in axes:
                chosen.append((degree, index, version))
        for item in chosen:
            heappush(heap, item)
        return chosen

    def refresh():
        version = len(diagonal)
        for heap, versions, axes, dirty in (
            (col_heap, col_version, cols, dirty_cols),
            (row_heap, row_version, rows, dirty_rows),
        ):
            for index in dirty:
                if index in axes:
                    versions[index] = version
                    heappush(heap, (len(axes[index]), index, version))
                else:
                    versions.pop(index, None)
            dirty.clear()
            if len(heap) > 4 * len(axes):
                heap[:] = [(len(entries), index, versions[index])
                           for index, entries in axes.items()]
                heapify(heap)

    diagonal = []
    while cols:
        col_sample = sample(col_heap, col_version, cols)
        row_sample = sample(row_heap, row_version, rows)
        leaves = [(c, r) for degree, c, _ in col_sample if degree == 1
                  for r, value in cols[c].items() if abs(value) == 1]
        leaves += [(c, r) for degree, r, _ in row_sample if degree == 1
                   for c, value in rows[r].items() if abs(value) == 1]
        if leaves:
            c, r = leaves[0]
        else:
            candidates = {(c, r) for _, c, _ in col_sample for r in cols[c]}
            candidates.update((c, r) for _, r, _ in row_sample for c in rows[r])
            c, r = min(candidates, key=lambda cr: (
                abs(cols[cr[0]][cr[1]]), (len(cols[cr[0]]) - 1) * (len(rows[cr[1]]) - 1),
                cr,
            ))
        pivot = cols[c][r]
        if abs(pivot) == 1:
            if cancelled_rows is not None:
                cancelled_rows.add(r)
            for other, value in tuple(rows[r].items()):
                if other != c:
                    add_col(other, c, -value * pivot)
            for other in tuple(cols[c]):
                set_entry(c, other, 0)
            diagonal.append(1)
            refresh()
            continue
        # Later row operations may involve surviving target coordinates.
        cancelled_rows = None
        while True:
            pivot = cols[c][r]
            for other in tuple(rows[r]):
                if other != c:
                    add_col(other, c, -(rows[r][other] // pivot))
                    if other in rows[r]:
                        c = other
                        break
            else:
                for other in tuple(cols[c]):
                    if other != r:
                        add_row(other, r, -(cols[c][other] // pivot))
                        if other in cols[c]:
                            r = other
                            break
                else:
                    # An isolated pivot must also divide the rest of the matrix.
                    if abs(pivot) == 1:
                        break
                    bad = next((s for s, row in rows.items()
                                if any(v % pivot for v in row.values())), None)
                    if bad is None:
                        break
                    add_row(r, bad, 1)
        diagonal.append(abs(pivot))
        set_entry(c, r, 0)
        refresh()
    return diagonal


def homology(diagram, reduced=False, check=False):
    chain, matrices = cube(diagram, reduced)
    if check:
        check_chain(matrices)
    ranks = {}
    cancelled = {}
    for degree, matrix in sorted(matrices.items()):
        i, j = degree
        d2 = rank_mod_two(matrix)
        prior = cancelled.pop((i - 1, j), ())
        cancelled[degree] = set()
        # A previous unit pivot expresses its outgoing column as an integral
        # combination of the others, by the chain identity.
        active = {column: entries for column, entries in matrix.items() if column not in prior}
        diagonal = smith(active, cancelled[degree])
        assert d2 == sum(x % 2 for x in diagonal), (degree, diagonal, d2)
        ranks[degree] = (len(diagonal), d2, tuple(x for x in diagonal if x > 1))
    groups = []
    for (i, j), dimension in sorted(chain.items()):
        incoming = ranks.get((i - 1, j), (0, 0, ()))
        outgoing = ranks.get((i, j), (0, 0, ()))
        free = dimension - incoming[0] - outgoing[0]
        mod_two = dimension - incoming[1] - outgoing[1]
        assert 0 <= free <= mod_two
        if mod_two or incoming[2]:
            groups.append((i, j, free, incoming[2], mod_two))
    return groups, sum(chain.values())


def totals(groups):
    return {
        "rational": sum(row[2] for row in groups),
        "mod2": sum(row[4] for row in groups),
        "two_primary_factors": sum(d % 2 == 0 for row in groups for d in row[3]),
    }


def jones_determinant(groups):
    """Absolute evaluation of the reduced graded Euler characteristic at q=i."""
    parity = groups[0][1] % 2
    return abs(sum((-1) ** ((i + (j - parity) // 2) & 1) * free
                   for i, j, free, _, _ in groups))

def mod_two_homology(diagram, reduced):
    chain, matrices = cube(diagram, reduced)
    ranks = {degree: rank_mod_two(matrix) for degree, matrix in matrices.items()}
    homology = {(i, j): dimension - ranks.get((i - 1, j), 0) - ranks.get((i, j), 0)
                for (i, j), dimension in chain.items()}
    euler = Counter()
    for (i, j), dimension in chain.items():
        euler[j] += (-1) ** (i & 1) * dimension
    return sum(homology.values()), sum(chain.values()), sum(map(abs, euler.values()))
