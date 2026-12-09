"""Exact marked-block matrices for integral symmetrized shuffling operators."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for part in range(min(n, n if cap is None else cap), 0, -1):
        for rest in partitions(n - part, part):
            yield (part, *rest)


@cache
def pairs(n, ordered=False):
    return tuple((permutations if ordered else combinations)(range(n), 2))


@cache
def signatures(n, a, b, ordered):
    """Integer vectors counting placements of the one or two marked blocks.

    b=0 denotes one marked block. Otherwise the two marked blocks are labeled
    and disjoint. The coordinates on the outer tuple are pairs of ranks.
    """
    pair_index = {pair: j for j, pair in enumerate(pairs(n, ordered))}
    ranks = pairs(a, True) if not b else tuple(product(range(a), range(b)))
    if not b and not ordered:
        ranks = pairs(a)
    vectors = [[0] * len(pair_index) for _ in ranks]
    positions = range(n)
    for first in combinations(positions, a):
        if not b:
            for vector, (r, s) in zip(vectors, ranks):
                vector[pair_index[first[r], first[s]]] += 1
            continue
        remaining = sorted(set(positions).difference(first))
        for second in combinations(remaining, b):
            for vector, (r, s) in zip(vectors, ranks):
                i, j = first[r], second[s]
                vector[pair_index[(i, j) if ordered else (min(i, j), max(i, j))]] += 1
    return tuple(tuple(vector) for vector in vectors)


def binomial_signatures(n, a, b, ordered):
    """An independent entrywise binomial count of those same placements."""
    ranks = pairs(a, ordered) if not b else tuple(product(range(a), range(b)))
    vectors = [[] for _ in ranks]
    for i, j in pairs(n, ordered):
        for vector, (r, s) in zip(vectors, ranks):
            if not b:
                x, y = sorted((i, j))
                u, v = sorted((r, s))
                count = 0 if (i < j) != (r < s) else (
                    choose(x, u) * choose(y-x-1, v-u-1) * choose(n-y-1, a-v-1)
                )
            else:
                count = marked_two(n, a, b, i, j, r, s)
                if not ordered:
                    count += marked_two(n, a, b, j, i, r, s)
            vector.append(count)
    return tuple(tuple(vector) for vector in vectors)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def marked_two(n, a, b, i, j, r, s):
    if i > j:
        return marked_two(n, b, a, j, i, s, r)
    gaps = i, j-i-1, n-j-1
    count = 0
    for first_middle in range(a-r):
        first = r, first_middle, a-r-1-first_middle
        first_count = prod(choose(g, x) for g, x in zip(gaps, first))
        if not first_count:
            continue
        for second_left in range(s+1):
            second = second_left, s-second_left, b-s-1
            count += first_count * prod(
                choose(g-x, y) for g, x, y in zip(gaps, first, second)
            )
    return count


def matrix(shape, ordered=False, build=signatures):
    n = sum(shape)
    mult = factorial_multiplicity(shape)
    counts = Counter(shape)
    types = Counter()
    for a, copies in counts.items():
        if a >= 2:
            types[a, 0] = copies
    block_pairs = pairs(len(shape), ordered)
    types.update((shape[i], shape[j]) for i, j in block_pairs)
    dimension = len(pairs(n, ordered))
    out = [[0] * dimension for _ in range(dimension)]
    block_factorial = prod(factorial(part) for part in shape)
    for (a, b), multiplicity in types.items():
        marked = factorial(a) * factorial(b)
        fill_count = factorial(n-a-b) * marked // block_factorial
        weight = multiplicity * fill_count ** 2
        for v in build(n, a, b, ordered):
            for i, vi in enumerate(v):
                if vi:
                    for j in range(i+1):
                        out[i][j] += weight * vi * v[j]
    for i in range(dimension):
        for j in range(i+1):
            out[i][j], remainder = divmod(out[i][j], mult)
            assert remainder == 0
            out[j][i] = out[i][j]
    return out


def factorial_multiplicity(shape):
    return prod(factorial(m) for m in Counter(shape).values())


def set_partition_pairs(n):
    """Generate each set partition once by adjoining its greatest element."""
    families = {(): [()]}
    for i in range(n):
        extensions = {}
        for blocks_list in families.values():
            for blocks in blocks_list:
                for j in range(len(blocks)+1):
                    if j == len(blocks):
                        new = (*blocks, (i,))
                    else:
                        new = (*blocks[:j], (*blocks[j], i), *blocks[j+1:])
                    shape = tuple(sorted(map(len, new), reverse=True))
                    extensions.setdefault(shape, []).append(new)
        families = extensions
    return {
        shape: [tuple(pair for block in blocks for pair in combinations(block, 2))
                for blocks in blocks_list]
        for shape, blocks_list in families.items()
    }


def brute_matrices(n, ordered):
    indexing = {pair: k for k, pair in enumerate(pairs(n, ordered))}
    dimension = len(indexing)
    families = set_partition_pairs(n)
    matrices = {shape: [[0]*dimension for _ in range(dimension)] for shape in families}
    for w in permutations(range(n)):
        images = [indexing[(w[i], w[j]) if ordered else tuple(sorted((w[i], w[j])))]
                  for i, j in indexing]
        for shape, block_edges in families.items():
            coefficient = sum(all(w[i] < w[j] for i, j in edges) for edges in block_edges)
            for column, row in enumerate(images):
                matrices[shape][row][column] += coefficient
    return matrices


def project_scaled(n, vector):
    """Return (n-1)(n-2) times the orthogonal projection to zero vertex sums."""
    vertex_sums = [0]*n
    for (i, j), entry in zip(pairs(n), vector):
        vertex_sums[i] += entry
        vertex_sums[j] += entry
    total = sum(vertex_sums)
    return [(n-1)*((n-2)*entry-vertex_sums[i]-vertex_sums[j])+total
            for (i, j), entry in zip(pairs(n), vector)]


def wedge_project_scaled(n, row):
    divergence = [0]*n
    for (i, j), entry in zip(pairs(n), row):
        divergence[i] += entry
        divergence[j] -= entry
    return [n*entry-divergence[i]+divergence[j] for (i, j), entry in zip(pairs(n), row)]


def alternating_block(n, ordered_matrix):
    """Restrict the ordered-pair operator to antisymmetric pairs."""
    indexing = {pair: j for j, pair in enumerate(pairs(n, True))}
    return [
        [ordered_matrix[indexing[i, j]][indexing[k, l]]
         - ordered_matrix[indexing[i, j]][indexing[l, k]]
         for k, l in pairs(n)]
        for i, j in pairs(n)
    ]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def apply(matrix, vector):
    return [dot(row, vector) for row in matrix]


def witness(a, b, n=None):
    """Find a commutator entry, projecting the input for the Specht test."""
    for i, (arow, brow) in enumerate(zip(a, b)):
        row = [dot(arow, bc)-dot(brow, ac) for ac, bc in zip(a, b)]
        if n is not None:
            row = project_scaled(n, row)
        for j, entry in enumerate(row):
            if entry:
                return i, j, entry
    return None


def families(shape):
    if len(shape) == 1 or shape[0] == 1:
        return 0
    return int(shape[1] == 1) + 2 * int(shape[0] == 2)


def characteristic(matrix, limit=None):
    """Newton identities over Z, using exact matrix powers."""
    d = len(matrix)
    characteristic = [1]
    traces = []
    power = matrix
    for k in range(1, (limit if limit is not None else d)+1):
        traces.append(sum(power[i][i] for i in range(d)))
        coefficient, remainder = divmod(
            -sum(characteristic[k-i]*traces[i-1] for i in range(1, k+1)), k
        )
        assert remainder == 0
        characteristic.append(coefficient)
        if k != (limit if limit is not None else d):
            power = [[dot(row, col) for col in matrix] for row in power]
    return characteristic
