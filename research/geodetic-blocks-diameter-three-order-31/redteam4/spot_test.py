"""Enumerate small unpruned completions and independently count the order-30 root domain."""

from collections import Counter
import itertools
from pathlib import Path
import subprocess
import tarfile


def rooted_trees(order):
    """Deduplicate all valid plane-tree depth words by unordered child codes."""
    def words(word):
        if len(word) == order:
            yield word
        else:
            for depth in range(1, min(3, word[-1] + 1) + 1):
                yield from words(word + (depth,))

    found = {}
    for depths in words((0,)):
        code, parents = decode(depths)
        degree = depths.count(1)
        if order >= 10 and max(depths) != 3:
            continue
        if 2 <= degree <= (order - 2) // 2:
            found.setdefault(code, (depths, parents))
    return found


def decode(depths):
    stack = []
    children = [[] for _ in depths]
    parents = []
    for vertex, depth in enumerate(depths):
        stack = stack[:depth]
        if vertex:
            parents.append(stack[-1])
            children[stack[-1]].append(vertex)
        stack.append(vertex)

    def shape(vertex):
        return tuple(sorted(shape(child) for child in children[vertex]))

    return shape(0), parents


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def diameter_three_block(rows):
    order = len(rows)
    eccentricities = [0] * order
    for v in range(order):
        for u in range(v):
            if rows[u] >> v & 1:
                length = 1
            else:
                two = (rows[u] & rows[v]).bit_count()
                if two == 1:
                    length = 2
                elif two > 1:
                    return None
                else:
                    # No edge or length-two path exists. These walks are simple paths.
                    if sum((rows[x] & rows[v]).bit_count() for x in bits(rows[u])) != 1:
                        return None
                    length = 3
            eccentricities[u] = max(eccentricities[u], length)
            eccentricities[v] = max(eccentricities[v], length)
    if max(eccentricities) != 3:
        return None

    for cut in range(order):
        unseen = ((1 << order) - 1) ^ (1 << cut)
        frontier = unseen & -unseen
        while frontier:
            unseen ^= frontier
            reach = 0
            for vertex in bits(frontier):
                reach |= rows[vertex]
            frontier = reach & unseen
        if unseen:
            return None
    return tuple(eccentricities)


def brute_completions(depths, parents):
    """Check all same-depth edge sets, using direct length counts and vertex deletion."""
    order = len(depths)
    root_degree = depths.count(1)
    rows = [0] * order
    for child, parent in enumerate(parents, 1):
        rows[child] |= 1 << parent
        rows[parent] |= 1 << child
    optional = [(u, v) for u, v in itertools.combinations(range(1, order), 2)
                if depths[u] == depths[v]]
    by_maximum = Counter()
    # Gray-code traversal updates one edge between consecutive full graphs.
    for index in range(1 << len(optional)):
        if index:
            u, v = optional[(index & -index).bit_length() - 1]
            rows[u] ^= 1 << v
            rows[v] ^= 1 << u
        degrees = [row.bit_count() for row in rows]
        if min(degrees) != root_degree:
            continue
        ecc = diameter_three_block(rows)
        if ecc is not None:
            assert ecc == (3,) * order, (depths, rows, ecc)
            by_maximum[max(degrees)] += 1
    return by_maximum, 1 << len(optional)


def program_counts(binary, mode, n, lo, hi):
    data = subprocess.check_output(
        [str(binary), str(n), "3", str(lo), str(hi), "0", "0", "1", mode], text=True)
    records = {}
    done = None
    for line in data.splitlines():
        case, *fields = line.split("\t")
        if case == "tree":
            _, word, _, _, matches = fields
            code, _ = decode(tuple(map(int, word)))
            assert code not in records
            records[code] = int(matches)
        elif case == "done":
            done = int(fields[11])
        else:
            assert case == "graph"
    assert done == sum(records.values())
    return records


def small_orders(work):
    totals = Counter()
    for order in range(6, 11):
        trees = rooted_trees(order)
        checked = {code: brute_completions(*tree) for code, tree in trees.items()}
        for minimum, maximum in ((2, order - 1), (2, 3), (2, 4), (3, order - 1)):
            expected = {}
            for code, (depths, parents) in trees.items():
                tree_degrees = [parents.count(vertex) + (vertex != 0)
                                for vertex in range(order)]
                if max(depths) == 3 and minimum <= tree_degrees[0] <= maximum:
                    if max(tree_degrees) <= maximum:
                        accepted, _ = checked[code]
                        expected[code] = sum(count for degree, count in accepted.items()
                                             if degree <= maximum)
            for method, mode in (("primary", "centered-fast-audit"), ("independent", "audit")):
                actual = program_counts(work / method, mode, order, minimum, maximum)
                assert actual == expected, (method, order, minimum, maximum,
                                            actual.items() ^ expected.items())
            totals["tree-configurations"] += len(expected)
        assignments = sum(tried for _, tried in checked.values())
        solutions = sum(sum(accepted.values()) for accepted, _ in checked.values())
        print("Order", order, "trees", len(trees), "assignments", assignments,
              "rooted labelled matches", solutions, flush=True)
        totals.update(trees=len(trees), assignments=assignments, matches=solutions)
    print("Small-order totals:", dict(totals), flush=True)


def branch_types(n):
    def partitions(remainder, least=1):
        if remainder == 0:
            yield ()
        for size in range(least, remainder + 1):
            for tail in partitions(remainder - size, size):
                yield (size,) + tail

    for size in range(1, n - 2):
        for stars in partitions(size - 1):
            yield size, bool(stars and max(stars) > 1)


def degree_counts(n):
    # Process each distinct branch type once. Increasing weight supports repeated
    # copies of the current type. The flag distinguishes height three from two.
    maximum = (n - 2) // 2
    table = Counter({(0, 0, False): 1})
    for size, long_branch in branch_types(n):
        for weight in range(size, n):
            for degree in range(1, maximum + 1):
                for tall in (False, True):
                    count = table[weight - size, degree - 1, tall]
                    if count:
                        table[weight, degree, tall or long_branch] += count
    return {degree: table[n - 1, degree, True] for degree in range(3, maximum + 1)}


def archive_histogram(path):
    counts = Counter()
    with tarfile.open(path, "r|gz") as archive:
        for member in archive:
            if not member.name.endswith(".tsv"):
                continue
            with archive.extractfile(member) as stream:
                for line in stream:
                    if line.startswith(b"tree\t"):
                        _, _, word, _, _, _ = line.split(b"\t")
                        counts[word.count(b"1")] += 1
    return dict(counts)


def published_subdivision_fixture():
    # Frasser–Vostrov (2020), Fig. 6. The ticks in the upper diagram mark
    # the six edges to subdivide. The lower diagram describes the base graph.
    marked = [(12, 4), (12, 13), (6, 5), (6, 2), (9, 3), (9, 8)]
    unmarked = [(12, 6), (6, 9), (9, 12), (5, 10), (11, 8), (13, 7),
                (1, 4), (1, 3), (1, 2)]
    unmarked.extend(itertools.pairwise((4, 13, 10, 3, 8, 7, 2, 5, 11, 4)))

    def adjacency(order, edges):
        rows = [0] * order
        for u, v in edges:
            rows[u - 1] |= 1 << (v - 1)
            rows[v - 1] |= 1 << (u - 1)
        return rows

    base = adjacency(13, unmarked + marked)
    assert min(row.bit_count() for row in base) == 3
    for u, v in itertools.combinations(range(13), 2):
        if not (base[u] >> v & 1):
            assert (base[u] & base[v]).bit_count() == 1
    split = [(u, v) for i, (a, b) in enumerate(marked, 14) for u, v in ((a, i), (i, b))]
    subdivided = adjacency(19, unmarked + split)
    assert min(row.bit_count() for row in subdivided) == 2
    assert diameter_three_block(subdivided) == (3,) * 19
    print("Frasser–Vostrov Fig. 6: base n=13, delta=3, diameter=2;",
          "marked subdivision n=19, delta=2, diameter=3, geodetic and 2-connected.")


if __name__ == "__main__":
    published_subdivision_fixture()
    small_orders(Path(".scratch/redteam4"))
    counts = degree_counts(30)
    for method in ("primary", "independent"):
        assert archive_histogram(Path(f"stage4/{method}30.tar.gz")) == counts, method
    print("Order-30 root counts by degree, matched both archives:", counts)
    print("Total:", sum(counts.values()))
