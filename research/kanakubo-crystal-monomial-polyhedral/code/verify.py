"""Independent integer/rational replay in longitudinal (single-index) coordinates."""
from collections import Counter
from fractions import Fraction
import argparse
import gzip
from itertools import combinations, product
import json
from pathlib import Path
from time import perf_counter


DIAGRAMS = {
    "B2": (2, [(0, 1, -1, -2)]),
    "F4": (4, [(0, 1, -1, -1), (1, 2, -1, -2), (2, 3, -1, -1)]),
}
E_EDGES = [(0, 2), (2, 3), (1, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
for rank in (6, 7, 8):
    DIAGRAMS[f"E{rank}"] = (rank, [(i, j, -1, -1) for i, j in E_EDGES if j < rank])


def add(form, other, multiple):
    result = Counter(dict(form))
    for p, value in other:
        result[p] += multiple * value
    return tuple(sorted((p, value) for p, value in result.items() if value))


class Word:
    def __init__(self, kind, permutation):
        self.rank, edges = DIAGRAMS[kind]
        self.colors = tuple(permutation)
        self.slot = {i: p for p, i in enumerate(self.colors)}
        self.rows = [{i: 2} for i in range(self.rank)]
        for i, j, a, b in edges:
            self.rows[i][j] = a
            self.rows[j][i] = b
        self.segment = []
        for p, color in enumerate(self.colors):
            interval = [(d, self.rows[color].get(self.colors[(p + d) % self.rank], 0))
                        for d in range(1, self.rank)]
            self.segment.append(tuple([(0, 1), *[(d, c) for d, c in interval if c], (self.rank, 1)]))

    def beta(self, p):
        assert p >= 0
        return tuple((p + d, c) for d, c in self.segment[p % self.rank])

    def location(self, p):
        layer, color = divmod(p, self.rank)
        return layer * self.rank + self.slot[color]

    def from_doubled_indices(self, form):
        return tuple(sorted((self.location(p), c) for p, c in form))

    def strings(self, form):
        columns = [[] for _ in self.colors]
        for p, c in form:
            columns[p % self.rank].append((p, c))
        for column in columns:
            rank = self.rank
            if column:
                values = dict(column)
                start = column[0][0] - rank
                stop = column[-1][0]
                prefix = 0
                scores = []
                for p in range(start, stop + 1, rank):
                    prefix += values.get(p, 0)
                    scores.append((p, prefix))
                peak = max(c for _, c in scores)
                if peak > 0:
                    lower = next(p for p, c in scores if c == peak)
                else:
                    lower = None
                if peak > prefix:
                    upper = next(p for p, c in reversed(scores) if c == peak)
                else:
                    upper = None
                yield lower, upper

    def highest(self, form):
        for _ in range(1000):
            p = next((upper for _, upper in self.strings(form) if upper is not None), None)
            if p is None:
                assert len(form) == 1 and form[0][1] == 1 and form[0][0] >= 0
                return form[0][0]
            prev = add(form, self.beta(p), 1)
            assert p in [lower for lower, _ in self.strings(prev)], (prev, form)
            form = prev
        raise AssertionError("raising trace exceeded the replay guard")


def check_finite(kind):
    rank, _ = DIAGRAMS[kind]
    word = Word(kind, range(rank))
    expected = {
        "B2": (4, 5),
        "F4": (26, 273, 1274, 52),
        "E6": (27, 78, 351, 2925, 351, 27),
        "E7": (133, 912, 8645, 365750, 27664, 1539, 56),
    }
    sizes = []
    transitions = 0
    for i, count in enumerate(expected[kind]):
        todo = [((i, 1),)]
        seen = set(todo)
        while todo:
            form = todo.pop()
            for p, c in form:
                assert p >= rank or c > 0
                if c > 0:
                    child = add(form, word.beta(p), -1)
                    if child not in seen:
                        seen.add(child)
                        todo.append(child)
                        assert len(seen) <= count
        for form in seen:
            for p, c in form:
                if c < 0:
                    assert add(form, word.beta(p - rank), 1) in seen
                    transitions += 1
        assert len(seen) == count
        sizes.append(len(seen))
    return sizes, transitions


def distances(root):
    distances = {root: 0}
    while len(distances) < 8:
        for i, j in E_EDGES:
            if i in distances and j not in distances:
                distances[j] = distances[i] + 1
            if j in distances and i not in distances:
                distances[i] = distances[j] + 1
    return distances


def check_cone(root, filename):
    levels = distances(root)
    word = Word("E8", sorted(levels, key=lambda i: (levels[i], i)))
    rank = word.rank
    end = 15 * rank

    def cut(form):
        return tuple((p, c) for p, c in form if p < end)

    def decode(form):
        result = word.from_doubled_indices(form)
        assert all(p >= 0 and c != 0 for p, c in result)
        assert len(result) == len(dict(result))
        return result


def e8_height_distributions():
    """Use the 240 Euclidean roots and direct division of the Weyl products."""
    doubled_roots = []
    for i, j in combinations(range(8), 2):
        for a, b in product((-2, 2), repeat=2):
            doubled_roots.append(tuple(a if k == i else b if k == j else 0 for k in range(8)))
    doubled_roots.extend(signs for signs in product((-1, 1), repeat=8) if signs.count(-1) % 2 == 0)
    positive = []
    for v in doubled_roots:
        # Solve for the coefficients of the Bourbaki simple roots, from e8
        # through e3, then use the e1 and e2 coordinates for alpha2/alpha3.
        n1 = v[7]
        tail = []
        carry = 0
        for j in range(6, 1, -1):
            total = v[j] + n1 + 2 * carry
            assert total % 2 == 0
            carry = total // 2
            tail.append(carry)
        b1, b2 = v[0] - n1, v[1] + n1 + 2 * carry
        assert (b1 + b2) % 4 == (b2 - b1) % 4 == 0
        coefficients = (n1, (b1 + b2) // 4, (b2 - b1) // 4, *reversed(tail))
        assert min(coefficients) >= 0 or max(coefficients) <= 0
        if min(coefficients) >= 0:
            positive.append(coefficients)
    assert len(set(positive)) == len(positive) == 120

    def multiply_factor(poly, exponent):
        result = poly + [0] * exponent
        for k, coefficient in enumerate(poly):
            result[k + exponent] -= coefficient
        return result

    distributions = {}
    for color in range(8):
        numerator = denominator = [1]
        for root in positive:
            if root[color]:
                height = sum(root)
                numerator = multiply_factor(numerator, height + root[color])
                denominator = multiply_factor(denominator, height)
        quotient = [0] * (len(numerator) - len(denominator) + 1)
        for h in range(len(quotient)):
            quotient[h] = numerator[h]
            for j, coefficient in enumerate(denominator):
                numerator[h + j] -= quotient[h] * coefficient
        assert not any(numerator)
        assert min(quotient) >= 0 and quotient == quotient[::-1]
        distributions[color + 1] = quotient
    return distributions

    with gzip.open(filename, "rt") as file:
        data = json.load(file)
    lifts = [decode(lift) for lift in data["lifts"]]
    generators = list(map(cut, lifts))
    assert len(set(generators)) == len(generators)
    known = set(generators) | {()}
    assert all(((p, 1),) in known for p in range(end))
    for p in range(rank):
        assert word.highest(((end + p, -1),)) == p
    for lift in lifts:
        assert all(p >= rank or c > 0 for p, c in lift)
        assert word.highest(lift) >= 0

    for raw_target, combination in data["combinations"]:
        target = decode(raw_target)
        assert target not in known
        value = ()
        for index, n, d in combination:
            assert 0 <= index < len(generators) and n > 0 and d > 0
            value = add(value, generators[index], Fraction(n, d))
        assert value == target
        known.add(target)

    image_count = 0
    for p in range(end - rank, end):
        assert cut(word.beta(p)) in known
    for form in generators:
        for p, c in form:
            if c > 0:
                target = cut(add(form, word.beta(p), -c))
            elif p >= rank:
                target = cut(add(form, word.beta(p - rank), -c))
            else:
                raise AssertionError("negative coefficient at a first occurrence")
            assert target in known, (root, p, c, target)
            image_count += 1

    # For every edge orientation, verify the rooted coordinate offsets on
    # every edge. The starting offset at the root is zero in this test.
    for bits in product((0, 1), repeat=len(E_EDGES)):
        edge_flags = {frozenset((i, j)): (i, j)[bit] for bit, (i, j) in zip(bits, E_EDGES)}
        delta = {root: 0}
        for child in word.colors[1:]:
            parent = next(i if j == child else j for i, j in E_EDGES
                          if child in (i, j) and min(levels[i], levels[j]) < levels[child])
            flag = int(edge_flags[frozenset((parent, child))] == child)
            delta[child] = delta[parent] + flag
        assert min(delta.values()) == 0
        for i, j in E_EDGES:
            target_gap = int(edge_flags[frozenset((i, j))] == j)
            reference_gap = int(levels[j] < levels[i])
            assert reference_gap + delta[j] == delta[i] + target_gap
    return len(generators), image_count, len(data["combinations"])


def check_orbit_log(root, filename, height_counts):
    """Cross-check a frontier log and replay its monomial witnesses."""
    levels = distances(root)
    word = Word("E8", sorted(levels, key=lambda i: (levels[i], i)))
    rank = word.rank
    with filename.open() as file:
        rows = [json.loads(line) for line in file]
    summary = rows[-1]
    assert summary["root"] == root + 1 and summary["total"] == sum(height_counts)
    packed = summary.get("middle_reflection", False)
    end = len(height_counts) // 2 + 1 if packed else len(height_counts)
    heights = [(row["height"], row["size"]) for row in rows if "height" in row]
    assert heights == list(enumerate(height_counts[:end]))
    if packed:
        assert summary["middle_reflection"] is True
        assert summary["lower_total"] == sum(height_counts[:end])
        assert word.highest(((15 * rank + word.slot[root], -1),)) == word.slot[root]

        def reverse(p):
            layer, slot = divmod(p, rank)
            return (15 - levels[word.colors[slot]] - layer) * rank + slot

        for color in range(rank):
            for layer in range(15 - levels[color]):
                p = layer * rank + word.slot[color]
                reflected = tuple(sorted((reverse(q), -c) for q, c in word.beta(p)))
                assert reflected == tuple((q, -c) for q, c in word.beta(reverse(p) - rank))

    coordinates = set()
    tails = set()
    for row in rows:
        if "form" not in row:
            continue
        lift = word.from_doubled_indices(row["form"])
        assert word.highest(lift) == word.slot[root]
        if "coord" in row:
            coordinate = word.slot[row["coord"]]
            assert tuple((p, c) for p, c in lift if c > 0) == ((coordinate, 1),)
            assert all(p >= rank and c == -1 for p, c in lift if c < 0)
            coordinates.add(row["coord"])
        else:
            tail = word.slot[row["tail"]]
            assert row["shift"] >= 0
            limit = 15 * rank
            image = tuple((p + row["shift"] * rank, c) for p, c in lift
                          if p + row["shift"] * rank < limit)
            target = tuple((p, c) for p, c in word.beta(limit - rank + tail) if p < limit)
            assert image == target
            tails.add(row["tail"])
    assert len(coordinates) == summary.get("coordinates", 0)
    assert len(tails) == summary.get("tail_forms", 0)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("B2", "F4", "E6", "E7", "E8"))
    parser.add_argument("--root", type=int, choices=range(1, 9))
    parser.add_argument("--data", type=Path, default=Path("data"))
    parser.add_argument("--orbit", action="store_true")
    parser.add_argument("--log", type=Path, help="check an alternate orbit log for a single E8 root")
    args = parser.parse_args()
    if args.log and not (args.case == "E8" and args.orbit and args.root):
        parser.error("--log requires E8 --orbit --root")
    start = perf_counter()
    if args.case == "E8":
        roots = [args.root] if args.root else range(1, 9)
        if args.orbit:
            with (args.data / "e8-dimensions.jsonl").open() as file:
                distribution = {row["seed"]: row["counts"] for row in map(json.loads, file)}
            assert distribution == e8_height_distributions()
        for root in roots:
            if args.orbit:
                suffix = "-levi" if root == 4 else ""
                filename = args.log or args.data / f"e8-orbit{root}{suffix}.jsonl"
                result = check_orbit_log(root - 1, filename, distribution[root])
            else:
                sizes = check_cone(root - 1, args.data / f"e8-root{root}.json.gz")
                result = {"case": "E8", "root": root, "generators": sizes[0],
                          "images": sizes[1], "identities": sizes[2]}
            print(json.dumps(result), flush=True)
    else:
        sizes, transitions = check_finite(args.case)
        print(json.dumps({"case": args.case, "sizes": sizes, "negative_edges": transitions}))
    print(json.dumps({"seconds": round(perf_counter() - start, 6)}))


if __name__ == "__main__":
    main()
