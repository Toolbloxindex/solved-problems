"""Check the frozen cut complexes and the reduced e-action on connected sums."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compute import ROOT, digest


def add(column, target, coefficient, p):
    value = (column.get(target, 0) + coefficient) % p
    if value:
        column[target] = value
    else:
        column.pop(target, None)


def rank(columns, p):
    pivots = {}
    for original in columns:
        column = dict(original)
        while column:
            lead = min(column)
            coeff = column[lead]
            if lead not in pivots:
                inverse = pow(coeff, -1, p)
                pivots[lead] = {i: x * inverse % p for i, x in column.items()}
                break
            for i, x in pivots[lead].items():
                add(column, i, -coeff * x, p)
    return len(pivots)


def apply(operator, column, p):
    result = {}
    for middle, coefficient in column.items():
        for target, value in operator[middle].items():
            add(result, target, coefficient * value, p)
    return result


def decode(record):
    p = record["field"]
    n = len(record["v"])
    assert [row[0] for row in record["v"]] == list(range(n))
    degrees = [tuple(row[1:]) for row in record["v"]]
    beta, action, dot_action = ([{} for _ in degrees] for _ in range(3))
    for label, operators in (("d", (None, beta)), ("e", (action, dot_action))):
        for src, dst, a, b in record[label]:
            assert 0 <= src < n and 0 <= dst < n
            assert 0 <= a < p and 0 <= b < p and not (a and b)
            for coeff, op, dot in zip((a, b), operators, (0, 1), strict=True):
                if not coeff:
                    continue
                assert op is not None and dst not in op[src]
                (hi, qi), (hj, qj) = degrees[src], degrees[dst]
                assert (hj-hi, qj-qi+2*dot) == ((1, 0) if label == "d" else (-2, 4))
                op[src][dst] = coeff
    for b, a in zip(beta, action, strict=True):
        assert apply(action, b, p) == apply(beta, a, p), "e fails to commute with d"
    for column in action:
        power = column
        for _ in range(p-1):
            power = apply(action, power, p)
        assert not power, "e^p is nonzero on the reduced matrix"
    return degrees, beta, action, dot_action


def blocks(degrees, action, p):
    by_degree = defaultdict(list)
    for i, d in enumerate(degrees):
        by_degree[d].append(i)

    @lru_cache(maxsize=None)
    def path_rank(h, q, length):
        if (h, q) not in by_degree or (h-2*length, q+4*length) not in by_degree:
            return 0
        columns = [{i: 1} for i in by_degree[h, q]]
        for _ in range(length):
            columns = [apply(action, column, p) for column in columns]
        return rank(columns, p)

    result = Counter()
    for h, q in by_degree:
        max_length = (h - min(i for i, j in by_degree)) // 2 + 1
        for size in range(1, max_length + 1):
            # Inclusion-exclusion removes the intervals extending either endpoint.
            count = (path_rank(h, q, size - 1) - path_rank(h+2, q-4, size)
                     - path_rank(h, q, size) + path_rank(h+2, q-4, size + 1))
            assert count >= 0
            if count:
                result[h, q, size] = count
    recovered = Counter()
    for (h, q, size), count in result.items():
        for j in range(size):
            recovered[h-2*j, q+4*j] += count
    assert recovered == Counter(degrees)
    return result


@lru_cache(maxsize=None)
def tensor_blocks(left, right, p):
    """Multiply two interval modules using the primitive e action."""
    h, q, a = left
    k, j, b = right
    degrees, action = [], []
    for i in range(a):
        for l in range(b):
            degrees.append((h+k-2*(i+l), q+j+4*(i+l)))
            column = {}
            if i+1 < a:
                column[(i+1)*b+l] = 1
            if l+1 < b:
                column[i*b+l+1] = 1
            action.append(column)
    return blocks(degrees, action, p)


def multiply(left, right, p):
    result = Counter()
    for a, m in left.items():
        for b, n in right.items():
            for block, count in tensor_blocks(a, b, p).items():
                result[block] += m*n*count
    return result


def check_raw(filename, base):
    text = filename.read_text()
    sources = re.findall(r"\bsource_h=(\d+)\b", text)
    checks = re.findall(r"F3 reduced homology dimensions \(source,target\) (\d+),(\d+); rank (\d+)", text)
    assert set(map(int, sources)) == {2, 8}
    for source, check in zip(map(int, sources), checks, strict=True):
        dimension = Counter()
        image = Counter()
        for (h, q, size), count in base.items():
            if 2*h+q == 0:
                for position in range(size):
                    degree = h-2*position
                    dimension[degree] += count
                    if position+1 < size:
                        image[degree] += count
        assert tuple(map(int, check)) == (dimension[source], dimension[source-2], image[source])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrices", type=Path, nargs="+")
    parser.add_argument("--support", type=Path)
    parser.add_argument("--raw", type=Path)
    args = parser.parse_args()
    inputs = defaultdict(set)
    for filename in ("stage4-diagrams.json", "stage4-alt-diagrams.json"):
        for row in json.loads((ROOT / "data" / filename).read_text()):
            inputs[row["id"]].add(digest(row["pd"]))
    f3_r3_cases = defaultdict(list)
    f3_r3_homology = {}
    results = []
    for filename in args.matrices:
        for line in filename.read_text().splitlines():
            record = json.loads(line)
            name, p = record["id"], record["field"]
            assert record["pd_sha256"] in inputs[name]
            degrees, _, action, _ = decode(record)
            base = blocks(degrees, action, p)
            diagonal = Counter()
            centers = Counter()
            for (h, q, size), count in base.items():
                diagonal[q+2*h] += count*size
                if q+2*h == 0 and size < p:
                    centers[h-size+1] += count
            if name.startswith("C_3_") and p == 3:
                assert max(diagonal) == 0 and min(centers) == 1
                f3_r3_cases[name].append((record["pd_sha256"], base))
                f3_r3_homology[name] = Counter(degrees)
            power = base
            singletons = []
            for n in range(1, 5):
                singletons.append(power[0, 0, 1])
                assert sum(size*m for (h, q, size), m in power.items()) == len(degrees)**n
                if n < 4:
                    power = multiply(power, base, p)
            results.append(dict(id=name, field=p, rank=len(degrees), diagonal=diagonal,
                                nonprojective_centers_delta_zero=centers, singletons=singletons,
                                blocks=[[*key, count] for key, count in sorted(base.items())]))
    if args.support:
        expected = {f"C_3_{-n:+d}" for n in range(1, 11)}
        assert f3_r3_cases.keys() == expected
        for records in f3_r3_cases.values():
            (first_hash, first), (second_hash, second) = records
            assert first_hash != second_hash and first == second
        seen = set()
        for line in args.support.read_text().splitlines():
            record = json.loads(line)
            name = record["id"]
            assert name not in seen and record["field"] == 3
            assert f3_r3_homology[name] == Counter({(h, q): d for h, q, d in record["homology"]})
            seen.add(name)
        assert seen == expected
    if args.raw:
        check_raw(args.raw, f3_r3_cases["C_3_-1"][0][1])
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
