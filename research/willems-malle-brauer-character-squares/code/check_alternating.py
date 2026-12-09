"""Check the exact table summaries and evaluate the characteristic-three core bounds."""
from ast import literal_eval
from fractions import Fraction
from itertools import combinations
from json import dumps
from math import factorial, prod
from pathlib import Path
from time import process_time

def p_prime(n, p):
    while n % p == 0:
        n //= p
    return n


def partitions(n, maximum):
    if n == 0:
        yield ()
        return
    for part in range(min(n, maximum), 0, -1):
        for rest in partitions(n-part, part):
            yield (part, *rest)


def class_counts(n, p):
    ordinary_count = 0
    cover_count = 0
    for parts in partitions(n, n):
        if (n-len(parts)) % 2 or any(a % p == 0 for a in parts):
            continue
        odd = all(a % 2 for a in parts)
        distinct = len(parts) == len(set(parts))
        base_classes = 2 if odd and distinct else 1
        ordinary_count += base_classes
        cover_count += base_classes * (2 if odd or distinct else 1)
    return ordinary_count, cover_count


def table_audit(path):
    rows = {}
    inflated = {}
    for line in path.read_text().splitlines():
        if line.startswith("ROW "):
            _, group, n, p, count, target, total, degrees = line.split(maxsplit=7)
            n, p, count, target, total = map(int, (n, p, count, target, total))
            degrees = literal_eval(degrees)
            assert (group, n, p) not in rows
            assert isinstance(degrees, list) and all(type(d) is int and d > 0 for d in degrees)
            assert total == sum(d*d for d in degrees)
            assert target == p_prime(factorial(n)//2, p)
            assert total >= target
            rows[group, n, p] = (count, target, total, degrees)
        elif line.startswith("INFLATED "):
            _, n, p, degrees = line.split(maxsplit=3)
            key = (int(n), int(p))
            assert key not in inflated
            inflated[key] = literal_eval(degrees)
        elif not line.startswith("VERSION "):
            raise ValueError(f"Unverified GAP output: {line}")

    all_pairs = {(n, p) for n in range(5, 19) for p in (3, 5, 7)}
    assert set(inflated) == all_pairs
    assert set(rows) == {(g, n, p) for n, p in all_pairs for g in ("A", "2.A")} | {("A", 5, 2)}
    for n, p in sorted(all_pairs):
        a, cover = class_counts(n, p)
        assert rows["A", n, p][0] == len(rows["A", n, p][3]) == a
        assert rows["2.A", n, p][0] == len(rows["2.A", n, p][3]) + a == cover
        assert inflated[n, p] == rows["A", n, p][3]
    assert rows["A", 5, 2] == (4, 15, 25, [1, 2, 2, 4])
    assert rows["A", 5, 3] == (4, 20, 35, [1, 3, 3, 4])
    assert rows["A", 5, 5] == (3, 12, 35, [1, 3, 5])
    result = {}
    for group in ("A", "2.A"):
        for p in (3, 5, 7):
            applicable = [(n, rows[group, n, p][1:3]) for n in range(5, 19) if n >= p]
            n, (target, total) = min(applicable, key=lambda x: Fraction(x[1][1], x[1][0]))
            result[f"{group} characteristic {p}"] = {
                "minimum_n_with_p_dividing_order": n, "ratio": str(Fraction(total, target)),
                "sum": total, "target": target,
            }
    return result


def spin_degree(parts):
    n = sum(parts)
    differences = prod(b-a for a, b in combinations(parts, 2))
    sums = prod(a+b for a, b in combinations(parts, 2))
    degree, remainder = divmod(factorial(n) * 2**((n-len(parts))//2) * differences,
                               prod(factorial(a) for a in parts)*sums)
    assert remainder == 0
    # In the split case the two constituents have equal degree.
    return n, degree if (n-len(parts)) % 2 else degree//2


def ordinary_core(k):
    # The beta-set 0,3,...,3(k-1) gives (2k-2,2k-4,...,2).
    n = k*(k-1)
    degree, remainder = divmod(factorial(n)*3**(n//2)*prod(factorial(i) for i in range(k)),
                                prod(factorial(3*i) for i in range(k)))
    assert remainder == 0
    # For k>=3 the number of rows differs from the number of columns.
    return n, degree if k >= 3 else degree//2


def screen(cores, limit):
    rows = []
    for n in range(5, limit+1):
        previous = max((d, m) for m, d in cores if m <= n)
        m, d = min((m, d) for m, d in cores if m > n)
        following = (d // (factorial(m)//factorial(n)), m)
        bound, source = max(previous, following)
        target = p_prime(factorial(n)//2, 3)
        rows.append(dict(n=n, degree_lower=bound, source_n=source,
                         target=target, certified=bound**2 >= target))
    return rows


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=500, choices=range(5, 1601), metavar="N")
    parser.add_argument("--summary-only", action="store_true")
    args = parser.parse_args()
    start = process_time()
    audit = table_audit(Path("data/alternating-gap.txt"))
    ordinary = [ordinary_core(k) for k in range(2, 45)]
    spin = [spin_degree(tuple(3*i+r for i in range(k))) for k in range(2, 35) for r in (1, 2)]
    out = {"table_minima": audit, "core_search_limit": args.limit}
    for group, cores in (("A", ordinary), ("2.A", spin)):
        rows = screen(cores, args.limit)
        misses = [row["n"] for row in rows if not row["certified"]]
        out[group] = dict(misses=misses, misses_after_table_range=[n for n in misses if n > 18])
        if not args.summary_only:
            out[group]["rows"] = rows
    if args.summary_only:
        out["cpu_seconds"] = round(process_time()-start, 6)
    print(dumps(out, indent=2))
