"""Check logged catalogue coverage and independently replay both order sieves."""
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json

DATA = Path(__file__).resolve().parents[1] / "data"


def records(name):
    for line in (DATA / name).read_text().splitlines():
        yield line.split("\t")


def odd_prime_divisors(n):
    while n % 2 == 0:
        n //= 2
    for p in range(3, isqrt(n) + 1, 2):
        if p * p > n:
            break
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def eligible(n, defect):
    if n % 2:
        return False
    degrees = [d for d in range(2, isqrt(n) + 1) if n % d == 0]
    for d, e in combinations(degrees, 2):
        t = gcd(d, e)
        if t < 2 or d * d + e * e >= n:
            continue
        delta = (d // t) ** 2 + (e // t) ** 2
        if n % delta == 0 and (
            not defect or all(n % (p * p) == 0 for p in odd_prime_divisors(delta))
        ):
            return True
    return False


def main():
    catalogue, library_names = {}, set()
    for kind, key, *rest in records("catalog.tsv"):
        if kind == "ORDER":
            n = int(key)
            assert n not in catalogue
            catalogue[n] = int(rest[0])
        elif kind == "TABLE":
            assert key not in library_names
            library_names.add(key)
        else:
            assert kind == "VERSIONS", kind
    assert set(catalogue) == set(range(1, 2001))
    assert {n for n, count in catalogue.items() if count == -1} == {1024}

    orders, subgroup_skipped, compared_small = set(), 0, 0
    audited_small, classes_small, cpu_ms_small = 0, 0, 0
    counted = set()
    dixon = []
    for kind, key, *rest in records("smallgroups.tsv"):
        if kind == "DIXON":
            dixon.append(key)
            continue
        if kind == "VERSIONS":
            continue
        assert kind in {"SMALL", "SMALL_SKIP"}, kind
        n = int(key)
        assert n not in counted
        counted.add(n)
        assert int(rest[0]) == catalogue[n], n
        if kind == "SMALL_SKIP":
            assert len(rest) == 1 and not eligible(n, defect=True), n
        else:
            count, classes, compared, hits, largest, cpu_ms, skipped = map(int, rest)
            assert eligible(n, defect=True), n
            assert hits == 0 and 0 <= skipped <= count, n
            assert (largest > 0) == (count > skipped), n
            orders.add(n)
            audited_small += count - skipped
            classes_small += classes
            subgroup_skipped += skipped
            compared_small += compared
            cpu_ms_small += cpu_ms
    assert counted == catalogue.keys()
    assert len(dixon) == len(set(dixon))
    assert all(int(label.split(".")[0]) in orders for label in dixon)

    scanned_library, compared_library, cpu_ms_library = set(), 0, 0
    table_count = None
    for kind, key, *rest in records("ctbllib.tsv"):
        if kind == "LIBRARY_TOTAL":
            assert table_count is None
            table_count = int(key)
        elif kind == "LIBRARY":
            assert key not in scanned_library
            scanned_library.add(key)
            n, classes, compared, hits, cpu_ms = map(int, rest)
            assert n > 0 and classes > 0 and hits == 0, key
            assert not compared or n % 2 == 0, key
            compared_library += compared
            cpu_ms_library += cpu_ms
        else:
            assert kind == "VERSIONS", (kind, key)
    assert scanned_library == library_names and len(scanned_library) == table_count

    arithmetic = {n for n in catalogue if eligible(n, defect=False)}
    assert orders <= arithmetic and all(catalogue[n] > 0 for n in arithmetic)
    print(json.dumps({
        "smallgroups_catalogued": sum(n for n in catalogue.values() if n > 0),
        "smallgroups_counts_unavailable": [n for n, count in catalogue.items() if count == -1],
        "known_arithmetic_eligible_orders": len(arithmetic),
        "known_arithmetic_eligible_groups": sum(catalogue[n] for n in arithmetic),
        "defect_eligible_orders": len(orders),
        "defect_eligible_groups": sum(catalogue[n] for n in orders),
        "groups_pruned_after_construction": subgroup_skipped,
        "smallgroup_tables_examined": audited_small,
        "smallgroup_table_classes": classes_small,
        "smallgroup_candidate_pairs": compared_small,
        "smallgroup_counterexample_hits": 0,
        "smallgroup_cpu_ms_in_orders": cpu_ms_small,
        "smallgroup_dixon_fallbacks": len(dixon),
        "ctbllib_tables_examined": len(scanned_library),
        "ctbllib_candidate_pairs": compared_library,
        "ctbllib_counterexample_hits": 0,
        "ctbllib_cpu_ms_in_tables": cpu_ms_library,
    }, indent=2))


if __name__ == "__main__":
    main()
