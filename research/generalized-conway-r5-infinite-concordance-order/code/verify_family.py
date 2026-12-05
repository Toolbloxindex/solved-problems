"""Check the nine injectivity certificates by explicit 3-by-3 minors."""

import itertools
import json
import math
import os
import statistics
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from compute import check_expected, digest, measures


def determinant(m):
    a, b, c = m
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) -
            a[1] * (b[0] * c[2] - b[2] * c[0]) +
            a[2] * (b[0] * c[1] - b[1] * c[0]))


def injection_witness(entries, p):
    e1 = [[0] * 3 for _ in range(6)]
    for matrix, row, col, coefficient in entries:
        if matrix == 1:
            e1[row][col] = coefficient
    for rows in itertools.combinations(range(6), 3):
        value = determinant([e1[i] for i in rows]) % p
        if value:
            return {"rows_zero_based": rows, "determinant_mod_p": value}
    raise ValueError(f"No nonzero maximal minor over F{p}")


def load(path):
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    result = {r["id"]: r for r in rows}
    assert len(result) == len(rows)
    return result


def main():
    data = ROOT / "data"
    inputs = {r["id"]: r for r in json.loads((data / "diagrams.json").read_text())}
    family = {k for k, r in inputs.items() if r["role"] != "sano_archive_control"}
    targets = [f"C3,{n}" for n in range(4, 13)]
    jones = json.loads((data / "jones-breadth.json").read_text())
    output = {}
    for prime, reversed_ties, filename in [
        (3, False, "family-f3.jsonl"),
        (5, True, "family-f5-reverse.jsonl"),
    ]:
        rows = load(data / filename)
        assert rows.keys() == family
        for knot, certificate in rows.items():
            source = inputs[knot]
            assert certificate["field"] == prime and certificate["reverse_ties"] is reversed_ties
            assert certificate["pd_sha256"] == digest(source["pd"])
            assert certificate["crossings"] == len(source["pd"])
            ranks = measures(certificate["dims"], certificate["entries"], prime)
            assert ranks == certificate["ranks"]
            check_expected(source, ranks["r"])
        witnesses = {}
        for n, id_ in enumerate(targets, 4):
            c = rows[id_]
            assert c["dims"] == [3, 10, 14, 6]
            assert c["ranks"]["r"] == 0
            assert jones[id_]["jones_breadth"] == 2 * n + 12
            witnesses[id_] = injection_witness(c["entries"], prime)
        cpu = [rows[k]["cpu_s"] for k in targets]
        assert all(t > 0 for t in cpu)
        slope = math.log(cpu[-1] / cpu[0]) / math.log(12 / 4)
        estimates = {n: cpu[-1] * (n / 12) ** slope for n in range(13, 21)}
        output[f"F{prime}"] = {
            "verified_matrix_sets": len(rows),
            "injectivity_minors": witnesses,
            "target_cpu_seconds": sum(cpu),
            "target_median_cpu_seconds": statistics.median(cpu),
            "target_cpu_range_seconds": [min(cpu), max(cpu)],
            "target_wall_seconds": sum(rows[k]["wall_s"] for k in targets),
            "target_peak_rss_kib": max(rows[k]["rss_kib"] for k in targets),
            "min_sampled_available_kib": min(r["available_min_kib"] for r in rows.values()),
            "endpoint_power_exponent": slope,
            "estimated_cpu_seconds_n13_through16": sum(estimates[n] for n in range(13, 17)),
            "estimated_cpu_seconds_n13_through20": sum(estimates.values()),
        }
    output["visible_logical_cpus_at_verification"] = len(os.sched_getaffinity(0))
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
