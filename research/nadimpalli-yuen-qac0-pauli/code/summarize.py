#!/usr/bin/env python3
"""Summarize exact finite sweep results and optionally replay logged witnesses."""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
from statistics import median

from probe import spectrum


def tail(row, k):
    return sum(Fraction(w) for values in row["choi_by_output"].values()
               for w in values[k + 1:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sweep", type=Path)
    parser.add_argument("--trials", type=int, default=8)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    rows = [json.loads(line) for line in args.sweep.read_text().splitlines()]
    dimensions = Counter((r["n"], r["a"], r["depth"]) for r in rows)
    assert dimensions == {key: args.trials
                          for key in product(range(4, 9), range(2, 9), (2, 3))}
    assert len({r["seed"] for r in rows}) == len(rows)
    digest = hashlib.sha256()
    for row in rows:
        digest.update((json.dumps({k: v for k, v in row.items() if k != "cpu_seconds"},
                                  sort_keys=True, separators=(",", ":")) + "\n").encode())
    maxima = {}
    replay_rows = {}
    for d, advice in product((2, 3), ("zero", "ghz")):
        eligible = [r for r in rows if r["depth"] == d and r["advice"] == advice]
        maxima[f"depth{d}_{advice}"] = {}
        for label, cutoff in (("above_half", lambda r: r["n"] // 2),
                              ("top_degree", lambda r: r["n"])):
            witness = max(eligible, key=lambda r: tail(r, cutoff(r)))
            replay_rows[witness["seed"]] = witness
            maxima[f"depth{d}_{advice}"][label] = {
                "weight": str(tail(witness, cutoff(witness))),
                "cutoff": cutoff(witness), "seed": witness["seed"],
            }
    if args.replay:
        for record in replay_rows.values():
            expected = {p: tuple(map(Fraction, values))
                        for p, values in record["choi_by_output"].items()}
            assert spectrum(record["n"], record["a"], record["gates"], record["advice"]) == expected
    benchmark = {}
    for n, a in ((4, 2), (6, 6), (7, 7), (8, 8)):
        durations = [r["cpu_seconds"] for r in rows if r["n"] == n and r["a"] == a]
        benchmark[f"n{n}_a{a}"] = {
            "median_cpu_s": round(median(durations), 6),
            "min_cpu_s": min(durations), "max_cpu_s": max(durations),
        }
    print(json.dumps({
        "rows": len(rows),
        "zero_advice": sum(r["advice"] == "zero" for r in rows),
        "ghz_advice": sum(r["advice"] == "ghz" for r in rows),
        "normalized_sha256": digest.hexdigest(),
        "maxima": maxima,
        "maxima_replays": len(replay_rows) if args.replay else 0,
        "benchmarks": benchmark,
        "total_sample_cpu_s": round(sum(r["cpu_seconds"] for r in rows), 6),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
