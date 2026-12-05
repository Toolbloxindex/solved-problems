#!/usr/bin/env python3
"""Compare Stage 3 receipts with the independently reviewed Stage 2 leaf IDs."""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path

FIELDS = ("outer", "direct", "graph", "color", "full_assignments",
          "local", "graph_closed", "unresolved")


def read_leaves(path):
    with gzip.open(path, "rt") as source:
        for line in source:
            family, row = line.split("\t", 1)
            label, closed, *values = row.split()
            yield int(family.removeprefix("F")), label, int(closed), tuple(map(int, values))


def check_batch(summary, leaves):
    observed = {}
    counts = Counter()
    open_counts = Counter()
    totals = {family: Counter() for family in (4, 5, 6)}
    for family, label, closed, values in read_leaves(leaves):
        key = (family, label)
        assert key not in observed and closed in (0, 1)
        assert (len(values) == len(FIELDS)) == bool(closed)
        counters = values[:len(FIELDS)]
        assert len(counters) == len(FIELDS) and all(value >= 0 for value in counters)
        assert (counters[-1] == 0) == bool(closed)
        observed[key] = closed
        counts[family] += 1
        open_counts[family] += 1 - closed
        totals[family].update(dict(zip(FIELDS, counters, strict=True)))
    summaries = [json.loads(row) for row in summary.read_text().splitlines()]
    assert sorted(row["family"] for row in summaries) == sorted(counts)
    for row in summaries:
        family = row["family"]
        assert row["checked"] == counts[family] and row["open_leaves"] == open_counts[family]
        assert all(row[field] == totals[family][field] for field in FIELDS)
    areas = {row["area"] for row in summaries}
    assert len(areas) == 1
    return observed, areas.pop()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("summary", type=Path)
    parser.add_argument("leaves", type=Path)
    parser.add_argument("--retry", type=Path, nargs=2, metavar=("SUMMARY", "LEAVES"))
    args = parser.parse_args()
    prior = Path(__file__).resolve().parents[2] / "data/stage2-leaves.tsv.gz"
    labels = {(family, label) for family, label, _, _ in read_leaves(prior)}
    assert Counter(family for family, _ in labels) == Counter({4: 240, 5: 838, 6: 2607})
    observed, area = check_batch(args.summary, args.leaves)
    assert observed.keys() == labels
    open_labels = {key for key, closed in observed.items() if not closed}
    if args.retry:
        retry, same_area = check_batch(*args.retry)
        assert area == same_area and retry.keys() == open_labels
        assert all(retry.values())
        open_labels.difference_update(retry)
    assert not open_labels
    print(f"Area {area}: all 3,685 original leaf IDs close, with matching summary counts.")


if __name__ == "__main__":
    main()
