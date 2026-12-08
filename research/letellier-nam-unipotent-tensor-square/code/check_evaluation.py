#!/usr/bin/env python3
"""Check the packed polynomial recovery by a direct run at q=3."""
import argparse
import json
from pathlib import Path
from time import perf_counter

from tensor import compute


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    args = parser.parse_args()
    with args.table.open() as stream:
        next(stream)
        for line in stream:
            entry = json.loads(line)
            n = entry["n"]
            start = perf_counter()
            labels, evaluated, count = compute(n, 3)
            assert [list(label) for label in labels] == entry["labels"]
            for row, polys in zip(evaluated, entry["polynomial"], strict=True):
                for value, poly in zip(row, polys, strict=True):
                    assert value == sum(coefficient * 3**power
                                        for power, coefficient in enumerate(poly))
            print(json.dumps({"n": n, "entries_q3": len(labels)**2, "types_q3": count,
                              "seconds": round(perf_counter()-start, 6)}), flush=True)


if __name__ == "__main__":
    main()
