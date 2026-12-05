"""Match completed solver records to a roster, including split and overlapping runs."""

from pathlib import Path
import argparse
import json
import re


def audit(roster, shards):
    expected = Path(roster).read_text().splitlines()
    assert len(set(expected)) == len(expected), "duplicate records in master roster"
    verified = {}
    feasible = set()
    for shard in shards:
        inputs = Path(shard + ".input").read_text().splitlines()
        outputs = Path(shard + ".out").read_text().splitlines()
        assert len(outputs) <= len(inputs), shard
        assert set(inputs) <= set(expected), shard
        for line, output in zip(inputs, outputs):
            row = re.fullmatch(r"candidate blocks=(\d+) nodes=(\d+) feasible=([01])(?: .*)?", output)
            assert row, (shard, output)
            if row.group(3) == "1":
                feasible.add(line)
            elif line not in verified:
                verified[line] = shard
    assert not (feasible & verified.keys()), "disagreeing completed searches"
    return {"roster": roster, "records": len(expected), "excluded": len(verified),
            "feasible": len(feasible),
            "missing_rows": [i for i, line in enumerate(expected, 1)
                             if line not in verified and line not in feasible]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roster")
    parser.add_argument("shards", nargs="+")
    parser.add_argument("--complete", action="store_true")
    args = parser.parse_args()
    result = audit(args.roster, args.shards)
    print(json.dumps(result))
    if args.complete and (result["missing_rows"] or result["feasible"]):
        raise SystemExit(1)
