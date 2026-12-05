"""Generate and replay the two positive-crossing twist rays for r = 3."""

import argparse
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compute import METER, ROOT, budget, digest, invoke, measures


def diagrams():
    sys.path.insert(0, str(ROOT.parent / "p2-slice-ribbon" / "code"))
    from conway import conway_diagram

    for n in (-1, 1, -2, 2, -3, 3, -4, 4, -5, 5, -6, 6, -7, 7):
        link = conway_diagram(3, n)
        signs = [crossing.sign for crossing in link.crossings]
        k = 2 * abs(n)
        assert len(signs) == 14 + k and signs[:14].count(-1) == 7
        assert signs[14:] == ([-1] if n > 0 else [1]) * k
        oriented = link.mirror() if n > 0 else link
        oriented_signs = [crossing.sign for crossing in oriented.crossings]
        assert oriented_signs[:14].count(-1) == 7 and oriented_signs[14:] == [1] * k
        assert len(oriented.link_components) == 1
        twist = oriented.crossings[14:]
        for first, second in zip(twist, twist[1:]):
            for crossing, neighbor in ((first, second), (second, first)):
                slots = {i for i, (other, _) in enumerate(crossing.adjacent) if other is neighbor}
                # The two connections to the neighbor are one oriented
                # smoothing arc, hence point in opposite directions.
                assert slots in ({0, 1}, {2, 3})
        yield {"id": f"C_3_{n:+d}", "role": "stage2_twist", "n": n,
               "mirror": n > 0, "outside_negative": 7, "twist_crossings": k,
               "pd": oriented.PD_code()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write-diagrams", action="store_true")
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--field", choices=(3, 5), type=int)
    parser.add_argument("--reverse-ties", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--deadline", type=float)
    parser.add_argument("--start-meter", type=float)
    parser.add_argument("--case-cap", type=float, default=120)
    parser.add_argument("--backend", type=Path,
                        default=ROOT / ".scratch/yui/target/release/examples/lts_sano")
    args = parser.parse_args()
    if args.write_diagrams:
        print(json.dumps(list(diagrams()), separators=(",", ":")))
        return
    if args.output is None:
        parser.error("--output is required for computation and replay")
    rows = json.loads((ROOT / "data/stage2-diagrams.json").read_text())
    if args.verify:
        checked = 0
        for row, line in zip(rows, args.output.read_text().splitlines(), strict=True):
            record = json.loads(line)
            assert row["id"] == record["id"] and digest(row["pd"]) == record["pd_sha256"]
            assert measures(record["dims"], record["entries"], record["field"]) == record["ranks"]
            print(row["id"], record["field"], record["dims"], record["ranks"])
            checked += 1
        print(f"Replayed {checked} diagram hashes and exact ranks.")
        return
    if args.deadline is None:
        args.deadline = time.time() + 1800
    if args.start_meter is None:
        args.start_meter = json.loads(METER.read_text())["windows"][0]["remaining"]
    budget(args.start_meter, args.deadline)
    with args.output.open("x", encoding="utf-8") as file:
        for row in rows:
            record = invoke(row, args.field, args.reverse_ties, args)
            file.write(json.dumps(record, separators=(",", ":")) + "\n")
            file.flush()
            print(row["id"], record["dims"], record["ranks"], record["cpu_s"], flush=True)


if __name__ == "__main__":
    main()
