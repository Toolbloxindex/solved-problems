"""Generate and certify Sano obstruction inputs for the r=4 Conway family."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compute import METER, ROOT, budget, invoke


def diagrams():
    sys.path[:0] = [str(ROOT / "redteam-v2"), str(ROOT.parent / "p2-slice-ribbon" / "code")]
    from conway import conway_diagram
    from figure2 import derive

    outside = 18
    for k in range(1, 9):
        for n in (-k, k):
            link = conway_diagram(4, n)
            if n > 0:
                link = link.mirror()
            signs = [crossing.sign for crossing in link.crossings]
            assert len(link.link_components) == 1
            assert signs[:outside].count(-1) == 9 and signs[outside:] == [1] * (2 * k)
            pd, independent_signs = derive(n, r=4, mirror=n > 0)
            assert independent_signs == signs
            yield {"id": f"C_4_{n:+d}", "role": "stage3_twist", "n": n, "mirror": n > 0,
                   "outside_negative": 9, "twist_crossings": 2 * k,
                   "pd": link.PD_code(), "independent_pd": pd}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write-diagrams", action="store_true")
    mode.add_argument("--field", choices=(3, 5), type=int)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--n", type=int, choices=tuple(range(-8, 0)) + tuple(range(1, 9)))
    parser.add_argument("--independent-pd", action="store_true")
    parser.add_argument("--reverse-ties", action="store_true")
    parser.add_argument("--start-meter", type=float, required=True)
    parser.add_argument("--deadline", type=float, required=True)
    parser.add_argument("--case-cap", type=float, default=120)
    parser.add_argument("--backend", type=Path,
                        default=ROOT / ".scratch/yui/target/release/examples/lts_sano")
    args = parser.parse_args()
    budget(args.start_meter, args.deadline)
    if args.write_diagrams:
        with args.output.open("x", encoding="utf-8") as file:
            json.dump(list(diagrams()), file, separators=(",", ":"))
            file.write("\n")
        return
    rows = json.loads((ROOT / "data/stage3-diagrams.json").read_text())
    with args.output.open("x", encoding="utf-8") as file:
        for row in rows:
            if args.n is not None and row["n"] != args.n:
                continue
            if args.independent_pd:
                row = {**row, "pd": row["independent_pd"]}
            record = invoke(row, args.field, args.reverse_ties, args)
            file.write(json.dumps(record, separators=(",", ":")) + "\n")
            file.flush()
            print(row["id"], record["dims"], record["ranks"], record["cpu_s"], flush=True)


if __name__ == "__main__":
    main()
