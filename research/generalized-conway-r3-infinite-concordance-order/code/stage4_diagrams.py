"""Freeze Figure 2 left for the r=3 seeds and the selected controls."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "redteam-v2"))
from figure2 import derive, planar_matches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alternate", action="store_true")
    args = parser.parse_args()
    if args.alternate:
        sys.path.insert(0, str(ROOT.parent / "p2-slice-ribbon" / "code"))
        from conway import conway_diagram
        parameters = [(3, -j) for j in range(1, 11)]
        rows = []
    else:
        parameters = [(3, -j) for j in range(1, 8)] + [(4, -1), (4, -2)]
        parameters.extend((3, -j) for j in (8, 9, 10))
        rows = [row for row in json.loads((ROOT / "data/diagrams.json").read_text())
                if row["id"] in {"11n_34", "11n_42", "K15n40402"}]
    for r, n in parameters:
        pd, signs = derive(n, r=r)
        lower = 4*r+2
        assert signs[:lower].count(-1) == 2*r+1
        assert signs[lower:] == [1] * (2*abs(n))
        if args.alternate:
            link = conway_diagram(r, -n).mirror()
            other_signs = [crossing.sign for crossing in link.crossings]
            assert other_signs[:lower].count(-1) == 2*r+1
            assert other_signs[lower:] == [1] * (2*abs(n))
            diagram = link.PD_code()
            assert planar_matches(pd, diagram)
            pd = diagram
        rows.append(dict(id=f"C_{r}_{n:+d}", r=r, n=n, pd=pd))
    print(json.dumps(rows, separators=(",", ":")))


if __name__ == "__main__":
    main()
