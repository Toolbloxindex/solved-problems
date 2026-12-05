"""Convert the saved forced-side orbit representatives to solver inputs."""

from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
incidence_masks = runpy.run_path(str(HERE / "make_inputs.py"))["incidence_masks"]
for line in Path(sys.argv[1]).read_text().splitlines():
    row = json.loads(line)
    k = row["k"]
    shape = tuple(tuple(t) for t in row["triples"])
    for sides in row["representatives"]:
        print(k, 30 - 3 * k, 6, *incidence_masks(k, shape),
              *(value for triple in sides for value in triple))
