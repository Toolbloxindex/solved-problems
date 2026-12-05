# Replay the common-fixed-column exclusion

Extract the sources archive and work from its root. The four manifests bind the proof inputs. The Stage 7 report describes the original computation. The independent review and its logs give the separate inventory, replay, and direct-overlay checks. [Stage 7 report](STAGE-7.md) · [Independent review](REDTEAM-7.md)

```sh
set -eu
for stage in 4 5 6 7; do
  nice -n 10 sha256sum --quiet -c "data/stage$stage/SHA256SUMS"
done
nice -n 10 python3 -IB code/stage7_check_inventory.py data/stage7/expanded.tsv
nice -n 10 python3 -IB code/stage7_check_results.py data/stage7 pilot sweep expanded-pilot expanded-pilot-resume extended-sweep --inventory expanded.tsv --require-all
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/stage4_verify.cpp -o verify-columns
nice -n 10 python3 -IB - <<'REPLAY'
import json
from pathlib import Path
from subprocess import run

root = Path("data/stage7")
for batch in ("pilot", "sweep", "expanded-pilot", "expanded-pilot-resume", "extended-sweep"):
    with (root / f"{batch}.jsonl").open() as receipts:
        for line in receipts:
            receipt = json.loads(line)
            assert receipt["outcome"] == "excluded"
            case = root / batch / receipt["case"]
            run(["./verify-columns", "full", case.with_suffix(".maps"), case.with_suffix(".tree")], check=True)
REPLAY
for tree in data/stage4/full-9.tree data/stage5/[34]-[56]-*.tree data/stage6/imprimitive/*.tree; do
  case "$tree" in
    data/stage6/*) map="data/stage6/$(basename "$tree" .tree).maps" ;;
    *) map="${tree%.tree}.maps" ;;
  esac
  nice -n 10 ./verify-columns full "$map" "$tree"
done
```

Expect 2,518 new and 35 inherited exclusions, comprising 231,454,421 and 27,940,030 nodes, respectively. GCC 15.2.0 and CPython 3.14.4 were used for the pinned independent audit. Its full indexed replay of the new trees took 782 seconds on the Intel Core i5-10400. The published McKay–Meynert–Myrvold census supplies the order-three branch. [Census](https://doi.org/10.1002/jcd.20105)
