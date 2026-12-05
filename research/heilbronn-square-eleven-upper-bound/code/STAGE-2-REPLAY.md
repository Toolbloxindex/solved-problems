# Stage 2 replay

Run from the campaign directory. Requires a C++20 compiler with signed 128-bit integer support and standard-library Python 3.10 or later. Tested on Linux x86-64, Intel Core i5-10400, GCC 15.2.0 and Python 3.14.4. The replay uses up to five native workers and one driver at niceness 10.

1. Place `Heilbronn10_Certificates_M4_v1.1.zip`, `Heilbronn10_Certificates_M5_v1.1.zip`, and `Heilbronn10_Certificates_M6_v1.1.zip` in `.work/` from the [Panorias v1.1 deposit](https://zenodo.org/records/24186293). The driver reads only one `cover_state.json` member from each ZIP and verifies its SHA-256. It reconstructs the support boxes by walking the split tree from the unit cube. It executes no upstream code.
2. Run the exact corner-audited computation and controls.

```sh
mkdir -p .work
sha256sum -c data/stage2-SHA256SUMS
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -DAUDIT_CORNERS code/cover11.cpp -o .work/cover11-stage2-release
nice -n 10 python3 -I code/replay_stage2.py .work/cover11-stage2-release .work .work/audit-rerun > .work/audit-rerun.jsonl
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -DAUDIT_CORNERS -fsanitize=undefined -fno-sanitize-recover=all code/cover11.cpp -o .work/cover11-stage2-ubsan
nice -n 10 python3 -I code/check_stage2_controls.py .work/cover11-stage2-ubsan
nice -n 10 python3 -I code/check_goldberg.py > .work/goldberg-stage2.csv
cmp data/goldberg11-determinants.csv .work/goldberg-stage2.csv
```

The output directory must be fresh. Success means exit zero with exactly 240, 838 and 2607 uniquely identified input leaves for F4, F5 and F6, respectively, and zero unresolved. The runner requires complete process output, one result per input leaf and no unresolved children. Its finite caps are ten extra outer bisection levels, 300 local nodes per visited full cell assignment, and 1200 full assignments per outer box. Those caps only delimit the attempted computation. Exhausting any cap with an open branch cannot produce a closed leaf. The exact proof uses closed real boxes with dyadic endpoints and a covering mesh.

Each leaf row gives the tree path, closure bit, counts of outer attempts, direct closures, graphs, color closures, full cell assignments, local box nodes, graph-closed outer attempts and unresolved outer children. See `data/stage2-corners.jsonl` for aggregate receipts and `data/stage2-leaves.tsv.gz` for per-leaf receipts (space-delimited columns under a tab-delimited family prefix). Times can vary. The receipt is a record of the computation. Verification consists of rerunning the proof search and validating the reasoning in [COVER-11.md](../COVER-11.md). Only the controls are run under the undefined-behavior sanitizer in the recorded procedure. The full corner replay checks every accepted determinant cut and contraction slab, with shared strip and covering code in this campaign. No independent party or Lean checker has verified the full theorem.
