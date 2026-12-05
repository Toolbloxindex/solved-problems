# Replay and verification

Run from the root of the unpacked sources. The PDF and website present the corrected written argument. The Stage 11 independent review (5 December 2026 UTC) supplies the two scaled leaf endpoints, the protected-coordinate argument, and the moment coefficient $(3+\mu^2+\mu^{-2})/5$. The original working manuscript and the superseded unequal-anchor rank list are outside this edition. The wrapped proof uses Stages 4, 5 and 10 as supporting reductions. SHA-256 pins for the reviewed manuscript and review are in the edition metadata.

The [rotating quotient](ORDER275-ROTATING-QUOTIENT.md#finite-search-completeness-and-replay) describes the completeness bounds and canonicalization for the compressed enumeration. Run the finite replays with GCC 15.2.0, Python 3.14.4, and NumPy 2.3.5 for the independent profile check. The independent review completed all three compressed searches and reproduced the 54 keys and witnesses byte for byte.

```sh
mkdir -p .scratch/replay
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra code/stage10_rotating.cpp -o .scratch/replay/rotating
for m in 0 1 2; do
    nice -n 10 .scratch/replay/rotating "$m" > ".scratch/replay/compressed-$m.txt"
    cmp ".scratch/replay/compressed-$m.txt" "data/stage10/compressed-$m.txt" || exit 1
done
nice -n 10 python3 -B code/stage11_charts.py > .scratch/replay/charts.jsonl
cmp .scratch/replay/charts.jsonl data/stage11/charts.jsonl
nice -n 10 python3 -B code/redteam11_boundaries.py > .scratch/replay/boundaries.txt
cmp .scratch/replay/boundaries.txt data/redteam11/boundaries.txt
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra code/stage11_profiles.cpp -o .scratch/replay/profiles
nice -n 10 .scratch/replay/profiles list > .scratch/replay/profile-domains.txt
cmp .scratch/replay/profile-domains.txt data/stage11/profile-domains.txt
OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B code/stage11_independent.py
nice -n 10 python3 -B code/stage11_cross.py > .scratch/replay/cross-expanded.jsonl
cmp .scratch/replay/cross-expanded.jsonl data/stage11/cross-expanded.jsonl
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra code/stage11_pair_replay.cpp -o .scratch/replay/pair
nice -n 10 .scratch/replay/pair < data/stage11/pair-input.txt > .scratch/replay/pair-replay.txt
cmp .scratch/replay/pair-replay.txt data/stage11/pair-replay.txt
sha256sum -c reviewed-sources.sha256
```

From a Lean 4.33.1 Lake environment with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, run `nice -n 10 lake env lean /absolute/path/to/code/Stage11Leaf.lean`. The axiom report for `Stage11Leaf.leaf_shift_zero` lists `propext`, `Classical.choice`, and `Quot.sound`. Lean checks the conditional modular sum only. The graph deductions, chart enumeration, and anchor exclusions rely on written mathematics and exact finite searches. The proof and replay received independent AI review. Human expert review is pending.

Project provenance: Tomás Correia, stages 4 and 5 (5 December 2026, `ccc67c1` and `f57f680`) and stage 10 (5 December 2026). The [separate pointwise exclusion](https://doi.org/10.5281/zenodo.24866417) was recorded on 5 December 2026.
