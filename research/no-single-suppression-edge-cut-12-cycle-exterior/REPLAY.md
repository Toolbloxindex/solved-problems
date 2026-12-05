# Replay the mixed-cut exclusion

The pinned theorem and independent review are included in this archive. `data/stage7-verification.txt` records the full replay, and `data/redteam7-checks.txt` records the independent review and its controls. The proof covers all 316 symmetry classes of the two allowed spoke splits. GCC 15.2.0, Python 3.14.4 and Zstandard were used.

From the extracted archive directory, run the following full certificate check. The compressed inputs are included in the archive under `data/`.

```bash
set -euo pipefail
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
nice -n 10 g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic -Werror \
  code/stage7_replay.cpp -o .scratch/verify
for split in 4 5; do
  nice -n 10 zstd -dc "data/stage7-mixed-$split.cert.zst" | nice -n 10 .scratch/verify "$split"
done
```

The check reconstructs the boundary tables, ranks and compatibility tests and checks coverage before accepting. Expect 125 and 191 classes, 2,904 and 4,488 labelled cut-admissible orders, 1,605 and 5,294 nodes, and 463,163 and 2,812,373 rank exclusions. The independent all-orders and five-case spot replay is described in the review. The spot check includes every quartet closure. The original, separately written checker replayed all 316 cases during independent review.

The mathematical proof and finite computation were produced with OpenAI Codex (GPT-6) and checked in a separate Codex session. Human expert verification and Lean formalization remain outstanding. Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
