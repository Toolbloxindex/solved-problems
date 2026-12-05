# Replay the adjacent-connector exclusion

The archive contains the pinned theorem and independent review, the search and two standalone checkers, and the complete certificate streams. The author's verification used GCC 15.2.0 on an Intel Core i5-10400. The independent replay used Python 3.14.4. Both used exact arithmetic for the finite check.

From the extracted archive directory, replay with C++20 and Zstandard.

```bash
set -euo pipefail
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
nice -n 10 g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic -Werror \
  code/stage8_short_path_replay.cpp -o .scratch/verify
for split in 4 5 6; do
  nice -n 10 zstd -dc "data/stage8-short-path-$split.cert.zst" > ".scratch/$split.cert"
  nice -n 10 .scratch/verify < ".scratch/$split.cert"
done
```

Replay the same decompressed files with the independent checker.

```bash
for split in 4 5 6; do
  nice -n 10 python3 -I code/redteam8_check.py "$split" ".scratch/$split.cert"
done
```

Expect 21 of 23, 29 of 33 and 30 of 31 classes to pass, covering 1,743 of 1,887 labelled orders. The replays check 34,694 proof nodes and 2,112,789 conditional rank exclusions. The receipts under `data/` record the full coverage and rejection controls. The seven unresolved words are listed in the theorem.

OpenAI Codex (GPT-6) produced the written argument and initial code. A separate Codex session reviewed the proof and wrote the independent checker. Human expert verification and Lean formalization remain outstanding. Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
