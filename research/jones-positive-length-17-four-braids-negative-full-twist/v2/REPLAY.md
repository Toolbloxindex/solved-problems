# Reproduce the length-29 exclusion and witness

Unpack the certificates archive in an empty directory. Requires Bash, GNU coreutils, GNU time, a C++17 compiler and Python 3. The reported computer used GNU C++ 15.2.0 and Python 3.14.4. The archive layout is the root expected by the scripts. No network or credential is required.

```sh
sha256sum -c ARCHIVE-SHA256SUMS
nice -n 10 bash code/stage2_replay.sh         # quick algebraic and receipt checks
nice -n 10 bash code/stage2_replay.sh full    # both complete scans, 3 workers in each sequential pass
work=$(ls -dt cache/stage2/replay.* | head -1)
nice -n 10 python3 -I code/redteam2_check.py "$work/left" "$work/right"
nice -n 10 python3 -I code/check_markov.py data/control-markov.jsonl
```

The full run produces 23 shard files per scan, with parameters, counts and any hits, and compares them byte for byte. Each scan must count 4,709,831,964 positive braid elements and 2,146,600,620 knot forms, with zero hits. The independent group-ring count is in `data/stage2/counts.txt`; exact witness coefficients are in `data/stage2/witness.json`. `data/redteam2` contains the separate replay and independent checks. These are deterministic replay records, not Lean certificates. For the independent length-17 computation see project version 1, DOI `10.5281/zenodo.24862208`.

Text and PDF: CC BY 4.0. Code: Apache-2.0 (see `LICENSE-APACHE-2.0.txt`).
