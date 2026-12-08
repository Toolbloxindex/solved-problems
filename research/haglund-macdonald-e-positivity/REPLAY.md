# Replay the exact checks

With g++ (C++17) and `/usr/bin/python3` installed, unpack the replay archive and run `sh replay.sh`. The script verifies the SHA-256 manifest, builds the enumerator, compares the 129-row HHL scan byte for byte, and runs the graph and independent signed-filling checks. The archived runs used g++ 15.2.0 and Python 3.14.4. The default HHL scan took 3.71 seconds wall time on an Intel Core i5-10400.

For supplemental HHL comparisons, collect the parameters for each shape from `data/controls.jsonl`, `data/boundary.jsonl`, `data/benchmark.jsonl` and `data/beyond-boundary.jsonl`. For example, the last file includes shape `(6,6)` at `k=7,8,9`.

```sh
nice -n 10 /usr/bin/python3 -I -B code/scan.py --exe ./replay-work/hhl_counts \
  --shape 6 6 --k 7 8 9 --out replay-work/6-6.jsonl
```

Compare each output line to the archived line with the same shape and parameter. Each row gives the elementary coefficient polynomials as exponent/integer pairs. Omitted terms are zero.

The theorem is a symbolic deduction. The finite computations are exact cross-checks of the formula and include cases beyond the theorem’s range. The independent signed-filling comparison and all archived counts were produced with OpenAI Codex (GPT-6, session model variant undisclosed) on 8 December 2026. See the accompanying article for source attribution and verification limits.
