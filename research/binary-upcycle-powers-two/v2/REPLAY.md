# Reproduce the checks

Verify the archive contents with `sha256sum --strict -c SHA256SUMS`. Use Lean 4.33.1 and the pinned Mathlib package cache in [lean/README.md](lean/README.md).

```sh
nice -n 10 bash lean/replay.sh /path/to/.lake/packages
nice -n 10 python3 -B code/ccr_lift.py
for order in 4 8 16; do
  nice -n 10 python3 -I -B code/verify_cycle.py "$order" "data/witness-n$order.txt"
done
```

Lean checks the full theorem and the cycle length. The two Lean build transcripts are in `data/lean-replay.txt` and `data/lean-replay-stage-3.txt`. The Python verifier checks distinct word counts of 16, 256 and 65,536 with multiplicity one.

[Text and PDF, CC BY 4.0](LICENSE-TEXT.txt). [Lean and Python code, Apache-2.0](LICENSE-APACHE-2.0.txt).
