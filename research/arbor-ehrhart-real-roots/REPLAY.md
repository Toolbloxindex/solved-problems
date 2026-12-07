# Exact Ehrhart root replay

Run `sha256sum -c data/SHA256SUMS` from this archive. Python 3.14.4 and its standard library suffice. The determinant and integer Sturm implementation can check all sizes 1 through 18 with `nice -n 10 python3 -B code/composition_roots.py 1 18`. Its output matches `data/redteam-2-primary.txt` and contains one success row for each of the 18 sizes, covering 262,143 compositions. The three original transcripts split at sizes 16 and 17.

Run `nice -n 10 python3 -B code/composition_replay.py 13 18` for the occupancy-convolution and rational Sturm implementation. It checks all 258,048 compositions at sizes 13 through 18. The digest on each output line hashes the exact primitive coefficients and composition tuples in cut-mask order. The size-18 digest is `c40f4c36c2b837cc818dae047cce2133a5b5d6b1147f8eca299a222347a6eb50`. The independent replay transcripts split at size 17 and reproduce the original output byte for byte.

Run `nice -n 10 python3 -B code/redteam_composition.py` for separate slack-count and Hermite-matrix controls. Expected tests pass for 255 cases through size 8, 38 controls at size 18, and 730 grid values across 105 pairs. The paper describes these tests and gives context for the proof and claim status.

Text is licensed under CC BY 4.0. Code is licensed under Apache-2.0.
