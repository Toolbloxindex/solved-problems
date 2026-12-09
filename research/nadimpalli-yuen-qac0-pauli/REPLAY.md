# Finite checks of Choi-Pauli spectra

The archive contains the full logged gate lists, advice preparations, seeds and rational Pauli masses for 560 examples at entangling depths two and three. The analytic paper proves the two-layer bound for every allowed circuit and auxiliary state. The finite examples check the Choi normalization and small circuit cases.

Run `sh replay.sh` from the extracted archive with Python 3.14.4 and NumPy 2.3.5. It uses one BLAS thread, checks all bundled SHA-256 values, compares the calibration output and recomputes all eight recorded extrema. The calibration includes an identity channel, parity and AND, a sparse implementation comparison on 12 small cases, and 24 first-layer weighted-moment checks.

To regenerate the full 560-example sweep, run the following separately in the extracted archive. The reference run used about 1,007 CPU seconds and 817 MiB peak resident memory.

~~~sh
nice -n 10 env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B code/probe.py --out data/replay.jsonl --trials 8
nice -n 10 env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B code/summarize.py data/replay.jsonl
~~~

OpenAI Codex (GPT-6, 9 December 2026 UTC) wrote the proof and replay code. Gemini 4 Neon via Antigravity independently reviewed the argument and ran separate finite checks. The analytic proof awaits human specialist review and Lean formalization.
