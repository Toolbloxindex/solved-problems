# Verification replay

The algebraic argument proves the theorem and corollaries. The companion computations check the arithmetic and formal statements. Python 3.14.4 reproduced the recorded data. On the original Intel Core i5-10400 WSL host, the controls used 0.22 CPU seconds, the 15,000 targeted tests used 15.62 CPU seconds and the pivot audit used 1.30 CPU seconds.

Extract the replay archive and check its files with `sha256sum -c SHA256SUMS`. Run these commands from the archive root.

~~~sh
nice -n 10 python3 -IB code/probe.py --probe controls
nice -n 10 python3 -IB code/probe.py --probe targeted --trials 1000
nice -n 10 python3 -B code/audit_pivots.py
~~~

Compare the JSON Lines with `data/controls.jsonl` and `data/targeted.jsonl` after excluding `cpu_seconds`. Compare the pivot audit output with `data/pivot-audit.json`. The digests commit to the exact inputs and outputs. The data report 400 controls, 15,000 targeted cases, and 2,368 minor-ratio and residue-support comparisons. OpenAI Codex wrote the arithmetic code and Gemini independently replayed and reviewed it.

The Lean 4.33.1 supplement proves Theorem 1 and both cases of Corollary 2 in `lean/VinzantDeltaMatroids/Theorem1AndCor2.lean` and Corollary 3 in `lean/VinzantDeltaMatroids/Corollary3.lean`. The formalization uses lower-face minimizing families. The written proof explains their equivalence to the regular-subdivision formulation. The audit checks 23 declarations and four concrete instantiations. It reports just `propext`, `Classical.choice`, and `Quot.sound`. Gemini prepared the formalization and OpenAI Codex replayed the axiom audit for release.

From the archive root, use a Lean installation managed by Elan and run the following. The lockfile pins Mathlib and its dependencies.

~~~sh
cd lean
nice -n 10 lake exe cache get
nice -n 10 lake build
nice -n 10 lake env lean -DwarningAsError=true scripts/Audit.lean
~~~

Mathlib source and license: https://github.com/leanprover-community/mathlib4 (Apache-2.0).
