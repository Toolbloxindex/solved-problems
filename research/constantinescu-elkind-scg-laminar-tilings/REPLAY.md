# Replay the verification

From the extracted replay archive, run:

```sh
sha256sum -c SHA256SUMS
lean -DwarningAsError=true code/SCG.lean
python3 -I code/reproduce.py
```

Lean 4.33.1 with the bundled core library checks `SCG.canonical_laminar` and `SCG.laminar_optimum`. The output gives an empty axiom audit for both declarations. The Lean hypothesis is coordinate-box closure, which the paper identifies with shortest-path single crossing. The optimizer theorem starts from a feasible optimum. Finite existence and the dynamic program are treated in the written proof.

Python 3.14.4 produces JSON with the seed, pinwheel witnesses, a digest of the profiles and committees, case counts, and exact brute-force and dynamic-programming comparisons. Compare these with `data/reproduction.json`. CPU timings depend on the machine.

Lean source: https://github.com/leanprover/lean4/tree/v4.33.1 (Apache-2.0).
