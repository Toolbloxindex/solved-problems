# Verification replay

The archive contains exact finite checks and the separate Lean formalization of the infinite family.

## GAP and Python

Extract the archive and run `sh replay.sh` with GAP 4.15.1, the SmallGrp 1.5.4 package with its additional data, and Python 3.14.4 on the path. Set `GAP` or `PYTHON` to an executable path if needed. The script checks `SHA256SUMS`, then reproduces the saved incidences and support counts. The index-two route ignores only its final elapsed-time field.

- `code/wreath-base.g` constructs the order-216 factor and its order-24 normalizer, and prints their exact rows at the four witness columns. `code/wreath.py` reproduces the cyclic orbit counts.
- `code/wreath-sylow.g` checks all 729 Sylow 2-subgroups of the smallest wreath product and finds incidences `[1, 1, 1]`.
- `code/wreath-s3.g` uses symmetric-wreath tables and index-two Clifford theory to reproduce every nonempty subset count.
- `code/redteam-1.g` independently reconstructs the factors and counts ordered triples. The full-set counts for parameters 1 and 3 are 1,100 and 1,148, and those for parameter 2 are 1,148 and 1,148.

## Lean

From the extracted `lean/` directory, with Elan and Git installed, run:

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

The dependency manifest pins Mathlib and its dependencies. The main declarations, including `theorem1_moreto_counterexample`, `infinite_solvable_counterexamples`, `not_moretoConjecture24` and `not_moretoConjecture25`, are in `MoretoPicky/MainTheorem.lean`. The axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`. The Lean implementation uses explicit complex representations and verifies all odd parameters.
