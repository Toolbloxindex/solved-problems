# Replaying the matched-row and quartic support theorem

The exact result and its approval are pinned by SHA-256 in `metadata.json`. The [written proof](PROOF.md) uses the [rotating quotient and its coverage argument](ORDER275-ROTATING-QUOTIENT.md#finite-search-completeness-and-replay), the [mod-five rank cut](STAGE-13.md) and the [earlier quartic image and inverse-form identities](ORDER275-QUARTIC-CHARTS.md). These are dependencies of the Stage 18 theorem. The [independent review](REDTEAM-18.md) details the graph reduction, exhaustive input and checks.

From the extracted archive root, use Python 3.14 and Lean 4.33.1. The independent Python script checks the matched path capacity, all 134 input identities, the contents of the 19 literal bases and the support counts for all 91 rank-eligible inputs.

```sh
sha256sum -c reviewed-sources.sha256
nice -n 10 python3 -I redteam-18/check.py | diff -u redteam-18/independent.txt -
nice -n 10 lean code/Stage18Matched.lean
```

Lean checks the axiom-free difference-bin fact and the finite support implications with `propext`. The graph proof, ledger generation and correspondence of the ledger to the Lean data are outside Lean coverage. The [Stage 18 receipt](data/stage18/REPLAY.md#compressed-input-and-quartic-support) gives the GCC 15.2.0 regeneration command and both author replays. The [independent replay](redteam-18/replay.txt) also records the regenerated counts. Human expert verification is pending.
