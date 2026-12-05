# Replay the quartic chart restrictions

The [statement](STATEMENT.md) gives the exact hypotheses. The [full proof](ORDER275-QUARTIC-CHARTS.md) and [independent review](REDTEAM-17.md) have the SHA-256 values in [metadata.json](metadata.json).

From the source archive root, check the manifest and replay the independent image and inverse-form enumeration over the retained compressed matrices.

```sh
sha256sum -c reviewed-sources.sha256
nice -n 10 python3 -I -B code/redteam17_check.py
```

Compare the output with the [independent transcript](data/redteam17/independent.txt). The [primary replay](data/stage17/REPLAY.md) and [independent replay](data/redteam17/REPLAY.md) document how to regenerate and check the compressed matrices, chart profiles and support ledger. The [Stage 13 receipt](data/stage13/REPLAY.md) records the ordinary rank cut used here.

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` checks the difference-square identity, the support-one and support-three arithmetic, and the final residue determinant in [Stage17Quartic.lean](code/Stage17Quartic.lean). The [independent receipt](data/redteam17/lean.txt) records one axiom-free result and three using only `propext`. The graph reduction, Schur complements and searches are outside Lean coverage. The publication is machine-reviewed only.
