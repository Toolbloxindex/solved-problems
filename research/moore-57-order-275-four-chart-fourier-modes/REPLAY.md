# Replay the four-chart Fourier restriction

The [statement](STATEMENT.md), [proof](PROOF.md) and [independent review](REDTEAM-15.md) give the exact scope. The pinned result and review SHA-256 digests are recorded in [metadata.json](metadata.json).

From the source archive root:

```sh
sha256sum -c reviewed-sources.sha256
nice -n 10 python3 -I -B code/redteam15_check.py
```

Compare the output with [the independent review receipt](data/redteam15/independent.txt). The checker uses absolute singleton covers and bitset joins. It reproduces 16 complete normalized Fourier profiles, excludes every symmetric placement, and rejects all 128 asymmetric placements surviving the stabilized-row equation. The separate marker check leaves 1,232 indexed placements on 13 matrices.

[Stage 15 replay](data/stage15/REPLAY.md) gives the full placement, leaf, moment and diagnostic graph checks. [Stage 13 replay](data/stage13/REPLAY.md) gives the inherited compressed-matrix enumeration. [Independent review receipts](data/redteam15/inherited-replay.txt) record a complete repeat of the empty-matching matrix enumeration and the Stage 14 checks.

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` checks four scalar lemmas in [Stage15Leaf.lean](code/Stage15Leaf.lean). The [Lean receipt](data/redteam15/lean.txt) records their axioms. The graph reduction and exhaustive joins are outside the Lean coverage. The publication verification status is machine-reviewed only.
