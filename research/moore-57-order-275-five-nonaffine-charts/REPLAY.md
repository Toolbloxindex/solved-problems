# Replay the five-chart lower bound

The [statement](STATEMENT.md), [proof](PROOF.md) and [independent review](REDTEAM-16.md) give the exact scope. The pinned proof and review hashes are in [metadata.json](metadata.json).

From the source archive root, check the manifest and replay the independent moment join with the retained exact leaf outputs.

```sh
sha256sum -c reviewed-sources.sha256
nice -n 10 python3 -I -B code/redteam16_join.py
```

Compare with [the independent join receipt](data/redteam16/independent-join.txt). To regenerate the independent leaf outputs from scratch, follow the [independent replay instructions](data/redteam16/REPLAY.md). The [primary replay instructions](data/stage16/REPLAY.md) give the original searches and placement reconstruction. The [Stage 13 replay](data/stage13/REPLAY.md) documents the inherited compressed matrices.

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` checks the weighted-character sum and modular restoration scalar in [Stage16Leaf.lean](code/Stage16Leaf.lean). The [independent Lean receipt](data/redteam16/lean.txt) records both axiom checks. The graph theorem and searches are outside Lean coverage. The complete independent leaf replay covers the branch where the primary four-multiple replay timed out during review. The publication is machine-reviewed only.
