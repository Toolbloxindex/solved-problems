# Replay and verification

Run the [stage instructions](data/stage20/REPLAY.md) from the root of the source archive or this GitHub folder. They regenerate the 134 compressed matrices and earlier placements, compare the two exact cubic-degree enumerations and replay the Lean checks. After the placement replay, run

```sh
nice -n 10 python3 -B redteam-20/check.py "$PWD/.scratch/stage20-replay/placements.txt"
```

Compare with [the independent output](redteam-20/independent.txt). The [independent review](REDTEAM-20.md) explains the written reduction, the third checker and the Stage 19 dependencies. The `reviewed-sources.sha256` manifest pins the proof, review and all included replay inputs and supporting files.

Lean 4.33.1 checks the scalar derivative-square identity, rank-one minor implication and two coefficient identities, each using only `propext`. The graph-to-ledger reduction and cyclotomic Schur argument are independently AI-reviewed written mathematics. The finite scans use exact arithmetic. Human expert verification is pending.
