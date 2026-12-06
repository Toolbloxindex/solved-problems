# Replay the Andersen–Kashaev volume conjecture certificates

Computer-verified with independent machine review. Human expert review and Lean verification remain pending. OpenAI Codex (GPT-6 family, 6 December 2026) developed and ran the computations, drafted the exposition, and recomputed key checks in a separate review session.

Use SageMath 10.10 (CPython 3.13.18), SnapPy 3.3.2, snappy-manifolds 1.4 and Regina 7.4.1. Set SPY to the Sage Python and put its bin directory on PATH for GAP. Run from the extracted certificate archive.

```sh
mkdir -p .work/dot-sage .work/redteam
export DOT_SAGE="$PWD/.work/dot-sage" TMPDIR="$PWD/.work"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
nice -n 10 "$SPY" -B code/replay.py
nice -n 10 "$SPY" -B code/recheck.py
nice -n 10 "$SPY" -B verification/check.py
```

For the earlier witness and census checks, place [Guilloux's original ordered witness archive](https://perso.imj-prg.fr/antonin-guilloux/famed-exploration-of-andersen-kashaev-volume-conjecture/) at `.work/authors.rga`. Check its SHA-256 `38367ea711d1ecaaf6701127d39b1ef044ebfb3d9583ce000d71a24f35682cf6`. The output from four disjoint shards is in `verification/archive-full-*.txt`. A serial rerun uses the last command below. For parallel runs, add `--shards 4 --shard N` for N from 0 to 3, with each N used once.

```sh
nice -n 10 "$SPY" -B code/probe.py table
nice -n 10 "$SPY" -B verification/boundary_check.py
nice -n 10 "$SPY" -B verification/archive_check.py --per-group 0
```

For the independent priority comparison, place `ak_data.json` from [Stanggassinger (25 November 2026), version 4](https://doi.org/10.5281/zenodo.24523920) at `.work/redteam/ak_data.json` and check its SHA-256 `dc108fa4ad013a1b9311f415acc9ab18a4bd3f1647e58553d3ebab216d043743`. Run `nice -n 10 "$SPY" -B verification/priority_check.py`.

The shape-column convention was checked against Antonin Guilloux's FAMEDExploration source (commit 4f12dce22733028e07e965ab2563bec298061346). [Repository and AFL-3.0 license](https://plmlab.math.cnrs.fr/guilloux/FAMEDexploration)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
