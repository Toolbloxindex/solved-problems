# Replaying the exact-ten exceptional classification

Download the three Li data files into `.work` from the [v2.1 deposit](https://doi.org/10.7910/DVN/BFEXZA). IDs 13585484 (marked triangulations) and 13199928 (exceptional slopes) give the proof inputs. ID 13199905 is the name table for the priority check. For each ID, use `https://dataverse.harvard.edu/api/access/datafile/ID` and save as `.work/dv-ID`. Check the first three entries of `data/SOURCE-SHA256`. The fourth entry applies to the earlier, separate Stage 1 control.

From the extracted archive root, reproduce the coverage and rational checks with Python 3.14 and no topology libraries.

```sh
sha256sum -c SHA256SUMS
sha256sum -c data/stage2/SHA256
sha256sum -c data/stage3/SHA256
nice -n 10 python3 -I code/stage2_ledger.py
nice -n 10 python3 -I code/stage3_check.py data/stage3/reflection.jsonl.gz
```

The expected results are `data/stage2/ledger-check.json` and `data/stage3/check.json`. The first checks key coverage and disjoint closures. The second checks rational arithmetic on the saved verified shape intervals, the pair counts, the distance distribution and the name-table comparison.

For regeneration of topological and interval certificates see [Stage 2](data/stage2/REPLAY.md) and [Stage 3](data/stage3/REPLAY.md). Use CPython 3.14.4, Regina 7.4.1, SnapPy 3.3.2 and snappy-manifolds 1.4 for exact topology. Use SageMath 10.10 with Python 3.13.18 and the same topology package versions for verified shapes. Use a single BLAS/OMP thread. The Stage 3 author run took 139.24 CPU seconds on an Intel i5-10400. The [independent review](REDTEAM-3.md) describes the fresh topological and verified geometry checks and identifies its [receipt](data/REDTEAM-3-CHECKS.txt).
