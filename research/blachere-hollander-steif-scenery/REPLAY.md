# Replay the finite diagnostics

Extract the replay archive and verify its contents with `sha256sum -c SHA256SUMS`. Run the following from the extracted directory with Python 3.14.4.

```sh
nice -n 10 python3 -I -B code/check_stage2.py
```

Compare the two output lines with `verification.txt`. The program checks inverse unfolding, insertion, cut counts, prefix factorization and finite cylinder comparisons using exact arithmetic. The paper proves the bounds at arbitrary horizons. A separate AI review checked the proof and additional finite instances. Human expert review and Lean formalization remain pending.
