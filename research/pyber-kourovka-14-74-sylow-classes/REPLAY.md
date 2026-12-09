# Finite class-count verification

The article proves the general results by a written group-theoretic argument. These exact computations illustrate its hypotheses and conclusions.

Run from the root of the extracted verification archive with Python 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/verify_stage2.py | diff -u data/stage-2-centralizers.txt -
nice -n 10 python3 -IB code/verify_redteam2.py | diff -u data/redteam-2-independent.txt -
```

The first implementation enumerates conjugacy orbits and matches the totals from the prime-to-$p$ centralizer decomposition. The second uses separate code to count commuting lifts and verify the same class counts; it also checks three further examples. The plain-text outputs are machine-checkable by replay.
