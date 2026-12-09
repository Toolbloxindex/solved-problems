# Exact arithmetic checks

The all-order proofs are given in the paper. This archive replays their finite computational checks. The signed-row census compares the deletion counts in the two models for all six admissible order and width pairs through order 7 and checks the second-moment formulas at orders 6 through 8. The Gog transfer and Gangl Pfaffian agree through order 10 and the equal-cut counts match the closed formula. The output is tab-separated text backed by exact integer and rational arithmetic. The manuscript replay used CPython 3.14.4 on an Intel Core i5-10400.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -IB code/check_two_cutoffs.py > actual.tsv
diff -u data/stage2.tsv actual.tsv
```
