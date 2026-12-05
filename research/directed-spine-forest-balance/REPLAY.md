# Replay

Run from the root of the extracted sources with Python 3.14.4. The proof uses a written reduction at arbitrary order and exact arithmetic for the finite steps.

```sh
set -eo pipefail
sha256sum -c SHA256SUMS
sha256sum -c data/stage9-SHA256SUMS
nice -n 10 /usr/bin/python3 -Bu code/stage9_stem.py | diff -u data/stage9-stem.txt -
nice -n 10 /usr/bin/python3 -Bu code/redteam9_check.py | diff -u data/redteam9-independent.txt -
```

The author program verifies 7,407 inequalities for 1,299 short stems. The separate review program recomputes them through ideal traversals, checks 1,314 forest types through order eight, and verifies 80 atom cutoffs and 947 exact pairs of block compositions in the series-parallel argument. Tool versions, resource use, and limits appear in the Stage 9 report and independent review. The computations use Python's exact integer and rational arithmetic.
