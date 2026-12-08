# Reproduce the exact comparisons

Run from the package directory using Python 3.14.4. The first command reproduces the 253 rational gaps. The second runs the independent arithmetic checks, including 45 rival cycle partitions.

```sh
set -o pipefail
nice -n 10 python3 -B code/verify_stage2.py | diff -u data/stage2-batch-gaps.tsv -
nice -n 10 python3 -B code/redteam_stage2.py
sha256sum -c data/SHA256SUMS
sha256sum -c SHA256SUMS
```
