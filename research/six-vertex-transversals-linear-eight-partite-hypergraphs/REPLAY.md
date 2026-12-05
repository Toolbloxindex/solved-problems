# Replay

Extract the supporting archive and run from its root with Bash, CPython 3.14.4 (or compatible Python 3), diff and sha256sum.

```sh
set -o pipefail
sha256sum -c data/SHA256SUMS
sha256sum -c review-checksums.txt
nice -n 10 python3 -I code/certificate.py | diff -u data/certificate.json -
nice -n 10 python3 -I code/partitions.py | diff -u data/control-checks.json -
nice -n 10 python3 -I redteam-1/check.py | diff -u redteam-1/independent.txt -
```

The Python checks corroborate the written proof and verify published controls. The theorem is machine-reviewed only. Human expert review and Lean formalization remain pending.
