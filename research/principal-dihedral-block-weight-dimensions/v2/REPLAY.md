# Supporting calculations

Extract the supporting archive and run from its root using CPython 3.14.4 and Bash. The written proof establishes the infinite result. Both replays are finite, and the independent replay computes idempotents, local dimensions and global simple counts.

```sh
set -euo pipefail
sha256sum -c stage-2-evidence/SHA256SUMS
sha256sum -c redteam-2/SHA256SUMS
nice -n 10 python3 -I stage-2-evidence/check_small.py | diff -u stage-2-evidence/small-local.jsonl -
nice -n 10 python3 -I redteam-2/independent.py | diff -u redteam-2/independent.txt -
```

The first-edition matrix and Python replays are preserved at [version 1](https://doi.org/10.5281/zenodo.24868071).
