# Finite verification replay

The archive contains the exact Python checker, six deterministic graph records and a summary in JSON Lines. The checker compares Buchberger elimination of the defining incidence map with the proposed bases. It checks all 27 odd-edge link prefixes and 12 cycle-deletion branches in the four positive examples, and two negative controls. The original run used Python 3.14.4.

From the extracted archive root, use Bash:

```sh
set -o pipefail
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/verify_stage2.py | diff -u data/stage2-replay.jsonl -
```

The expected diff is empty. The proof of the infinite families is in the paper. Independent AI review used a separate exact implementation over the rationals. The released replay is the primary checker.
