# Exact replay

From the extracted certificate archive root, use g++ 15.2.0 and Python 3.14.4, or compatible C++20 and Python 3 versions.

```sh
sha256sum -c stage2/SHA256SUMS
sha256sum -c data/SHA256SUMS
sed '/  redteam-2\/stanggassinger-v5.pdf$/d' redteam-2/SHA256SUMS | sha256sum -c -
nice -n 10 bash stage2/replay.sh
nice -n 10 bash code/replay.sh
nice -n 10 python3 redteam-2/spot.py
nice -n 10 python3 redteam-2/intervals.py
```

The two complete Stage 2 sweeps certify 440,898 labeled parts each. Expect
1,372,545,742 and 1,461,712,046 nodes and no residuals. The retained row has
117,401,428 placements, of which 41,940,381 have odd determinant. Every odd
placement satisfies the strict comparison. The manifests include the pinned
author and independent review reports and their recorded counters. A smoke
run checks only the first map.

The scripts are Apache-2.0. The articles, PDF and mathematical documentation
are CC BY 4.0. The review manifest also records a third-party Stanggassinger preprint.
Obtain that PDF separately through DOI 10.5281/zenodo.24281393 to check its hash.
