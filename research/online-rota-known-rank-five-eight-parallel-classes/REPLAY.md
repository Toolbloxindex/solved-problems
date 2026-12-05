# Replay

Download the source archive and the separate certificate from the DOI record. Unpack the source archive, put the compressed certificate at `data/stage9/strategy.txt.zst`, and run from the source directory. The recorded runs used G++ 15.2.0 and Zstandard 1.5.7 on an Intel Core i5-10400.

```sh
sha256sum -c SHA256SUMS
sha256sum -c data/stage9/SHA256SUMS
mkdir -p scratch/stage9
nice -n 10 python3 -I code/corank3_census_audit.py data/stage8/hosts.tsv
nice -n 10 python3 -I code/online_small5_scope.py data/stage8/hosts.tsv
nice -n 10 zstd -qdc data/stage9/strategy.txt.zst > scratch/stage9/strategy.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/online_small5_check.cpp -o scratch/stage9/matching
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/redteam9_policy.cpp -o scratch/stage9/hall
nice -n 10 scratch/stage9/matching data/stage8/hosts.tsv scratch/stage9/strategy.txt > scratch/stage9/matching.tsv
cmp scratch/stage9/matching.tsv data/stage9/replay.tsv
nice -n 10 scratch/stage9/hall data/stage8/hosts.tsv scratch/stage9/strategy.txt > scratch/stage9/hall.tsv
cmp scratch/stage9/hall.tsv data/redteam-9/independent-replay.tsv
nice -n 10 python3 -I code/online_small5_controls.py scratch/stage9/matching data/stage8/hosts.tsv scratch/stage9/strategy.txt scratch/stage9
```

Expect 244 winning roots, 3,710,116 records, 171,474,492 replies, 36,518,617 terminal positions and 1,812,202,997 terminal matches in the matching checker. All seven mutations must be rejected. The [full proof and certificate format](KNOWN-HOST-ONLINE-RANK-FIVE.md), [independent review](REDTEAM-9.md), and [source and precedence notes](PRIORITY.md) describe the checks and the provenance of the host census.
