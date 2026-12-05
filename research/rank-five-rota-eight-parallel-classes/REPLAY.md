# Replay

Run from the root of the unpacked sources. The recorded replay used G++ 15.2.0, Python 3.14.4 and Zstandard 1.5.7 on an Intel Core i5-10400.

```sh
sha256sum -c SHA256SUMS
sha256sum -c data/stage8/SHA256SUMS
mkdir -p scratch/stage8
nice -n 10 python3 -I code/corank3_census_audit.py data/stage8/hosts.tsv
nice -n 10 zstd -qdc data/stage8/corank3.bin.zst > scratch/stage8/corank3.bin
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/redteam8_match.cpp -o scratch/stage8/direct
nice -n 10 scratch/stage8/direct data/stage8/hosts.tsv scratch/stage8/corank3.bin
```

Expect 244 hosts and a final row reporting 33,355,562 four-row multisets, 4,584,895 orbits, 215,853,228 direct fifth-basis matchings and 26,970,803 matchings with a fifth-row point outside the first four rows. The [full proof and certificate format](CORANK-THREE-RANK-FIVE.md) give the dual census, rank-inequality checker and malformed-stream controls. The [independent review](REDTEAM-8.md) describes the separate matching checker.
