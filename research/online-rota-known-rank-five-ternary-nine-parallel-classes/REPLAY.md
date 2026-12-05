# Replay the nine-point ternary certificates

Extract the source archive and the separate policies tar into the same empty directory. The latter contains 277 independently compressed Zstandard streams in `data/stage10/policies/`. Run the following from the extracted directory with Bash, a C++20 compiler, Python 3 and Zstandard.

```sh
sha256sum -c SHA256SUMS
sha256sum -c data/stage10/SHA256SUMS
mkdir -p scratch/stage10
nice -n 10 g++ -std=c++20 -O3 code/ternary9_census_check.cpp -o scratch/stage10/census_check
nice -n 10 scratch/stage10/census_check data/stage10/census.tsv
nice -n 10 g++ -std=c++20 -O3 code/ternary9_check.cpp -o scratch/stage10/check
nice -n 10 python3 -I -B code/ternary9_replay.py > matching-replay.tsv
nice -n 10 g++ -std=c++20 -O3 code/redteam10_replay.cpp -o scratch/stage10/check-independent
set -o pipefail
for i in $(seq 276 -1 0); do
  nice -n 10 zstd -qdc "data/stage10/policies/$(printf '%03d' "$i").zst" |
    nice -n 10 scratch/stage10/check-independent data/stage10/census.tsv "$i" || exit 1
done > independent-replay.tsv
```

Compare the first 11 tab-separated columns of `matching-replay.tsv` with `data/redteam-10/author-replay.tsv`. Compare the first 10 of `independent-replay.tsv` with `data/redteam-10/independent-replay.tsv`. The archived final columns give recorded times. The expected totals are in `data/redteam-10/comparison.json`. The reviewed manuscript specifies the byte-level record format. See the independent review for the scope of the exact computations and verification limits.
