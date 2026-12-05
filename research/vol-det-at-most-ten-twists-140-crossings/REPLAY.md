# Replay the exact ten-twist certificate

Unpack the certificate archive with Bash, g++ (C++20) and standard-library Python available. The archive contains the pinned rational tables, both implementations, saved transcripts and independent review artifacts. Run from the extracted archive root.

```sh
sha256sum -c SHA256SUMS
mkdir -p work
nice -n 10 python3 code/check_atlas.py data/maps10.txt
nice -n 10 python3 code/constants.py 64 > work/first-table.txt
nice -n 10 python3 stage2/alt_bounds.py > work/second-table.txt
cmp work/first-table.txt stage2/bounds64.txt
cmp work/second-table.txt stage2/alt-bounds64.txt
nice -n 10 python3 redteam-2/intervals.py
nice -n 10 python3 stage4/ev10.py
nice -n 10 python3 stage4/check.py
nice -n 10 python3 redteam-4/independent.py
nice -n 10 python3 redteam-4/scalar.py
```

For two fresh sweeps, create the local status marker required by the driver. This is only for the extracted replay package.

```sh
printf 'status: active\n' > PLAN.md
bash stage4/replay.sh work/replay
```

The driver recompiles with assertions enabled and compares stdout byte for byte with the pinned adaptive run and the five fixed-cutoff shards. Each complete sweep covers 4,719,871 labeled map/type parts, with no failing carrier at 140. See stage4/summary.log for counts and the limiting test profile. The executable checks verify the finite comparisons. The article explains the written reductions and the geometric input. The [third edition](https://doi.org/10.5281/zenodo.24869528) provides the prior at-most-nine theorem's full replay package and links to the two earlier knot proofs.
