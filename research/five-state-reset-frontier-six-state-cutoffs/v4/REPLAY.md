# Replay

The archive contains map IDs, reset words, C++ enumeration, Python witness checks, and recorded independent runs. Map ID digits in base n, least significant first, are the images of states from 0 to n−1. Each word lists map IDs in application order. The pinned working manuscript is included as historical provenance for the manifest. The published PDF reflects the subsequent independent checks.

From the extracted archive root, on Linux with GCC supporting C++20 and POPCNT and Python 3, run:

```sh
sha256sum -c data/stage3/SHA256SUMS
bash code/stage3_replay.sh
mkdir -p .scratch
nice -n 10 g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra -Wpedantic code/redteam3_distances.cpp -o .scratch/distances
nice -n 10 .scratch/distances 5 3 2220 2
nice -n 10 .scratch/distances 5 4 1320 2
nice -n 10 .scratch/distances 5 5 408 2
nice -n 10 .scratch/distances 5 6 204 1
nice -n 10 .scratch/distances 5 6 216 0
nice -n 10 python3 -I -B code/redteam3_witnesses.py
```

The independent distance checker uses mode 0 for synchronizing at least the threshold, mode 1 for exact and mode 2 to include nonsynchronizing alphabets. Each listed cutoff should print EXHAUSTED and exit zero. The controls and lower survivors are recorded in `data/redteam-3/distances.txt`. A survivor exits 1 and prints its alphabet. The original upper wrapper requires completed searches with no candidate leaves at the cutoff or an independent PASS. Timeouts and capped runs are exploratory only. The six-state threshold-five example is a lower witness. The archive was checked with GCC 15.2.0 and Python 3.14.4. No human expert audit or Lean verification is claimed.

## Version 2

The author upper runs use the same map encoding and cover all profile orbits as listed in `data/stage4/upper.tsv`. The archive contains both author and independent programs, the pinned result, the completed fixed-cutoff logs, and the threshold-five alphabet IDs. Experimental paths are excluded from the upper evidence; the author manifest also lists the historical pilot source.

```sh
sha256sum -c data/stage4/SHA256SUMS
sha256sum -c data/redteam-4/SHA256SUMS
bash code/stage4_replay.sh logs
bash code/stage4_replay.sh
mkdir -p .scratch/redteam-4
nice -n 10 g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra -Wpedantic code/redteam4_layers.cpp -o .scratch/redteam-4/layers
nice -n 10 .scratch/redteam-4/layers 6 5 10800 1
nice -n 10 .scratch/redteam-4/layers 6 6 9500 0
nice -n 10 python3 -I -B code/redteam4_witnesses.py
```

The independent upper searches each visit 16142 orbits and should print EXHAUSTED with 3976318 and 4388375 nodes respectively and exit zero. The first cutoff uses a required letter of rank at most four. The size of the full rank-five/six pool then gives the unrestricted 11519 upper bound and uniqueness. The second cutoff permits all letter ranks and includes possible nonsynchronizing survivors. A run log is a replay receipt for an exhaustive search. No portable upper certificate, Lean proof or human expert confirmation is claimed.

## Version 3

Use Linux with GCC 15.2.0, Python 3.14.4, POPCNT, Bash, ripgrep and patch.
From the extracted archive root, the original completed runs can be
checked quickly. The full replay independently recomputes the cases
documented in the upper logs. It takes several minutes per group on
the reported Intel i5-10400.

~~~sh
sha256sum -c data/stage5/SHA256SUMS
sha256sum -c data/redteam-5/SHA256SUMS
nice -n 10 python3 -IB code/stage5_audit.py
nice -n 10 python3 -IB code/stage5_witness.py
nice -n 10 python3 -IB code/redteam5_boundaries.py
bash code/stage5_replay.sh
mkdir -p .scratch/redteam-5
export TMPDIR="$PWD/.scratch/redteam-5"
for source in rank unrestricted; do
    nice -n 10 g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra -Wpedantic \
        "code/redteam5_${source}.cpp" -o ".scratch/redteam-5/$source"
done
nice -n 10 .scratch/redteam-5/rank 3120
nice -n 10 .scratch/redteam-5/rank 3119
for shard in 0 1 2; do
    nice -n 10 .scratch/redteam-5/unrestricted 5000 3119 "$shard" 3
done
~~~

Both rank searches cover 5096 roots. At cutoff 3120 there are no
surviving alphabets. At 3119 the only surviving pool is the
distinguished-state family up to relabeling. The three unrestricted
shards together exhaust 16142 roots at cutoff 5000 with no survivor.
See REDTEAM-5.md and the logs in data/redteam-5 for exact counts and
timing. The reviewed working manuscript and its draft assurance
statement are included for provenance. The published paper records the
subsequent independent reproductions and the related-work correction.

## Version 4

Stage 6 uses big-endian map identifiers in its archived pair witnesses.
Read data/stage6/README.md for the map conventions and complete run
settings. The two independent rank-four implementations use different
graph orbit orders.

~~~sh
sha256sum -c data/stage6/SHA256SUMS
sha256sum -c data/redteam-6/SHA256SUMS
nice -n 10 python3 -IB code/stage6_audit.py
nice -n 10 python3 -IB code/stage6_witnesses.py
nice -n 10 python3 -IB code/redteam6_witnesses.py
bash code/stage6_replay.sh
mkdir -p .scratch/redteam-6
export TMPDIR="$PWD/.scratch/redteam-6"
for check in pairs cutoff; do
    nice -n 10 g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic \
        "code/redteam6_$check.cpp" -o ".scratch/redteam-6/$check"
done
nice -n 10 .scratch/redteam-6/pairs
nice -n 10 .scratch/redteam-6/cutoff 3130 3 1 156
nice -n 10 .scratch/redteam-6/cutoff 3500 4 1 156
~~~

The independent pair check should find 3129 as the largest
nonsynchronizing alphabet, exhaust 9428 nodes at synchronizing cutoff
2520, and retain its 2519 positive control. The independent rank-three
and rank-four cutoffs should exhaust 8403142 and 16398202 nodes,
respectively. The full author wrapper includes intermediate completed
cutoffs in addition to the decisive rows at 3130 and 3500.
