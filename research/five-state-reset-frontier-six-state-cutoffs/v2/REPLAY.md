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
