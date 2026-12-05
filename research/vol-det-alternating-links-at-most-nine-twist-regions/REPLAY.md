# Replay the all-component certificate

Unpack the certificate archive into its own directory. Run the following from the archive root with Bash, g++ (C++20) and Python 3 (standard library).

```sh
sha256sum -c SHA256SUMS
mkdir -p work
nice -n 10 python3 code/check_atlas.py data/maps{2,3,4,5,6,7,8,9}.txt
nice -n 10 python3 code/constants.py 64 > work/first-table.txt
nice -n 10 python3 stage2/alt_bounds.py > work/second-table.txt
cmp work/first-table.txt stage2/bounds64.txt
cmp work/second-table.txt stage2/alt-bounds64.txt
nice -n 10 python3 redteam-2/intervals.py
nice -n 10 python3 stage3/check.py
nice -n 10 python3 stage3/check.py redteam-3/first redteam-3/second
nice -n 10 python3 redteam-3/spot.py
```

The two invocations of `check.py` account for saved shard transcripts. For two fresh sweeps, create the driver’s local active-status marker in this extracted archive. Run each line to completion before the next. The driver compiles C++20 with assertions enabled and lowers the computation priority. Its arguments identify disjoint half-open intervals in the size-nine atlas, with `small` covering sizes three through eight.

```sh
printf 'status: active\n' > PLAN.md
bash stage3/batch.sh first work/replay-first small 0:50 50:100
bash stage3/batch.sh first work/replay-first 100:150 150:175
bash stage3/batch.sh first work/replay-first 175:198
bash stage3/batch.sh second work/replay-second small 0:50 50:100
bash stage3/batch.sh second work/replay-second 100:125 125:150 150:175
bash stage3/batch.sh second work/replay-second 175:188 188:198
nice -n 10 python3 stage3/check.py work/replay-first work/replay-second
```

Each complete sweep covers 293 map representatives, 504,633 labeled fixed type parts and zero unresolved leaves. At nine twists there are 440,898 parts. The exact recursion margins are at least 93857/10¹² and 29/10⁹ in normalized units. Per-shard `.res` files must be empty. See `stage3/summary.log` and `redteam-3/replay.log` for the two saved runs. The certificate checks finite comparisons and arithmetic. Consult the article for the written reductions, the two-twist and Borromean arguments, and the geometric bounds.

The earlier separate knot proofs and replay packages are available from the [first edition](https://doi.org/10.5281/zenodo.24866511) and [second edition](https://doi.org/10.5281/zenodo.24867986). The third-edition theorem implies both of their statements directly.
