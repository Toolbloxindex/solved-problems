# Replay the finite checks

Use Python 3.14.4 with its standard library. Run these commands from the extracted archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/replay.py controls
nice -n 10 python3 -I -B code/replay.py benchmark
nice -n 10 python3 -I -B code/mclaughlin.py
nice -n 10 python3 -I -B redteam/check_affine.py
```

Compare the controls verbatim with `data/controls.txt`, the benchmark except its last CSV column with `data/benchmark.csv`, the graph output except the CPU line with `data/mclaughlin.txt`, and the independent enumeration with `redteam/affine-check.txt`. The output gives exact checks on the finite cases listed in the paper. Proofs of the general statements are in the paper.

The text and PDF use CC BY 4.0. Code uses Apache-2.0.
