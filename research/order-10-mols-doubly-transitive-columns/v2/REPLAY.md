# Replay the symmetric column group proof

Unpack the source archive, then run from its root using CPython 3.14 and GCC with libstdc++. Full all-even replay uses the 6,248 two-byte-pivot trees in this archive. The independently reviewed common-fixed-column exclusion is a separate dependency. Its certificates and replay instructions are available in the linked edition. [Common-fixed-column edition](https://doi.org/10.5281/zenodo.24866738)

```sh
nice -n 10 sha256sum --quiet -c SHA256SUMS
nice -n 10 python3 -IB code/stage8_check_inventory.py data/stage8/distinct.tsv
nice -n 10 python3 -IB code/stage9_groups.py data/stage9/transposition-words.tsv data/stage9/group-targets-verified.txt
cmp data/stage9/group-targets.txt data/stage9/group-targets-verified.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/stage9_cache.cpp -o data/stage9/verify
nice -n 10 python3 -B code/stage9_replay.py --batch sweep --jobs 5 --case-list data/stage9/group-targets.txt --receipts data/stage9/group-receipts.jsonl --require-exclusions --checker data/stage9/verify
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/stage4_verify.cpp -o redteam-8/replay-check
nice -n 10 python3 -IB redteam-8/replay.py
```

The expected all-even totals are 6,248 cases, 665,058,690 pivot nodes and 1,330,117,380 tree bytes. The expected intransitive totals are 166 cases, 6,466,916 nodes and 12,933,832 bytes. See the pinned review for the separate direct solver, controls and limits of the replay. The order-three comparison exclusion uses the published order-ten census. [Stage 9 independent review](REDTEAM-9.md)
