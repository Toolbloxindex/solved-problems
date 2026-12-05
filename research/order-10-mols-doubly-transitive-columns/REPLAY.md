# Replay the Stage 8 distinct-fixed-column theorem

Unpack the source archive, then run these commands from its root. The release includes the complete inventory and all 166 trees used for the theorem. The dated Stage 8 exploratory transitive pilots fall outside this release.

```sh
nice -n 10 sha256sum --quiet -c SHA256SUMS
nice -n 10 python3 -IB code/stage8_check_inventory.py data/stage8/distinct.tsv
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/stage4_verify.cpp -o redteam-8/replay-check
nice -n 10 python3 -IB redteam-8/replay.py
```

The final replay receipt is 166 cases, 6,466,916 nodes and 12,933,832 bytes. The independent census in `redteam-8/inventory.cpp` uses point stabilizers to check double transitivity. The exact-cover replay uses GCC 15.2.0 and CPython 3.14.4 in the independent review. The underlying published order-ten census is an external dependency. See the independent review for the reduction, controls and verification limits.
