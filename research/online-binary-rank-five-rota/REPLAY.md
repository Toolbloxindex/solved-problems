# Replay

Run from the root of the unpacked sources using G++ with C++20 support. The independent review used G++ 15.2.0 on an Intel Core i5-10400.

```sh
sha256sum -c SHA256SUMS
sha256sum -c data/stage7/SHA256SUMS
mkdir -p scratch/stage7
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/redteam7_check.cpp -o scratch/stage7/independent
nice -n 10 scratch/stage7/independent data/stage7/game.tsv
```

The independent replay should find orbit counts `1 16 390 390 16`, winning counts `1 1 93 85 1`, 15,082,368 winning position and row pairs, and 632 losing records. See [the full result](ONLINE-BINARY-RANK-FIVE.md) for the other three replay commands and the exact certificate format, and [the review](REDTEAM-7.md) for the independent method and corrupt-input controls.
