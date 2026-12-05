# Replay the eleven-point bound

Run in the extracted companion archive. The audited proof is in
[COVER-11.md](COVER-11.md). The independently replayed proof and tests
are described in [REDTEAM-2.md](REDTEAM-2.md). Use a C++20 compiler with
128-bit signed integer support and Python 3.10 or later. GCC 15.2.0 and
Python 3.14.4 were used for the recorded runs.

Download the three full ZIPs from [Panorias v1.1](https://doi.org/10.5281/zenodo.24186293)
and put them in `.work/`.

- `Heilbronn10_Certificates_M4_v1.1.zip`
- `Heilbronn10_Certificates_M5_v1.1.zip`
- `Heilbronn10_Certificates_M6_v1.1.zip`

The replay reads one hash-checked split-tree member per ZIP. It reconstructs
both closed children of every split, then runs the eleven-point checker
on the resulting boxes. It uses no upstream closure labels or executable
code. Start with a fresh `.work/audit-shards` directory name.

```sh
sha256sum -c data/stage2-SHA256SUMS
nice -n 10 g++ -pipe -std=c++20 -O3 -Wall -Wextra -DAUDIT_CORNERS code/cover11.cpp -o .work/cover11
nice -n 10 python3 -I code/replay_stage2.py .work/cover11 .work .work/audit-shards --workers 4
nice -n 10 g++ -pipe -std=c++20 -O2 -Wall -Wextra -Wno-return-type -fsanitize=undefined -fno-sanitize-recover=all code/redteam2-probe.cpp -o .work/probe
nice -n 10 python3 -I code/redteam2-check.py .work/cover11 .work/probe .work .work/audit-shards
nice -n 10 python3 -I code/check_stage2_controls.py .work/cover11
nice -n 10 python3 -I code/check_goldberg.py > .work/goldberg.csv
cmp data/goldberg11-determinants.csv .work/goldberg.csv
```

A successful replay closes exactly 240, 838 and 2,607 support leaves for
F4, F5 and F6, respectively, with zero unresolved. The reviewer compared
every leaf counter, checked the support partition independently and used
separate test oracles. It was an independent AI review. There is no Lean
proof or human expert check. See [the recorded runtimes and controls](code/STAGE-2-REPLAY.md).
