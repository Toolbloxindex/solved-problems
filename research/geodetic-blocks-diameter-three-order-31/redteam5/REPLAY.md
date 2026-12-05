# Stage 5 red-team replay

Use the [Stage 5 build instructions](../stage5/REPLAY.md) with `.scratch/redteam5` for the build outputs. Name the rebuilt executables `search` and `partition`. The two replay commands and hash comparisons are in [replay.log](replay.log).

From the campaign directory:

```sh
nice -n 10 g++ -std=c++20 -O2 -I .scratch/redteam5 redteam5/partial_driver.cpp -o .scratch/redteam5/partial-primary
nice -n 10 g++ -std=c++20 -O2 -DSTAR_PARTITIONS -I .scratch/redteam5 redteam5/partial_driver.cpp -o .scratch/redteam5/partial-independent
nice -n 10 python3 -B -I redteam5/partial_oracle.py
nice -n 10 python3 -B -I redteam5/domain_count.py
```
