# Replay and verification limits

From the root of the unpacked source archive, verify the SHA-256 manifest and replay the proof-critical checks using Python 3.14 and a C++20 compiler.

```sh
sha256sum -c reviewed-sources.sha256
mkdir -p .scratch/stage14
nice -n 10 python3 -B code/stage14_charts.py > .scratch/stage14/charts.txt
cmp .scratch/stage14/charts.txt data/stage14/charts.txt
nice -n 10 python3 -B code/stage14_slots.py > .scratch/stage14/slots.txt
cmp .scratch/stage14/slots.txt data/stage14/slots.txt
nice -n 10 python3 -B code/stage14_slots.py --inputs > .scratch/stage14/slots-input.txt
cmp .scratch/stage14/slots-input.txt data/stage14/slots-input.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage14_slot_replay.cpp -o .scratch/stage14/slots
nice -n 10 .scratch/stage14/slots < .scratch/stage14/slots-input.txt > .scratch/stage14/slots-replay.txt
cmp .scratch/stage14/slots-replay.txt data/stage14/slots-replay.txt
nice -n 10 python3 -B code/redteam14_check.py > .scratch/stage14/independent.txt
cmp .scratch/stage14/independent.txt data/redteam14/independent.txt
```

The [independent review](REDTEAM-14.md) gives the checks that validate the compressed input domain. The [full stage replay note](data/stage14/REPLAY.md) explains the count columns and documents the optional diagnostics. The stage and review used Python 3.14.4 and GCC 15.2.0. Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) checks four finite facts in [Stage14Central.lean](code/Stage14Central.lean), with the [Lean receipt](data/stage14/lean.txt). The written graph reduction and local-ring rank argument were independently AI-reviewed. Human expert review and an end-to-end Lean proof are pending.

The archive includes research notes and predecessor arguments for reproducibility. The edition claims the exactly-four-chart matching implication and its corollary using the separately cited four-chart bound.
