# Replay and verification

The released theorem concerns a faithful rotating `SmallGroup(275,3)` action on an `srg(3250,57,0,1)`. The fixed-graph and quotient reductions are written mathematics. The finite row-cover checks use independent exact implementations. The graph-to-finite reduction has independent AI review. Human expert review and an end-to-end Lean proof are pending. See the [pinned result](ORDER275-NONAFFINE-CHARTS.md), [independent review](REDTEAM-12.md), and [stage report](STAGE-12.md) for proof dependencies and replay details.

Run from the root of the unpacked source archive. The reviewed runs used GCC 15.2.0 and Python 3.14.4.

```sh
set -eu
mkdir -p .scratch/replay
sha256sum -c reviewed-sources.sha256
nice -n 10 python3 -B code/stage12_moments.py > .scratch/replay/moments.txt
cmp .scratch/replay/moments.txt data/stage12/moments.txt
nice -n 10 python3 -B code/stage12_verify.py --final
nice -n 10 python3 -B code/redteam12_check.py > .scratch/replay/independent.txt
cmp .scratch/replay/independent.txt data/redteam12/independent.txt

for implementation in rows replay; do
    nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Werror "code/stage12_${implementation}.cpp" -o ".scratch/replay/$implementation"
    for mu in 3 5; do
        nice -n 10 ".scratch/replay/$implementation" "$mu" < data/stage12/moments.txt > ".scratch/replay/$implementation-$mu.txt"
        cmp ".scratch/replay/$implementation-$mu.txt" "data/stage12/$implementation-$mu.txt"
    done
done
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra code/stage11_pair_replay.cpp -o .scratch/replay/zero-anchor
nice -n 10 .scratch/replay/zero-anchor < data/stage11/pair-input.txt > .scratch/replay/zero-anchor.txt
cmp .scratch/replay/zero-anchor.txt data/redteam12/zero-anchor-pair.txt

nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra code/stage10_rotating.cpp -o .scratch/replay/quotient
for m in 0 1 2; do
    nice -n 10 .scratch/replay/quotient "$m" > ".scratch/replay/compressed-$m.txt"
    cmp ".scratch/replay/compressed-$m.txt" "data/stage10/compressed-$m.txt"
done
```

The two Stage 12 implementations cover 548 multiplier-3 cases and 682 multiplier-5 cases. The review independently reran the exhaustive bitset implementation, matched control cases with the direct recursion, and replayed all 78 zero-anchor cases. The 54 compressed quotient keys are from the earlier independently reproduced enumeration. The five stored four-chart central profiles satisfy the central projection only.
