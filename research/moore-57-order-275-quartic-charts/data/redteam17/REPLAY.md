# Stage 17 independent review receipts

Run from the campaign directory. Review base `653e6c946a3e3bc8581412d6718bfb2b789da091`; Python 3.14.4, GCC 15.2.0, Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). Figures and HTTP inputs are logged separately. No published records or pinned inputs were modified.

```sh
sha256sum -c data/stage17/SHA256SUMS
sha256sum -c data/stage13/SHA256SUMS
nice -n 10 python3 -B code/redteam17_check.py
D=.scratch/redteam17
mkdir -p "$D"
patch -o "$D/rebuilt.cpp" code/stage10_rotating.cpp < code/stage13_all.patch
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror "$D/rebuilt.cpp" -o "$D/all"
for m in 0 1 2; do
  nice -n 10 "$D/all" "$m" > "$D/all-$m.txt"
  cmp "$D/all-$m.txt" "data/stage13/all-$m.txt" || exit 1
done
nice -n 10 g++ -std=c++20 -O3 code/redteam14_two_edge.cpp -o "$D/two-edge"
nice -n 10 "$D/two-edge" > "$D/two-edge.txt"
LC_ALL=C nice -n 10 sort "$D/two-edge.txt" > "$D/2a.sorted"
LC_ALL=C nice -n 10 sort data/stage13/all-2.txt > "$D/2b.sorted"
cmp "$D/2a.sorted" "$D/2b.sorted"
```

For the remaining author replays use [the Stage 17 commands](../stage17/REPLAY.md), directing new outputs to `.scratch/redteam17`. In particular, run `stage17_quartic.py` (and then `stage17_image.py`) in a scratch shadow of the campaign containing copies of the two scripts and `data/stage17/charts.txt` and a link to the original `data/stage13`; the quartic script writes its ledger under its inferred campaign root. Compare the new ledger and receipts to the pinned files. The low-degree pilot was reproduced as supplied, not independently recoded. Lean was run with two threads using the existing lock via a read-only descriptor and the 8 GiB memory admission threshold. Its scope is four scalar identities.
