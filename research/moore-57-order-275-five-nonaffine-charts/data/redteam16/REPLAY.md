# Independent Stage 16 checks

From the campaign directory, on a host with GCC 15.2.0 and Python 3.14.4:

```sh
sha256sum -c data/stage16/SHA256SUMS
mkdir -p .scratch/redteam16
export TMPDIR="$PWD/.scratch/redteam16"
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/redteam16_leaf.cpp -o .scratch/redteam16/independent-leaf
for mu in 3 4 5 9; do
  nice -n 10 .scratch/redteam16/independent-leaf "$mu" > "data/redteam16/independent-$mu.txt"
done
nice -n 10 python3 -B code/redteam16_join.py
```

The Python comparison uses sets, not serialization order. Each solution row contains a multiplier, four cubic Fourier quadruples, and for each nonzero slope a count followed by that many (anchor, four singleton coefficients) records. The coverage columns after the multiplier give the sizes of the normalized and generic cubic domains, the count of singleton mask-pairs, the number of opposite-cubic pairs surviving both projection bins, the number of four-chart candidates after that join, and the exact solution count. In the Python join output the four counts per branch are normalized moment choices, indexed pairs passing the stabilized equations after restoration, pairs also passing the moving equations, and pairs excluded by the square count. The reviewed intermediate Lean file only checks two scalar facts; see `lean.txt`.
