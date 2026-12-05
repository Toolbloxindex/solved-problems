# Replay the twelve- and fourteen-vertex witnesses

Both upper bounds use written analytic proofs. This archive checks the two explicit witnesses and supplies independent cross-checks.

1. Extract the archive in an empty directory and change into it. Run `sha256sum -c SHA256SUMS`.
2. Run `nice -n 10 python3 -I -B code/check_supports.py` and `nice -n 10 python3 -I -B code/check_supports14.py`. Expect 56 and 76 strictly exposed edges in 28 and 38 antipodal orbits, respectively, with all inputs extreme and rank four.
3. Run `nice -n 10 python3 -I -B code/verify.py --input data/witness12.json --both` and repeat with `data/witness14-small.json`. The independent facet and polar algorithms agree on the labelled edges in each case.
4. Run `nice -n 10 python3 -I -B redteam-2/check.py` to check both labelled edge sets by integer cofactor separation in a quotient. The script also checks 1,562 missing-pair sets, 46,080 planar order/sign assignments, and a three-way tie in the planar circuit.

Points are indexed from zero with representatives first, then their negatives in the same order. At twelve vertices the JSON records specify `endpoints` and a rational functional `c` with common value 1 and strictly smaller values at the other ten points. At fourteen vertices a record `[i,j,h,a0,a1,a2,a3]` specifies endpoints with common value `h`, integer functional coefficients, and strictly smaller values at all twelve other points. In both formats negating the functional certifies the opposite edge. The rank and incidence checks certify the dimension and vertex counts.

The replayers use the Python standard library and were tested with Python 3.14.4. Keep assertions enabled. Text, PDF and data are CC BY 4.0. Code is Apache-2.0.
