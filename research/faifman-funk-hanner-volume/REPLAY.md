# Exact rational verification

The paper proves a sharp normalized second pairing-moment bound for origin-symmetric 3-polytopes with at most eight vertices or facets and derives small-radius Funk comparisons. The proof reduces the sign check to two tensor Bernstein coefficient arrays on the unit cube. The replay uses the Python 3.14.4 standard library. The independently written verifier reconstructs the arrays by hull integration and interpolation. The analytic and geometric arguments received independent AI review. Human specialist review is pending. No part is formalized in Lean.

Run in the extracted replay directory.

```sh
sha256sum -c SHA256SUMS
mkdir -p .scratch
nice -n 10 python3 -B code/cap_grid.py .scratch/cap-grid.csv
cmp data/cap-grid.csv .scratch/cap-grid.csv
nice -n 10 python3 -B code/certify_eight.py .scratch/cap-grid.csv > .scratch/eight-vertex-certificate.txt
cmp data/eight-vertex-certificate.txt .scratch/eight-vertex-certificate.txt
nice -n 10 python3 -B code/check_bernstein.py > .scratch/bernstein-transform.txt
cmp data/bernstein-transform.txt .scratch/bernstein-transform.txt
nice -n 10 python3 -B redteam-1/verify.py
```

The two chamber certificates have 171 and 179 positive coefficients and 45 and 221 zero coefficients, respectively. Their full array digests and the exact hull cross-check counts appear in `data/eight-vertex-certificate.txt`. The independent verifier reconstructs the arrays from 216 and 700 exact hull pairs and recovers the same digests. The replay log records the software, hardware, and elapsed times.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
