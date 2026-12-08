# Finite verification replay

The proof of nonnegative coefficients for every multivariate q,t-Kostka polynomial is a written proof. The independent AI review and exact finite computations support the verification described in the paper. Human specialist review and Lean kernel verification remain pending.

From the extracted archive, run the following commands with Python 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/check_collision_complex.py
nice -n 10 python3 -B code/check_collision_characters.py
nice -n 10 python3 -I -B code/redteam_all_order.py
```

The first command checks the packaged files. The rank check computes 20 degree slices over the rationals. The character check recovers the full Schur characters of two small examples. The independent HHL checker tests eight tuples and 60 Schur slots with exact integer arithmetic. The expected records are in the data directory. The earlier order-two replay and outputs are available in the first edition. [First edition](https://doi.org/10.5281/zenodo.24986683)

Text and PDF are licensed CC BY 4.0. Code is licensed Apache-2.0.
