# Numerical diagnostics

Run from the root of the unpacked replay archive with Python 3.14.4 and NumPy 2.3.5. The commands evaluate the finite and limiting kernels and compare the resulting tables with the supplied data.

```sh
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 -IB code/shifted_jacobi_check.py > primary.csv
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 -IB redteam-2/check.py > independent.csv
cmp data/shifted-jacobi-check.csv primary.csv
cmp redteam-2/check.csv independent.csv
```

The first calculation uses Legendre coefficients and two quadrature orders. The independent computation uses discrete contour averaging and real-space sine integrals. These are floating-point diagnostics. The analytic proof does not depend on them. Small platform-dependent differences can affect the final digits.
