# Deterministic Replay Record: `parking-polytopes-3param-magic`

## Standalone Verification Commands

```bash
prlimit --as=235000000:235000000 python3 verify_parking3.py
prlimit --as=235000000:235000000 python3 -O verify_parking3.py
```

## Recorded Outputs and Digests

- **Script:** `verify_parking3.py` (Python 3 stdlib `fractions`, `functools`, `itertools`, `math` only; 0 floats, 0 true-divisions, 0 `assert` statements)
- **Script SHA-256:** `d3156ef8ceb6dea524b3514bbca9fe0b97037372b8c7462a54c6c19f5fcdb7e2`
- **Normal mode (`python3`):** exit `0`, elapsed `4.61s`, peak RSS `24,224 KiB` (`23.7 MiB`)
- **Optimized mode (`python3 -O`):** exit `0`, elapsed `4.29s`, peak RSS `24,332 KiB` (`23.8 MiB`)
- **Byte-identical stdout SHA-256:** `da1496797278367c3067c99d558d4e2a7d199c145065fc8f33fb07c20645a530`

```text
OK  Ten bootstrap steps, constant continuation and forest checks
OK  Universal ratios, 53 direct pairs and exact residual partition
OK  D=3 certificates for 19 pairs, 10 blocks and 2 boundary series
OK  All thresholds through N=25, direct convolutions and Abel weights
OK  Prefactor, boundary margins, both Vandermonde cases and polynomial bounds
OK  Both cubic identities on full grids, shifted supports and boundary examples
OK  Factorization on full theta grids through n=10, scaling and derivative samples
OK  736 positive monomials from independent slice interpolation for n=4 to 7
OK  83 counts on 18 polytopes by inequalities, slices and formula
OK  Sign and exact Sturm tests on 85 distinct polytopes through n=20
OK  Both dimension 14 counterexamples reproduced outside the family
All exact checks passed.
```
