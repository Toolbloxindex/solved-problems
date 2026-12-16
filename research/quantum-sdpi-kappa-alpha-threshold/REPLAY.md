# Reproduction Receipt: `quantum-sdpi-kappa-alpha-threshold`

## Verifier Metadata

- **Script:** `verify_quantum_sdpi.py` (171 lines, Python standard library `fractions` and `math` only; 0 floats, 0 true-divisions, 0 `assert` statements)
- **Script SHA-256:** `c1c107ba5e4a0aa104ce8e63c4cdb83c010650693c80d99ef46428a0baa32e9f`
- **Stdout SHA-256:** `02197f3eed61792f74d88aa27b7c23ab0f6f9c11e2e7ae644eee656ce95fbed6`
- **Preprint PDF SHA-256:** `5666fc28eb7d6accfb18de39b22977b77dcf22a24675be30bd61b4eda651cb02`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 verify_quantum_sdpi.py
prlimit --as=235000000:235000000 python3 -O verify_quantum_sdpi.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `0.37s`, peak RSS `12,380 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `0.39s`, peak RSS `12,412 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks

1. Exact Kraus orthogonality, output diagonal spectrum $(A, B, C)/Z$, disjoint matrix supports, coherence convolution identities, and primal algebraic-witness error margin $4\xi + \epsilon < 10^{-14}$ for the four-to-three-dimensional channel $E$ ($x = 3/65$, $t = 167/16$, $p = 10^{-8}$).
2. Contiguous exact integer dyadic interval coverage of $\alpha \in [0, 107667/1000000]$ across `157` intervals (maximum depth `26`) certifying $\Delta > 0$ and $L_2 > \max(D, L_1) + 10^{-14}$ via `math.isqrt` geometric-mean bisection with `10^36` scaling.
3. Exact rational verification of the independent two-copy check of Mergen's Wigner-Yanase failure and the exact correlated-reference erasure quotient $5/8 > 1/2$.
