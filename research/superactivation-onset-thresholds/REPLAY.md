# Reproduction Receipt: `superactivation-onset-thresholds`

## Verifier Metadata

- **Script:** `verify_superactivation_onset.py` (432 lines, Python standard library `collections`, `fractions`, `functools`, and `math` only; 0 floats, 0 true-divisions, 0 `assert` statements)
- **Script SHA-256:** `18c7f586a881f4fb8c38562d1b9a303f25656f1c9e269122b6ea8342435103f7`
- **Stdout SHA-256:** `69b90530008c6bd3b3ae4536c5b96dd46fdec8122008cd80db9a27b1045cf710`
- **Preprint PDF SHA-256:** `db0f7d1b054b5a30cfab1ae02c14c2452a444a6ecf032e165fa733a6d99d9753`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 verify_superactivation_onset.py
prlimit --as=235000000:235000000 python3 -O verify_superactivation_onset.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `3.85s`, peak RSS `14,740 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `3.86s`, peak RSS `14,768 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks

1. Fourier character orthogonality, PPT/CPTP Choi entries, and untwisting identities for $\mathcal{P}_s$ across $1 \le s \le 22$, plus multi-dimensional share codes for $d \in \{2, 3, 4, 5, 8, 17\}$ and the $d = 2, s = 10$ one-shot router bound.
2. Unrestricted weak-measurement cloning converses proving $F_n(p_2) < 3/4$ for $n = 1, 2, 3, 4$ and $F_2(p_{10}) < 3/4$.
3. Exact two-angle shield threshold $s = 20$ across all `4,225` grid points at $s = 19$ (including exact $4 \times 4$ quadratic-extension fraction-free Schur-complement duals at both survivor positions) and the $s = 20$ witness (`> 75067/100000`).
4. All `120` exact integer-specified CPTP decoders ($D^{\mathsf{T}} D \le B^2 I$), Walsh normalization identities, and dual-method lower bounds for the 16-use signed asymmetric code certifying $\lfloor 10^{10} L_{16}\rfloor = 7500096306 > 7500000000$.
