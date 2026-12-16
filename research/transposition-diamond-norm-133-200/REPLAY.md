# Deterministic Replay Record: `transposition-diamond-norm-133-200`

## Standalone Verification Commands

```bash
prlimit --as=235000000:235000000 python3 verify_transposition_diamond.py
prlimit --as=235000000:235000000 python3 -O verify_transposition_diamond.py
```

## Recorded Outputs and Digests

- **Script:** `verify_transposition_diamond.py` (160 lines, Python 3 stdlib `fractions` and `math` only; 0 floats, 0 true-divisions, 0 `assert` statements)
- **Script SHA-256:** `5fead0869630f60ef1634546e9f34d17935b6a2845621ede2ff848bfe80c2718`
- **Normal mode (`python3`):** exit `0`, elapsed `0.03s`, peak RSS `12,204 KiB` (`11.9 MiB`)
- **Optimized mode (`python3 -O`):** exit `0`, elapsed `0.04s`, peak RSS `12,168 KiB` (`11.9 MiB`)
- **Byte-identical stdout SHA-256:** `a463620057ca42140eaf476b13a8731849872e95fb9fdeda1806f66296b09abd`

```text
Exact arithmetic and geometric vector checks passed
d=3 upper 7/11 coefficient minima in millionths [303]
d=4 upper 1299/2000 coefficient minima in millionths [460]
d=5 upper 131/200 coefficient minima in millionths [837]
d=6 upper 329/500 coefficient minima in millionths [483]
uniform upper 133/200 coefficient minima in millionths [334, 9]
All certificates passed
```

## Supplementary Matrix Verification

Independently of the scalar rational certificates, an external NumPy matrix test suite verified every operator-theoretic inequality in Sections 2-5 across `600` random and near-extremal common-marginal Hermitian matrices in dimensions `d = 3..6` (`280` in the refined `Q'` regime), `50` qubit matrices, and the `1/sqrt(2)` non-shared-marginal saturation witness, with `0` failures.
