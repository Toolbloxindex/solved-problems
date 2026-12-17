# The Refined Bessis-Moussa-Villani Lower Bound for All Three-Letter Bidegrees and Bidegree (4,4) in Every Dimension

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 2.0 (17 December 2026; adds complete zero-sorry Lean 4 formalization)
- **Zenodo DOI:** [10.5281/zenodo.25361586](https://doi.org/10.5281/zenodo.25361586) (Concept DOI: `10.5281/zenodo.25344300`; supersedes v1.0 `10.5281/zenodo.25344301`)
- **Portfolio Page:** [www.tomdco.com/research/refined-bmv-lower-bound-three-letters-44](https://www.tomdco.com/research/refined-bmv-lower-bound-three-letters-44)
- **Machine-Checked Lean 4 Formalization:** [verify/lean4](verify/lean4) (`12,158` lines across `12` modules, `0` sorry, `0` warnings under `-DwarningAsError=true`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
- **Classification:** Major Breakthrough (Tri-Family Audited + Lean 4 Machine-Checked)

## Main Results

1. **Refined BMV Lower Bound in Every Dimension for `min(n, m) <= 3` and `(n, m) = (4, 4)` (IQOQI Open Quantum Problem 40):** Proves the matrix trace inequality `(E_{n, m}): A_{n, m}(A, B) >= Tr((A^{n/m} B)^m)` for all `d x d` positive semidefinite matrices `A, B >= 0` and the exponential trace inequality `(L_{n, m}): A_{n, m}(e^alpha, e^beta) >= Tr(e^{n alpha + m beta})` for all `d x d` Hermitian matrices `alpha, beta` in EVERY finite complex dimension `d >= 1` whenever `min(n, m) <= 3` or `(n, m) = (4, 4)`. This covers every positive bidegree of total degree `n + m <= 8` and resolves all open three-letter and `(4, 4)` cases highlighted in Hägele (`arXiv:2611.00129v1`, Remark 7(ii)-(iii)).
2. **Complete Equality Characterization:** Proves that equality holds in `(E_{n, m})` for `m >= 2` if and only if `A B = B A` (while `m = 1` is an identity), and equality holds in `(L_{n, m})` if and only if `alpha beta = beta alpha`.
3. **Arbitrary Hermitian `B` Corollary at `(4, 4)`:** Proves as a direct consequence of the `5 x 5` positive definite opposite-vertex Gram kernel that `A_{4, 4}(A, B) >= Tr((A B)^4)` holds for every positive semidefinite `A >= 0` and EVERY Hermitian matrix `B = B^*`, with equality if and only if `A B = B A`.

## Lean 4 Verification (`verify/lean4/`)

See [verify/lean4/VERIFICATION.md](verify/lean4/VERIFICATION.md) and [verify/lean4/STATEMENT_CHECK.md](verify/lean4/STATEMENT_CHECK.md).

```bash
cd verify/lean4
lake build
lake env lean RefinedBMV/AxiomsCheck.lean
```

All `26` checked theorems and numbered results (including `RefinedBMV.refined_bmv_theorem1_part1`, `RefinedBMV.refined_bmv_theorem1_part2_normedSpace_exp`, `RefinedBMV.refined_bmv_total_degree_le_eight`, `RefinedBMV.refined_bmv_44_hermitian`, and `RefinedBMV.refined_bmv_33`) build with `0` errors / `0` warnings and depend exclusively on `[propext, Classical.choice, Quot.sound]`.

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_bmv_lower.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_bmv_lower.py
```

Both modes exit with code `0`, `0` bytes stderr, and byte-identical `16`-line, `961`-byte stdout (SHA-256 `a03f1f9ae253349e451a3eb3a49f631d035ac1a8a625615737be85e841162f10`).
