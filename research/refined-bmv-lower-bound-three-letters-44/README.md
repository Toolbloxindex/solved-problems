# The Refined Bessis-Moussa-Villani Lower Bound for All Three-Letter Bidegrees and Bidegree (4,4) in Every Dimension

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 1.0 (17 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25344301](https://doi.org/10.5281/zenodo.25344301) (Concept DOI: `10.5281/zenodo.25344300`)
- **Portfolio Page:** [www.tomdco.com/research/refined-bmv-lower-bound-three-letters-44](https://www.tomdco.com/research/refined-bmv-lower-bound-three-letters-44)
- **Classification:** Major Breakthrough (Tri-Family Audited)

## Main Results

1. **Refined BMV Lower Bound in Every Dimension for `min(n, m) <= 3` and `(n, m) = (4, 4)` (IQOQI Open Quantum Problem 40):** Proves the matrix trace inequality `(E_{n, m}): A_{n, m}(A, B) >= Tr((A^{n/m} B)^m)` for all `d x d` positive semidefinite matrices `A, B >= 0` and the exponential trace inequality `(L_{n, m}): A_{n, m}(e^alpha, e^beta) >= Tr(e^{n alpha + m beta})` for all `d x d` Hermitian matrices `alpha, beta` in EVERY finite complex dimension `d >= 1` whenever `min(n, m) <= 3` or `(n, m) = (4, 4)`. This covers every positive bidegree of total degree `n + m <= 8` and resolves all open three-letter and `(4, 4)` cases highlighted in Hägele (`arXiv:2611.00129v1`, Remark 7(ii)-(iii)).
2. **Complete Equality Characterization:** Proves that equality holds in `(E_{n, m})` for `m >= 2` if and only if `A B = B A` (while `m = 1` is an identity), and equality holds in `(L_{n, m})` if and only if `alpha beta = beta alpha`.
3. **Arbitrary Hermitian `B` Corollary at `(4, 4)`:** Proves as a direct consequence of the `5 x 5` positive definite opposite-vertex Gram kernel that `A_{4, 4}(A, B) >= Tr((A B)^4)` holds for every positive semidefinite `A >= 0` and EVERY Hermitian matrix `B = B^*`, with equality if and only if `A B = B A`.

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_bmv_lower.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_bmv_lower.py
```

Both modes exit with code `0`, `0` bytes stderr, and byte-identical `16`-line, `961`-byte stdout (SHA-256 `a03f1f9ae253349e451a3eb3a49f631d035ac1a8a625615737be85e841162f10`).
