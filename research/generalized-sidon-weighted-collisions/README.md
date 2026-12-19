# Moment-Conditioned Paired Kernels and Improved Upper Bounds for Generalized Sidon Sets

**Author:** Tomás Correia (`research@tomdco.com`, ORCID: `0009-0002-4052-4142`)  
**Date:** 19 December 2026  
**Domain:** Additive Combinatorics / Harmonic Analysis  
**Zenodo DOI (v1.0):** `10.5281/zenodo.25420365` (Concept DOI: `10.5281/zenodo.25420364`)  
**Paper:** [paper.pdf](paper.pdf) (5 pages, `amsart`) and [paper.tex](paper.tex)  
**Verification:** Standalone zero-float Python 3.10+ suite (`bash verify/replay.sh`, see [REPLAY.md](REPLAY.md))

## Main Results

All terminating decimals denote exact rational numbers.

1. **Theorem 1 (Explicit `B_2[g]` upper bounds for every `N >= 1` and all `2 <= g <= 8`):**
   - `g = 2`: `F_2(2, N) < 2.2053961 sqrt(N) + 4.15` (vs Costa Sep 2026 `< 2.2848727`, `-3.48%`)
   - `g = 3`: `F_2(3, N) < 2.8328121 sqrt(N) + 2.65` (vs Costa `< 2.9497511`, `-3.96%`)
   - `g = 4`: `F_2(4, N) < 3.3303266 sqrt(N) + 1.82 < (10/3) sqrt(N) + 1.82` (vs Costa `< 3.4901866`, `-4.58%`)
   - `g = 5`: `F_2(5, N) < 3.7372533 sqrt(N) + 2.42` (vs Costa `< 3.9201454`, `-4.67%`)
   - `g = 6`: `F_2(6, N) < 4.1236398 sqrt(N) + 1.82` (vs Costa `< 4.2898800`, `-3.88%`)
   - `g = 7`: `F_2(7, N) < 4.4733099 sqrt(N) + 1.58` (vs Costa `<= 4.64070`, `-3.61%`)
   - `g = 8`: `F_2(8, N) < 4.7945358 sqrt(N) + 1.71` (vs Costa `<= 4.96111`, `-3.36%`)

   For `g = 2, 3, 4`, these unconditional bounds even beat the peak transfer `sqrt(4g / 1.44)` from the provisional `C_{1a} >= 1.44` claim (and for `g = 2..5` beat the registered `1.43` transfer).

2. **Theorem 2 (Mixed autoconvolution constants & peak-energy tradeoff):**
   - `C_2^mix > 1.6123017`, `C_3^mix > 1.4891176`, `C_4^mix > 1.4411575`, `C_5^mix > 1.4251068`, `C_6^mix > 1.4086874`, `C_7^mix > 1.3990768`, `C_8^mix > 1.3910037`.
   - Every nonnegative unit-mass density on `[-1/4, 1/4]` with `||f * f||_infty <= 1.502665` satisfies `int (f * f)^2 > 1.2350203`.

## Verification

Run the complete standalone zero-float verification suite (`4.3 MB`, standard-library Python 3.10+ only, `ulimit -v 1600000`):

```bash
bash verify/replay.sh
```
