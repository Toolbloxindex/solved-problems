# Explicit All-Rank Packing Bounds for Rota's Basis Conjecture via Exponential-Potential Konig-Bucket Transfer

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Date:** 11 December 2026

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained 15-page LaTeX manuscript and compiled PDF proving Theorem 1 for every rank-`n` matroid and every `n`-tuple `B = (B_1, ..., B_n)` of bases:
  1. **Quarter-rank bound (all `n >= 1`):** `t(B) >= ceil(n / 4)`.
  2. **Third-rank bound (all `n >= 1`):** `t(B) >= floor(n / 3) - 1`.
  3. **Closed-form half-rank bounds (all `n >= 2`):**
     `t(B) >= n / 2 - (2 / 3) n^{3/4} (ln n)^{1/4}` for all `n >= 2`, and the sharp two-term refinement
     `t(B) >= n / 2 - (2 / 27)^{1/4} n^{3/4} (ln n)^{1/4} - C_2 n^{3/4} (ln n)^{-3/4}`
     with `C_2 = 1` for all `n >= 1800` and `C_2 = 11 / 10` for all `n >= 2`.
  4. **Exact discrete geometric-bucket bound (all `n >= 1`):** coupled to the Exponential-Potential Konig-Bucket Transfer Lemma (Lemma 4.2), yielding optimal benchmark values including `4,141` at `n = 10^4`, `44,731` at `n = 10^5`, and `468,540` at `n = 10^6`.
  5. **Sharpness and rank-5 obstructions:** exact `Q^5` hyperplane collision tightness (Proposition 6.1) and a normalized `U_1 = I_5` rational witness for the Aharoni-Loebl (2015) Theorem 5.3 permanent criterion (Proposition 6.2; 168 joint ISRs: 72 with permanent 0, 96 with nonzero permanent).
- `verify_rota_packing.py`: Standalone zero-float Python 3 verification suite (standard library only: `fractions.Fraction`, `itertools`, `random`, and exact integers) checking `112,743` exact rational, discrete, matroid-oracle, and rank-5 assertions with zero failures.

## Reproducing Verification and PDF Build

### 1. Run the standalone exact verifier

Requires only Python 3 (standard library, zero third-party packages):

```bash
python3 -I verify_rota_packing.py
```

Expected result: `ALL 112743 EXACT RATIONAL, DISCRETE, AND MATROID ASSERTIONS PASSED WITH ZERO FAILURES.`

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected result: 15-page `paper.pdf` with zero errors, zero warnings, and zero Overfull/Underfull `\hbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools assisted with proof development, literature verification, exposition, and independent verification scripting. Formal verification in Lean 4 has not yet been carried out. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
