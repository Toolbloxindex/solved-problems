# Optimal Theta(log m) and O(p^2) Exponents for Bounded-Torsion PFR and the U^3(F_p^n) Inverse Theorem

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Date:** 11 December 2026

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained LaTeX manuscript and compiled 20-page PDF (100% pure ASCII TeX) proving:
  1. **Theorem 1 (Prime-Factorization Theorem for Bounded-Torsion PFR):** For all integers `m_1, m_2 >= 2`,
     `B(m_1 m_2) <= B(m_1) + B(m_2) + 2 + f(min(m_1, m_2))` with `f(a) <= 5 floor(log_2 a)` (`a >= 2`).
     For `2`-groups (`m = 2^a`), this gives `B(2^a) <= 13 log_2 m - 5` unconditionally via Liao's `B(2) = 8` (and `B(2^a) <= 9.030735 log_2 m - 5` via Uyar's Lean-verified general two-sided-admissible `B(2) <= 806147/200000`, or `8.986800651 log_2 m - 5` if evaluated at Iqbal's universal KL constant `3986800651/1000000000`), matching the exact `Omega(log m)` lower bound on `Z/2^{2h}Z` and settling the `2`-group exponent up to a constant factor as `Theta(log m)`. On prime powers `m = p^a`, this collapses the `O(p^{2a})` primary-splitting bounds of Shmalo (Dec 2026, `doi:10.5281/zenodo.24738727`) exponentially (e.g., `54,138x` smaller unconditionally at `m = 1024`, `79,182x` via Uyar, `79,589x` via Iqbal).
  2. **Theorem 2 (`O(p^2)` Multidistance Penalty Theorem for Odd Torsion):** For every odd integer `p >= 3` and every admissible penalty on an abelian group of torsion `p`,
     `B(p) <= 9 p^2 - 11 p + 2 p ceil(log_2((p-1)/2)) < 10 p^2` and `B_+(p) <= ((p-1)/p) B(p)`.
     For `F_3^n`, this gives `B_+(3) <= 32`, `B(3) <= 48`, and covering bound `3 K^33` (sharpenable via the exact quadratic root to `3 K^{32.875}`, strictly improving Shmalo's `3 K^{34.570}`).
  3. **Corollary 2.1 (Unified `O(m^2)` Bound):** For every integer `m >= 2`, `B(m) < 10 m^2` (and `B(m) < 5 m^2` for composite `m >= 4`), with covering bound `m K^{20 m^2}` for subsets with `|A + A| <= K|A|`.
  4. **Corollary 2.2 (Improved `U^3(F_p^n)` Inverse Theorem):** Improves the correlation bound for odd primes `p >= 3` from `>> eta^{O(p^3)}` to `>> eta^{O(p^2)}`.
- **Lean 4.33.1 Formalization (`PFRTorsion`):** End-to-end machine-checked formalization against Mathlib (`9,638` library LOC across 6 modules plus `171` audit LOC = `9,809` total LOC; clean rebuild `88.26s`, `0` sorry, `0` `native_decide`, `0` warnings under `-DwarningAsError=true`, `40/40` audited declarations strictly `[propext, Classical.choice, Quot.sound]`). Archived at [verify/lean4](https://github.com/Toolbloxindex/solved-problems/tree/main/research/pfr-bounded-torsion-exponents/verify/lean4) and [STATEMENT_CHECK.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/pfr-bounded-torsion-exponents/verify/lean4/STATEMENT_CHECK.md) (commit `9d99183`).
- `verify_pfr_bounds.py`: Standalone clean-room Python verification script checking exact `fractions.Fraction` cone certificates, finite-group inequalities, proper-subgroup quotient identities and 15-subgroup chain-power checks on `(Z/4Z)^2`, full `3^9 = 19,683`-state Latin-square tests on `Z/3Z`, Liao KL penalty properties, and all numerical entries and Shmalo speedup ratios in Table 1 and Figure 1.

## Reproducing Verification and PDF Build

### 1. Run the clean-room rational and empirical verifier

Requires Python 3 and `numpy`:

```bash
python3 -I verify_pfr_bounds.py
```

Expected result: `ALL 43964 EXACT RATIONAL AND EMPIRICAL ASSERTIONS PASSED!` followed by the Table 1 summary.

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `pgfplots`, `booktabs`, `alltt`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected result: 20-page `paper.pdf` with zero errors, zero warnings, and zero Overfull/Underfull `\hbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools assisted with proof development, literature verification, exposition, Lean 4 formalization, and independent verification scripting. Theorems 1 and 2, Corollary 1.1, the `F_3^n` covering record `3 K^33`, and Corollary 2.1 are formally verified end-to-end in Lean 4.33.1 (`PFRTorsion`, `9,809` total LOC, `0` sorry, `0` `native_decide`, `40/40` audited declarations strictly standard axioms). Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
