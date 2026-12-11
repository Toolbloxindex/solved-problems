# Quantitative Log-Rank Upper Bound for General Column-Quadratic Boolean Matrices

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Date:** 11 December 2026

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained LaTeX manuscript and compiled 13-page PDF proving:
  1. **Theorem 1 (Exact Column Bound and Quantitative Log-Rank Bound):** For any nonempty column-quadratic Boolean matrix `M in {0, 1}^{F_2^a x Y}` with real rank `r = rank_R(M)` and sign-matrix rank `r' = rank_R(J - 2M) >= 1` (`k_0 = floor((1/2) log_2 r')`), the distinct column count satisfies the ambient-dimension-free bound
     `N_col(M) <= Phi(r') < 2^{(3/2)(log_2 r')^2 + 37/8}`,
     with explicit subleading bound `(3/2) L^2 - L log_2 L + 4.1 L + 2` (`r' >= 2`), universal communication bounds `D^{B -> A}(M) <= (3/2) L^2 + 6` and `D(M) <= (3/2) L^2 + 7`, and zero-constant thresholds `D^{B -> A}(M) < (3/2)(log_2 r')^2` (`r' >= 4096`) and `D(M) < (3/2)(log_2 r)^2` (`r >= 16384`), plus the symmetric statement for row-quadratic matrices.
  2. **Corollary 1.1 (Subspace Packing in `RM(2, a)` and Real Quadratic Phase States):** Any subset of codewords of the second-order Reed-Muller code `RM(2, a)` (equivalently, normalized real quadratic phase states in `R^{2^a}`) spanning an `r'`-dimensional real subspace has cardinality at most `Phi(r')`, independent of `a`.
  3. **Proposition 2 (Factor-of-3 Sharpness and Non-XOR Separation):** Establishes exponent-2 sharpness and factor-of-3 leading-constant proximity via `RM(2, a)`, and proves via a bent-lifted non-XOR family that Theorem 1 governs non-XOR, non-AND matrices of arbitrarily large ambient dimension, sensitivity, alternation number, and per-column Fourier sparsity.
- `verify_column_quadratic.py`: Standalone clean-room Python 3 verification script (standard library only, zero external dependencies, zero floating-point operations in all algebraic and integer certificates) checking all six verification modules: 12 core end-to-end matrix families, exhaustive Lemma 1-2 verification on all `2,048` quadratics on `F_2^4`, adversarial rank shifts (`r' = r - 1` and `r' = r + 1`), maximal Kerdock set `K(4)` and full 256-codeword Kerdock code, an explicit shared-subspace different-rank (`sameB_diffK`) Projective-Parseval stress test on `F_2^6`, 30 seeded random matrices, pure-integer Lemma 3 and Lemma 6 certificates, exhaustive `Phi(r')` scan across all `r' in [1, 25000]` and power-of-4 transitions up to `4^{30} > 10^{18}`, and Section 5 obstruction witnesses.

## Reproducing Verification and PDF Build

### 1. Run the standalone clean-room verifier

Requires Python 3 (standard library only):

```bash
python3 -I verify_column_quadratic.py
```

Expected result: `ALL 471345 EXACT AND ADVERSARIAL ASSERTIONS PASSED!` in roughly 1 second.

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected result: 13-page `paper.pdf` with zero errors, zero warnings, and zero Overfull/Underfull `\hbox` or `\vbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools assisted with proof development, literature verification, exposition, and independent verification scripting. Formal verification in Lean 4 has not yet been carried out. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
