# Quantitative Sendov Critical-Gap Bounds: Exact Rouche-Balayage Asymptotics, Certified Finite-Degree Witnesses, and a Matching Dual Barrier

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Date:** 11 December 2026

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained LaTeX manuscript and compiled 12-page PDF establishing Theorem 1 (Parts 1 through 4) with zero floating-point arithmetic in the proof certificates:
  1. **Part 1 (All-Large-Degree Upper Bound and Refutation of Miller's Conjecture 13 `c = 0.233`):** Proves `c_n <= 29545 / (127912 * (1 - 255824 / (10000 n))) < 231/1000 = 0.231` for every integer `n >= N_0 = 495,926,561,231,892,393`, yielding `inf_{n >= 2} c_n <= limsup_{n -> inf} c_n <= 29545/127912 ≈ 0.2309791106`. This unconditionally disproves `c = 0.233` (and every `c >= 0.231`) in Miller's Conjecture 13 and lowers the certified upper bound on `inf_{n >= 2} c_n` by more than `0.056062` below `7600/26477 ≈ 0.287042`.
  2. **Part 2 (Certified Finite-Degree Witnesses at `n = 30` and `n = 9`):** Exact integer Schur-Cohn certificates over `Z[z]` prove `c_30 <= 235458217/835523196 ≈ 0.2818093120 < 141/500 = 0.282` (improving the degree-30 record by `0.005232`) and `c_9 <= 739995707/2224539591 ≈ 0.3326511742 < 1/3` (first certified separation of `c_9` below `1/3`).
  3. **Part 3 (All-Large-Degree 3-Critical-Point Bound):** Proves `c_n^(3-crit) < 2667/10000` for every integer `n >= 2,397,560` and `limsup_{n -> inf} c_n^(3-crit) <= 31971/119878 ≈ 0.2666961411`, within `2.95e-5` of Miller's Conjecture 11 benchmark `4/15`.
  4. **Part 4 (Matching Dual Barrier on the Single-Arc Rouche-Balayage Class):** Certifies via an exact 18-point rational probability measure that `c_bal >= 5977559/25977559 ≈ 0.2301047223 > 23/100`, pinning the single-arc variational optimum inside `[0.2301047, 0.2309791]` (primal-dual width `0.0008744 < 0.000875`).
- `verify_sendov_gap.py`: Standalone isolated Python 3 verification suite using the Python standard library only (`cmath`, `decimal`, `fractions`, `math`, `time`). Suite A executes `103,475` zero-float exact `fractions.Fraction` and `Z[z]` assertions reproducing every part of Theorem 1 and all gap-free dyadic interval partitions (`87`, `26`, and `118` subintervals). Suites B and C execute `60` independent 65-digit `Decimal` Aberth-Ehrlich root checks, Argument Principle winding-number checks, 12 adversarial Schur-Cohn unit tests, direct degree-`2,397,560` evaluation, dual-potential local-maximum checks, and 7 adversarial measures on `Gamma`.

## Reproducing Verification and PDF Build

### 1. Run the standalone verification suite

Requires Python 3 (standard library only; no external packages):

```bash
python3 -I verify_sendov_gap.py
```

Expected output (in ~6 seconds on a single CPU core):

```text
ALL 103,535 VERIFICATION ASSERTIONS PASSED (103,475 zero-float exact + 60 independent 65-digit/adversarial)
```

### 2. Compile the manuscript from source

Requires a standard TeX Live installation (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected output: 12-page `paper.pdf` with zero errors, zero warnings, and zero Overfull or Underfull `\hbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools assisted with proof development, literature verification, exposition, and verification scripting. Formal verification in Lean 4 has not yet been carried out and is planned as separate follow-up work. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
