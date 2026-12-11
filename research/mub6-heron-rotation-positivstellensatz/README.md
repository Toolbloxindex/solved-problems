# A Sharp Rational Heron-Rotation Positivstellensatz and Uniform Quantitative Obstruction for Six-Dimensional Mutually Unbiased Bases

**Author:** Tomas Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Date:** 11 December 2026

## Priority Context and Contributions

In October 2026, Hao-Yu Sun (`arXiv:2610.12180v1`, Theorems 7.3 and 8.2, Corollary 9.1) proved purely analytically (with zero floating-point arithmetic and zero interval covers) that every triple in the continuous two-parameter Zauner-Szollosi family `T(alpha)` of six-dimensional mutually unbiased bases (MUBs) is strongly unextendible, combining the Heron polynomial `h(x) = 12 - 12 s_2(x) - s_2(x)^2 - 48 |e_3(x)| >= 0` with the Bloch-rotation constraint `F_k(w_k, g_k, wt_k) = w_k^2 + g_k^2 + wt_k^2 - 2 w_k g_k wt_k - 1 = 0` via a qualitative `arccos` contradiction.

Building on Sun's Heron-rotation framework, this work establishes two genuinely novel, completely public, floating-point-free, interval-free results:

1. **Sharp Rational Polynomial Positivstellensatz (Theorem 1(1)):** For every triple `(w, g, wt)` in `Z^3` (zero-sum vectors in `[-1, 1]^3`) with maximum rotation defect `Phi_F = max_k |F_k| < 1/3`,
   `h(w) + h(g) + h(wt) <= -3 + (71889/365) * Phi_F`,
   certified by an explicit 175-term exact rational SOS/Positivstellensatz identity over `Q[a,b,c,d,e,f]` (33 terms for Case B1 under `S_3`, 47 terms for Case B3 under `Z_2`, 95 terms for Case A3 under `Z_2`, plus elementary identities for Cases A1, A2, and B2 covering all 216 sign-pivot patterns). When `Phi_F = 0`, the bound `-3` is sharp, attained by an explicit `Q(sqrt(2))` witness where `h(w) = h(g) = h(wt) = -1`.
2. **First Public, Zero-Float Uniform Quantitative Gap Over the Six-Real-Parameter Unitary Family `F_6` Strictly Containing `T(alpha)` (Theorem 1(2)-(3)):** For every triple `(B_0, B_1, B_2)` in `F_6` (where `(B_0, B_2)` need not be mutually unbiased; only spectral Heron admissibility `h(g) >= 0` is required), every unit vector `|psi>` in `C^6`, and every fourth orthonormal basis `B_3`:
   - `F(psi) >= 1/6 + delta_sharp > 1/6 + 1/60,000,000` (with exact rational `delta_sharp > 1/56,413,927`);
   - `D^2(B_0, B_1, B_2, B_3) <= 1 - (3/5) delta_0 = 99,999,999 / 100,000,000`;
   - `L_1(B_3; B_0, B_1, B_2) <= 1/sqrt(6) - 1/600,000,000`.
3. **Two Structural Separations (Section 4):**
   - On the non-MUB superset `F_6 minus T(alpha)`, an explicit unitary triple at `g = (2/3, -1/3, -1/3)` achieves `F(psi) = 0.1670773498` (excess `4.107e-4` above `1/6`, more than 10x smaller than Erlwein's private-certificate `T(alpha)` minimum excess `4.124e-3`, yet over `24,600x` above `1/60,000,000`).
   - Outside `F_6` at `g = (1/2, 1/2, -1)` (`h(g) = -81/4 < 0`), an Intermediate Value Theorem construction produces an exact unitary triple with mutually unbiased pairs `(B_0, B_1)` and `(B_1, B_2)` admitting a common unbiased pure state `F(psi) = 1/6` (verified to `< 2e-16`), proving that `h(g) >= 0` is strictly necessary.

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained pure-ASCII LaTeX manuscript and compiled 14-page PDF with zero warnings, zero Overfull/Underfull `\hbox` diagnostics, and zero Belousov lint errors or warnings.
- `verify_mub6_positivstellensatz.py`: Standalone isolated Python 3 verification suite using the Python standard library only (`cmath`, `fractions`, `itertools`, `math`, `time`). Suite A executes `1,621` zero-float exact algebraic assertions over `Z`, `Q`, `Q[a,b,c,d,e,f]`, `Q(sqrt(2))`, and `Q(zeta_12)`. Suite B executes `271` independent complex-matrix and structural separation checks.

## Reproducing Verification and PDF Build

### 1. Run the standalone verification suite

Requires Python 3 (standard library only; zero external dependencies):

```bash
python3 -I verify_mub6_positivstellensatz.py
```

Expected output (in ~0.07 seconds on a single CPU core):

```text
ALL 1,892 VERIFICATION ASSERTIONS PASSED (1,621 zero-float exact + 271 complex-matrix/separation checks)
```

### 2. Compile the manuscript from source

Requires a standard TeX Live installation (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected output: 14-page `paper.pdf` with zero errors, zero warnings, and zero Overfull or Underfull `\hbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools assisted with proof development, literature verification, exposition, and verification scripting. Formal verification in Lean 4 has not yet been carried out and is planned as separate follow-up work. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
