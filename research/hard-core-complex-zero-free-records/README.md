# Certified Complex Zero-Free Regions for the Bounded-Degree Hard-Core Lattice Gas via Stieltjes-Cauchy Log-Ratio Transfer and Invariant Lenses

**Author:** Tomas Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Date:** 11 December 2026

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained pure-ASCII LaTeX manuscript and compiled PDF establishing Theorems 1 and 2 and the Stieltjes-Cauchy finite-degree transfer principle with zero floating-point arithmetic in the proof certificates:
  1. **Universal Stieltjes-Cauchy Finite-Degree Transfer (Lemma 1 and Proposition 1):** Proves via an exact keyhole-contour integral identity for `1/log(1 + zeta) - 1/zeta` that every compact intersection of origin-tangent disks centered in `{Re(c) >= 0}` is strictly invariant under `psi_d(w) = d log(1 + w/d)` for every real `d > 0`, transferring limiting `d = inf` exponential-map trapping directly to every finite maximum degree `Delta = d + 1 >= 3`.
  2. **Universal Right-Half-Plane Semidisk `41/25 = 1.64` (Theorem 1(C)):** Certifies `Z_G(Lambda/d) != 0` on `{Re(Lambda) >= 0, |Lambda| <= 41/25}` for every `Delta >= 3`, improving the stated `7*pi/16` (~1.374447) semidisk of Bencs-Csikvari (2020) and Bencs-Buys-Peters (2025) by +19.32%, the implicit `1.531823` semidisk of Bencs-Csikvari-Srivastava-Vondrak (SODA 2023, Theorem 8.1) by +7.06%, and the asymptotic imaginary-axis bound `pi/2` (~1.570796) by +4.41%.
  3. **Imaginary-Axis Records for Every Integer `Delta >= 3` (Theorems 1(C) and 1(D)):** Strictly surpasses `tan(pi/(2(Delta-1)))` at every maximum degree `Delta >= 3`: `|lambda| <= 33/20 = 1.6500` (+65.0%) for `Delta = 3`, `61/75` (~0.8133, +40.9%) for `Delta = 4`, `107/200 = 0.5350` (+29.2%) for `Delta = 5`, `2/5 = 0.4000` (+23.1%) for `Delta = 6`, and `41/(25(Delta-1))` for all `Delta >= 6`.
  4. **Universal Single-Disk Cardioid `Omega_disk` (Theorem 1(A)):** At `R = 119/100`, strictly dominates the `d -> inf` right-half-plane curve of BCSV (2023, Theorem 8.1) uniformly across `[0, pi/2]` and improves the `d -> inf` explicit left-half-plane bounds of BCSV (2023, Theorems 6.1 and 7.1) at 135 deg (+44.43%, beating finite-`Delta` for `Delta >= 12`), 150 deg (+87.67%, `Delta >= 5`), and (with `R = 131/100`) 165 deg (+46.53%, `Delta >= 4`), while honestly crediting BCSV Theorem 7.1 at 105 deg and 120 deg where it remains stronger.
  5. **Optimal-Corner Linear Wedge `Omega_wedge` at `Lambda = e` (Theorem 1(B)):** First explicit all-degree wedge `0 <= r <= e - (e/sqrt(3)) theta - 9 theta^(3/2)` (`0 <= theta <= 1/25`) attaining the exact optimal limiting corner slope `e/sqrt(3)` of Bencs-Buys-Peters (2025) for all `Delta >= 3`.
  6. **First Explicit Closed-Form Complex Neighborhood of `[0, lambda_c(Delta))` (Theorem 2):** Proves `|arg lambda| <= (1/20)((Delta-2)/(2(Delta-1)))^(3/2) (1 - |lambda|/lambda_c(Delta))^(3/2)` for every `Delta >= 3`, uniformly containing `(1/160)(1 - |lambda|/lambda_c(Delta))^(3/2)`.
- `verify_hard_core_zero_free.py`: Standalone isolated Python 3 verification suite using only the Python standard library (`cmath`, `fractions`, `math`, `random`, `time`). Suite A executes `4,175,475` zero-float exact rational-interval assertions (56-bit outward dyadic rounding via `fractions.Fraction` and `math.isqrt`, covering Certificates 1 through 6 and all 9,682 adaptive/uniform continuum boxes). Suite B executes `124,477` independent adversarial, root-finding, SAW-attack, and calibrated benchmark checks (Stieltjes-Cauchy quadrature, 10,800 Lemma 1 boundary triples, arc-selection margins, 5,166 Theorem 2 pentagon points, 1,623 exact complex graph roots, 150-generation mixed-degree SAW tree-ratio attacks on 13 boundary points, and full BCSV23 benchmark calibration).

## Reproducing Verification and PDF Build

### 1. Run the standalone verification suite

Requires Python 3 (standard library only; no external packages):

```bash
python3 -I verify_hard_core_zero_free.py
```

Expected output (in ~130 seconds on a single CPU core):

```text
ALL 4,299,952 VERIFICATION ASSERTIONS PASSED (4,175,475 zero-float exact + 124,477 independent adversarial, graph-root, and benchmark)
```

### 2. Compile the manuscript from source

Requires a standard TeX Live installation (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected output: compiled `paper.pdf` with zero errors, zero warnings, and zero Overfull or Underfull `\hbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools assisted with proof development, literature verification, exposition, and verification scripting. Formal verification in Lean 4 has not yet been carried out and is planned as separate follow-up work. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
