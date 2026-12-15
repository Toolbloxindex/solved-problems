# Finite-size gap thresholds for frustration-free spin chains and the sharp five-site criterion

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25246911](https://doi.org/10.5281/zenodo.25246911); concept DOI [10.5281/zenodo.25246910](https://doi.org/10.5281/zenodo.25246910))
**Canonical Page:** [https://www.tomdco.com/research/quantum-spin-chain-gap-threshold](https://www.tomdco.com/research/quantum-spin-chain-gap-threshold)

## Abstract

For a cyclic sum of orthogonal projections commuting at distances of at least two, a common gap of at least 5.964/[n(n+1)] on all open patches of n >= 4 sites gives a uniform positive periodic gap on rings of at least 2n sites. For k = n - 1 >= 58 the guaranteed gap is only 10^(-5)/k^2, establishing positivity in the thermodynamic limit for fixed k. At four and five sites the best uniform bound from a patch gap lower bound g in [0,1] is max{0, 1 - (1-g)/cos(pi/n)}. In particular the sharp five-site threshold is (3 - sqrt(5))/4. The proof uses polynomial Gram matrices, a third moment estimate and averages of shifted support projections.

The paper compares the thresholds with those of Gosset and Mozgunov, Hughes and the public Foundation-0 calculation. The standard-library verifier checks exact polynomial certificates, 53 intermediate thresholds, the long-patch estimates and matrix inequalities on invariant sectors of noncommuting 12-site qubit and qutrit rings. Run python3 -I -B verify_mathphys.py on Linux with Python 3.9 or later.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `quantum-spin-chain-gap-threshold.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_mathphys.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_mathphys.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
