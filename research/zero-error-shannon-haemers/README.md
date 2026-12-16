# Zero-error codes, two theta numbers and rigidity of fractional Haemers bounds

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25261402](https://doi.org/10.5281/zenodo.25261402); concept DOI [10.5281/zenodo.25240449](https://doi.org/10.5281/zenodo.25240449))
**Canonical Page:** [https://www.tomdco.com/research/zero-error-shannon-haemers](https://www.tomdco.com/research/zero-error-shannon-haemers)

## Abstract

Exact codes and rank fits are paired with theta certificates for parity graphs and trace circulants. Hamming schemes yield nearly linear separations on squarefree circulants. Optimal fractional Haemers fits of reduced circular products admit a box decomposition and deleting any edge strictly increases the bound uniformly over fields.

Contains a preprint and a standard-library verifier for finite codes, exact theta certificates, Fourier estimates, Hamming systems and interval incidence calculations. The general rank stability argument is analytic.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `zero-error-shannon-haemers.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_zero_error_shannon.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_zero_error_shannon.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
