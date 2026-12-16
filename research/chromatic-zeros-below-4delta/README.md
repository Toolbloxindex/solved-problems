# Chromatic Zeros Below 3.84(Delta - 1), Degree Four Below 10, and Sharp Zero-Free Regions by Phase-Fixed Complex Box Induction

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25260609](https://doi.org/10.5281/zenodo.25260609); concept DOI [10.5281/zenodo.25246250](https://doi.org/10.5281/zenodo.25246250))
**Canonical Page:** [https://www.tomdco.com/research/chromatic-zeros-below-4delta](https://www.tomdco.com/research/chromatic-zeros-below-4delta)

## Abstract

Every chromatic root of a finite simple graph with maximum degree Delta at least two has modulus less than 4(Delta - 1)/log(63/23), hence less than 3.97(Delta - 1). The triangle-free coefficient is 3.9. The proof centers the contribution of the root component in an edge update of the Potts partition function. For all sufficiently large n, a positive fraction of the chromatic roots of K(n,n) have modulus greater than 1.5989603n. We also obtain the sharp centered zero-free polydisk for independence polynomials of claw-free graphs of bounded degree.

The preprint includes bounds for real and complex antiferromagnetic Potts weights, fixed degrees and small codegrees, a free-boundary connectivity estimate, an asymptotic bipartite lower bound and a sharp claw-free independence radius. The standalone verifier uses rational enclosures and exact finite graph calculations. Run python3 -I -B verify_potts_zeros.py` (17,991 checks) and `verify_chromatic_384.py` (57,756 exact rational checks) on Linux with Python 3.10 or later.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `chromatic-zeros-below-4delta.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_potts_zeros.py` (17,991 checks) and `verify_chromatic_384.py` (57,756 exact rational checks)`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_potts_zeros.py` (17,991 checks) and `verify_chromatic_384.py` (57,756 exact rational checks)
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
