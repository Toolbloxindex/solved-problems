# Weak additivity of coherent information for depolarizing channels in dimensions 2, 3 and 4

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25260795](https://doi.org/10.5281/zenodo.25260795); concept DOI [10.5281/zenodo.25248925](https://doi.org/10.5281/zenodo.25248925))
**Canonical Page:** [https://www.tomdco.com/research/depolarizing-coherent-info-additivity](https://www.tomdco.com/research/depolarizing-coherent-info-additivity)

## Abstract

For depolarizing channels in dimensions 2, 3 and 4, the maximally mixed input maximizes coherent information at every block length up to total nonidentity Weyl error probabilities of at least 0.054303918779, 0.051524139572 and 0.051744696258, respectively. The unassisted quantum capacity equals the hashing rate throughout these intervals. The qubit proof uses an explicit rational certificate. In higher dimensions a spectral inequality yields a sharp constant for a quadratic comparison. The paper includes the complete certificate data and derives the endpoint comparisons with Mao and Fang, arXiv:2612.20522v1.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `depolarizing-coherent-info-additivity.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_qinfo_breakthrough.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_qinfo_breakthrough.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
