# Weighted SWAP bounds and approximation algorithms for SU(d) Quantum Max-Cut

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25240357](https://doi.org/10.5281/zenodo.25240357); concept DOI [10.5281/zenodo.25240356](https://doi.org/10.5281/zenodo.25240356))
**Canonical Page:** [https://www.tomdco.com/research/qudit-su-d-qmc](https://www.tomdco.com/research/qudit-su-d-qmc)

## Abstract

Weighted negative SWAP sums admit simple (d-1)-matching bounds in several regimes and a scaled bound on all graphs. Without assuming the unrestricted inequality, polynomial-time algorithms attain an expected ratio of 0.67355 for qutrits and deterministic ratios above 1/2 in every higher dimension.

The preprint combines spectral and matching bounds with approximation algorithms. Two standalone Python programs check a unit-weight spectral census through seven vertices, the reduced blossom cases through eight sites and finite certificates for the stated approximation ratios.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `qudit-su-d-qmc.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_qudit_qmc.py`: Standalone Python verification script accompanying this release.
- `verify_qudit_swap.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_qudit_swap.py
python3 -I -B verify_qudit_qmc.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
