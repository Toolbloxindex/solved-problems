# Positive square energy beyond the unicyclic threshold

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25261308](https://doi.org/10.5281/zenodo.25261308); concept DOI [10.5281/zenodo.25239410](https://doi.org/10.5281/zenodo.25239410))
**Canonical Page:** [https://www.tomdco.com/research/akmpz-positive-square-energy](https://www.tomdco.com/research/akmpz-positive-square-energy)

## Abstract

If a connected simple graph has n vertices and at least n + 1 edges, its positive square energy is strictly greater than n + 1/25. A connected graph containing a triangle has positive square energy strictly greater than n. The quantitative bound also holds for negative square energy under the edge hypothesis for triangle-free graphs. The proof combines a fixed spectral measure with pointwise elimination of pendant trees.

This preprint proves strict forms of Conjectures 1.2 and 9.4 of Akbari, Kumar, Mohar, Pragada and Zhang (arXiv:2506.07264). The argument allows arbitrary tree attachments. The deposit includes the LaTeX source, PDF and a standalone Python verifier for algebraic estimates and finite graph tests. The analytic proof is given in the paper.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `akmpz-positive-square-energy.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_sq_energy.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_sq_energy.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
