# Replay and Verification Instructions

**Paper:** Illuminating cube sections of codimension at most two
**Zenodo DOI:** [10.5281/zenodo.25260752](https://doi.org/10.5281/zenodo.25260752) (Concept DOI [10.5281/zenodo.25258406](https://doi.org/10.5281/zenodo.25258406))

## 1. Exact Computational Verification

Requires Python 3.10 or later (standard library only; run without `-O`):

```bash
python3 -I -B verify_discrete_geom.py
```

## 2. Recompile PDF from Source

Requires TeX Live (`pdflatex`, `amsart`, `amsaddr`, `lmodern`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
