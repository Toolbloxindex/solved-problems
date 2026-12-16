# Replay and Verification Instructions

**Paper:** Deletion packing to exponential accuracy and sharp reverse hypercontractivity
**Zenodo DOI:** [10.5281/zenodo.25260786](https://doi.org/10.5281/zenodo.25260786) (Concept DOI [10.5281/zenodo.25259919](https://doi.org/10.5281/zenodo.25259919))

## 1. Exact Computational Verification

Requires Python 3.10 or later (standard library only; run without `-O`):

```bash
python3 -I -B verify_coding_mgl.py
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
