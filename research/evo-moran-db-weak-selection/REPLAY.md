# Replay and Verification Instructions

**Paper:** Selection and Absorption in the Death-Birth Moran Process
**Zenodo DOI:** [10.5281/zenodo.25261092](https://doi.org/10.5281/zenodo.25261092) (Concept DOI [10.5281/zenodo.25261091](https://doi.org/10.5281/zenodo.25261091))

## 1. Exact Computational Verification

Requires Python 3.10 or later (standard library only; run without `-O`):

```bash
python3 -I -B verify_evo_moran_db.py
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
