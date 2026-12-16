# Replay Instructions: Extreme adjacency eigenvalues of triangle-free graphs and the square energy of triangulations

**Release:** Version 2.0 (16 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25261422](https://doi.org/10.5281/zenodo.25261422) (Concept DOI [10.5281/zenodo.25241192](https://doi.org/10.5281/zenodo.25241192))

## Standalone Exact Verification

From this directory (`research/planar-sq-energy-brandt`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_planar_brandt.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
